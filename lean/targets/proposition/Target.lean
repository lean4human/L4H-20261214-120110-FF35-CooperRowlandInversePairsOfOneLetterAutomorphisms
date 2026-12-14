import Mathlib

abbrev CooperRowlandGroup := FreeGroup (Fin 2)
abbrev CooperRowlandLetter := Fin 2 × Bool
abbrev CooperRowlandWord := List CooperRowlandLetter

def cooperRowlandInverseLetter (letter : CooperRowlandLetter) : CooperRowlandLetter :=
  (letter.1, Bool.not letter.2)

-- The sign true denotes the positive generator.
def cooperRowlandEval (word : CooperRowlandWord) : CooperRowlandGroup :=
  (word.map fun letter =>
    if letter.2 then FreeGroup.of letter.1 else (FreeGroup.of letter.1)⁻¹).prod

-- Minimizing over all spellings and automorphisms also enforces reducedness.
def cooperRowlandMinimal (word : CooperRowlandWord) : Prop :=
  ∀ (φ : CooperRowlandGroup ≃* CooperRowlandGroup) (other : CooperRowlandWord),
    cooperRowlandEval other = φ (cooperRowlandEval word) → word.length ≤ other.length

-- The move ({y}, x) sends y to yx and sends y⁻¹ to x⁻¹y⁻¹.
def cooperRowlandMove (x y : CooperRowlandLetter) (word : CooperRowlandWord) :
    CooperRowlandWord :=
  word.flatMap fun letter =>
    if letter = y then [y, x]
    else if letter = cooperRowlandInverseLetter y then [cooperRowlandInverseLetter x, letter]
    else [letter]

-- Inner automorphisms form a normal subgroup, so one conjugation suffices.
def cooperRowlandJEquivalent (left right : CooperRowlandWord) : Prop :=
  ∃ (perm : Equiv.Perm (Fin 2)) (flip : Fin 2 → Bool) (g : CooperRowlandGroup),
    cooperRowlandEval right =
      g * cooperRowlandEval (left.map fun letter =>
        (perm letter.1, if flip letter.1 then Bool.not letter.2 else letter.2)) * g⁻¹

def wishpool_target_prop : Prop :=
  ∀ (w₀ : CooperRowlandWord) (x y : CooperRowlandLetter),
    cooperRowlandMinimal w₀ → y.1 ≠ x.1 →
    cooperRowlandJEquivalent (cooperRowlandMove x y w₀)
      (cooperRowlandMove (cooperRowlandInverseLetter x) y w₀) →
    cooperRowlandJEquivalent (cooperRowlandMove y x w₀)
      (cooperRowlandMove (cooperRowlandInverseLetter y) x w₀)
