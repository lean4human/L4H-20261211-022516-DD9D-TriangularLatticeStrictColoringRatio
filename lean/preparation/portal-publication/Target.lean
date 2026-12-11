import Mathlib

def wishpool_target_prop : Prop :=
  ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 3 * m < k ∧
    let Point := {p : ℕ × ℕ // p.1 + p.2 < k}
    let embed (p : Point) : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![(p.val.1 : ℝ) + (p.val.2 : ℝ) / 2,
        Real.sqrt 3 * (p.val.2 : ℝ) / 2]
    ∃ color : Point → Fin m,
      ∀ p q r : Point, p ≠ q → p ≠ r → q ≠ r →
        dist (embed p) (embed q) = dist (embed p) (embed r) →
        dist (embed p) (embed q) = dist (embed q) (embed r) →
        ¬ (color p = color q ∧ color p = color r)
