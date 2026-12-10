/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Niven
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Rational tangents at rational multiples of pi

## References

* A. Keilthy and A. Ní Ruairí, [*A Generalisation of Niven's Theorem for Trigonometric Functions*](https://arxiv.org/pdf/2508.06415v1#page=4),
  Theorem 2.4, p. 4.
-/

namespace Real

/-- **Rational tangent values at rational angles.** If $r$ is rational and the tangent is defined
at $r\pi$, then a rational value of $\tan(r\pi)$ must be one of $0,1,-1$.

Source: A. Keilthy and A. Ní Ruairí, [*A Generalisation of Niven's Theorem for Trigonometric Functions*](https://arxiv.org/pdf/2508.06415v1#page=4),
Theorem 2.4, p. 4. -/
public theorem rational_tan_rat_mul_pi {r t : ℚ} (hc : cos (r * π) ≠ 0)
    (ht : tan (r * π) = (t : ℝ)) : t = 0 ∨ t = 1 ∨ t = -1 := by
  let x := (r : ℝ) * π
  have ht' : (t : ℝ) * cos x = sin x := by rw [← ht]; exact tan_mul_cos hc
  have hx : cos (2 * x) * (1 + (t : ℝ) ^ 2) = 1 - (t : ℝ) ^ 2 := by
    rw [cos_two_mul]
    nlinarith [sin_sq_add_cos_sq x, congrArg (fun z : ℝ ↦ z ^ 2) ht']
  let q : ℚ := (1 - t ^ 2) / (1 + t ^ 2)
  have he : cos (2 * x) = (q : ℝ) := by
    dsimp [q]; push_cast; exact (eq_div_iff (by positivity)).mpr hx
  have H := niven (θ := 2 * x) ⟨2 * r, by push_cast; dsimp [x]; ring⟩ ⟨q, he⟩
  rw [he] at H
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at H
  have hq : q = -1 ∨ q = -1 / 2 ∨ q = 0 ∨ q = 1 / 2 ∨ q = 1 := by
    have H' : (q : ℝ) = ((-1 : ℚ) : ℝ) ∨ (q : ℝ) = ((-1 / 2 : ℚ) : ℝ) ∨
        (q : ℝ) = ((0 : ℚ) : ℝ) ∨ (q : ℝ) = ((1 / 2 : ℚ) : ℝ) ∨ (q : ℝ) = ((1 : ℚ) : ℝ) := by
      push_cast; exact H
    simpa only [Rat.cast_inj] using H'
  have h : q * (1 + t ^ 2) = 1 - t ^ 2 := div_mul_cancel₀ _ (by positivity)
  have hn : ¬IsSquare (3 : ℚ) := by decide +kernel
  rcases hq with hq | hq | hq | hq | hq <;> rw [hq] at h
  · linarith
  · exact (hn ⟨t, by nlinarith⟩).elim
  · exact Or.inr (sq_eq_one_iff.mp (by linarith))
  · exact (hn ⟨3 * t, by nlinarith⟩).elim
  · exact Or.inl (by nlinarith [sq_nonneg t])

end Real
