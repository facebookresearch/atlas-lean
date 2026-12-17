/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Euclidean minimum of a positive diagonal integral form

Coordinatewise rounding gives a universal squared-error bound. The point with every
coordinate equal to one half is as far from the lattice as this bound permits.

## References

* P. L. Clark, *Euclidean quadratic forms and ADC-forms: I*, Examples 2.1–2.2, pp. 6–7,
  <https://web.archive.org/web/20210313123009id_/http://alpha.math.uga.edu/~pete/ADCFormsI.pdf>.
-/

namespace MathlibExt.NumberTheory

/-- **The sharp lattice error for a positive diagonal integral form.**
With positive weights $a_i$, the least universal bound for the weighted sum of squared
coordinate errors is $\sum_i a_i/4$. Strict error below one is possible at every rational
point exactly when the sum of weights is less than four.

Source: P. L. Clark, *Euclidean quadratic forms and ADC-forms: I*, Examples 2.1–2.2, pp. 6–7,
<https://web.archive.org/web/20210313123009id_/http://alpha.math.uga.edu/~pete/ADCFormsI.pdf>. The version allowing zero weights is derived here. -/
public theorem diagonal_euclidean_minimum {ι : Type*} [Fintype ι] (a : ι → ℕ)
    :
    let err := fun (x : ι → ℚ) (z : ι → ℤ) ↦ ∑ i, (a i : ℚ) * (x i - z i) ^ 2
    IsLeast {r : ℚ | ∀ x, ∃ z, err x z ≤ r} ((∑ i, (a i : ℚ)) / 4) ∧
      ((∀ x, ∃ z, err x z < 1) ↔ (∑ i, a i) < 4) := by
  let err := fun (x : ι → ℚ) (z : ι → ℤ) ↦ ∑ i, (a i : ℚ) * (x i - z i) ^ 2
  let R := (∑ i, (a i : ℚ)) / 4
  have hR : R = ∑ i, (a i : ℚ) * (1/2)^2 := by rw [← Finset.sum_mul]; dsimp [R]; ring
  have upper (x : ι → ℚ) : err x (fun i ↦ round (x i)) ≤ R := by
    rw [hR]; apply Finset.sum_le_sum; intro i _; apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := abs_sub_round (x i)
    nlinarith [sq_abs (x i - round (x i)), mul_nonneg (sub_nonneg.mpr h)
      (show (0:ℚ) ≤ 1/2 + |x i - round (x i)| by positivity)]
  have lower (z : ι → ℤ) : R ≤ err (fun _ ↦ 1/2) z := by
    rw [hR]; apply Finset.sum_le_sum; intro i _; apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hz : z i ≤ 0
    · have h : (z i : ℚ) ≤ 0 := by exact_mod_cast hz
      nlinarith [sq_nonneg (z i : ℚ)]
    · have h : (1:ℚ) ≤ z i := by exact_mod_cast (by omega : 1 ≤ z i)
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show (0:ℚ) ≤ z i by linarith)]
  refine ⟨⟨fun x ↦ ⟨_,upper x⟩, fun r hr ↦ ?_⟩, ⟨fun h ↦ ?_, fun h x ↦ ?_⟩⟩
  · obtain ⟨z,hz⟩ := hr (fun _ ↦ 1/2); exact (lower z).trans hz
  · obtain ⟨z,hz⟩ := h (fun _ ↦ 1/2); have hh := (lower z).trans_lt hz
    change (∑ i, (a i : ℚ))/4 < 1 at hh
    exact_mod_cast (show (∑ i, (a i : ℚ)) < 4 by linarith)
  · have hh : (∑ i, (a i : ℚ)) < 4 := by exact_mod_cast h
    exact ⟨_, (upper x).trans_lt (by dsimp [R]; linarith)⟩

end MathlibExt.NumberTheory
