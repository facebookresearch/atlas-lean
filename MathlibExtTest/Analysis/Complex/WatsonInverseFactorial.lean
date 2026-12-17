/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import MathlibExt.Analysis.Complex.WatsonInverseFactorial

/-!
# A reciprocal function in Watson's expansion

For `f z = z⁻¹` only the coefficient of `z⁻¹` is nonzero. The degree-zero remainder is
`z⁻¹`; every higher remainder vanishes. This exercises the starting index and absolute
convergence conclusion for arbitrary admissible shifts.
-/

namespace MetaMathlibExt

example {α δ p M₀ M : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hθ : α + 3 * δ < Real.pi / 2)
    (hp : 1 < p) (hp' : p < 1 + Real.exp (-Real.pi * Real.cot α))
    (hroot : IsGreatest {x : ℝ | 0 < x ∧
      Real.exp (-(2 * Real.cos α) / x) - 2 * Real.cos (Real.sin α / x) *
        Real.exp (-Real.cos α / x) + 1 - p ^ 2 = 0} M₀)
    (hM : 0 < M) (hle : M ≤ M₀) (w : ℂ) (hw : 0 ≤ w.re) :
    ∃ b : ℕ → ℂ, ∀ z : ℂ, 0 < z.re →
      Summable (fun k : ℕ => ‖b (k + 1) /
        ∏ j ∈ Finset.range (k + 1), ((M : ℂ) * z + w + ((j + 1 : ℕ) : ℂ))‖) ∧
      HasSum (fun k : ℕ => b (k + 1) /
        ∏ j ∈ Finset.range (k + 1), ((M : ℂ) * z + w + ((j + 1 : ℕ) : ℂ))) (z⁻¹ - b 0) := by
  let a (k : ℕ) : ℂ := if k = 1 then 1 else 0
  let R (k : ℕ) (z : ℂ) := if k = 0 then z⁻¹ else 0
  apply watson_inverse_factorial_series (fun z => z⁻¹) a R 2 2 1 1 0 α δ p M₀
    (by norm_num) (by norm_num) one_pos one_pos le_rfl hα hδ hθ hp hp' _ _ _ _ _
    (by simpa using hroot) M hM hle w hw
  · intro z hz
    have h : z ≠ 0 := by rintro rfl; exact lt_irrefl (0:ℝ) hz
    exact analyticAt_id.inv h
  · intro z hz
    exact analyticAt_id.inv (norm_pos_iff.mp hz.1)
  · intro n z hz
    cases n with
    | zero => simp [a, R]
    | succ k =>
      have hsum : (∑ j ∈ Finset.range (k + 1 + 1), a j / z ^ j) = z⁻¹ := by
        simp [a, ite_div, Finset.sum_ite_eq', Finset.mem_range, show 1 < k + 1 + 1 by omega]
      simp [R, hsum]
  · intro n
    by_cases hn : n = 1
    · simp [a, hn]
    · calc ‖a n‖ = 0 := by simp [a, hn]
           _ < _ := by positivity
  · intro n z hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp hz.1
    cases n <;> simp [R, hz0, Nat.factorial_pos]

end MetaMathlibExt
