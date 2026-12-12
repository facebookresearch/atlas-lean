/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.LowerBound
import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Theorem
import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstantCertificate

/-! # The finite grid instance: client checks

End to end on a concrete grid (top `3`, step `1/2`, two steps, bottom `2`): the grid points and the
first buyer of the instance, the anonymous constraint at every price `x > 1`, the excess formula at
least `θ (Φ(2) - Φ(3))` with the explicit factor `θ`, and the potential estimates. Boundary
controls: with no step the instance is one buyer, and at `δ = a - 1` the factor `θ` is `0`. -/

open MeasureTheory Set Real
open MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

namespace MathlibExtTest.SequentialAnonymousGap.LowerBound

example : ∀ x : ℝ, 1 < x → 1 - (x ^ 2)⁻¹ ≤ triProd (gridInstance 3 (1 / 2) 2) x :=
  fun _ hx => gridInstance_feasible (by norm_num) (by norm_num) hx

example : gridTheta 2 3 (1 / 2) * (potential 2 - potential 3) ≤
    excess (gridInstance 3 (1 / 2) 2) :=
  gridInstance_excess_ge ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ (by norm_num)

example : potential 2 - potential 3 ≤ exp (-Q 3) * ((Rgap 2 - Rgap 3) - (Q 2 - Q 3)) :=
  potential_sub_le (by norm_num) (by norm_num)

example : potential 4 ≤ 4 / 4 := potential_le_four_div (by norm_num)

-- The integral `∫₁^∞ (1 - e^{-Q})` is `cStar - 2 < 1`.
example : ∫ t in Ioi 1, integrand t < 1 := by
  have h := MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.cStar_lt_three
  rw [MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.cStar] at h
  linarith

-- The grid points and the first buyer of the concrete instance.
example : downGrid 3 (1 / 2) 2 = [5 / 2, 2] := by norm_num [downGrid]

example : (gridInstance 3 (1 / 2) 2).head? = some (3, Rgap 3 / (3 + Rgap 3)) := by
  simp [gridInstance, downGrid, gridTri]

example : (gridInstance 3 (1 / 2) 2).length = 3 := by simp [gridInstance, downGrid, gridTri]

-- Boundary: with no step the instance is the single buyer `TRI(b, Rgap b / (b + Rgap b))`.
example (b δ : ℝ) : gridInstance b δ 0 = [(b, Rgap b / (b + Rgap b))] := by
  simp [gridInstance, downGrid, gridTri]

-- Boundary: at the largest admissible step `δ = a - 1` the factor `θ` is `0`.
example : gridTheta 2 3 1 = 0 := by norm_num [gridTheta]

-- Control: the bottom point must exceed `1`. With top `2`, step `1` and one step the bottom is `1`,
-- where `Rgap 1 = 0 < Rgap 2`, so the second buyer's `q` is negative and the list is not `Valid`.
example : ¬ Valid (gridInstance 2 1 1) := by
  intro h
  have hR : 0 < Rgap 2 := Rgap_pos (by norm_num)
  have hR1 : Rgap 2 < 1 := by
    have e : Rgap 2 = 2 * log (4 / 3) := by
      rw [Rgap, show (1 : ℝ) - ((2 : ℝ) ^ 2)⁻¹ = (4 / 3)⁻¹ by norm_num, Real.log_inv]; ring
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    linarith
  have h0 : Rgap 1 = 0 := by simp [Rgap]
  have hmem : ((1 : ℝ), (Rgap 1 - Rgap 2) / (1 + (Rgap 1 - Rgap 2))) ∈ gridInstance 2 1 1 := by
    norm_num [gridInstance, downGrid, gridTri]
  have hq := (h _ hmem).2.1
  rw [h0, zero_sub] at hq
  have : -Rgap 2 / (1 + -Rgap 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith

/-- On this three-buyer grid the original anonymous-price revenue formula is at most one,
including prices at and below one that are outside the reduced product constraint. -/
private theorem concrete_grid_ap {x : ℝ} (hx : 0 < x) : triAP (gridInstance 3 (1 / 2) 2) x ≤ 1 := by
  have hv : Valid (gridInstance 3 (1 / 2) 2) := valid_gridInstance (by norm_num) (by norm_num)
  unfold triAP
  by_cases hle : x ≤ 1
  · have hn := triProd_nonneg hv x
    nlinarith [mul_nonneg hx.le hn]
  · have h1 : 1 < x := lt_of_not_ge hle
    have hc := gridInstance_feasible (b := 3) (δ := 1 / 2) (n := 2) (by norm_num) (by norm_num) h1
    have ht : 1 - triProd (gridInstance 3 (1 / 2) 2) x ≤ (x ^ 2)⁻¹ := by linarith
    calc
      x * (1 - triProd (gridInstance 3 (1 / 2) 2) x) ≤ x * (x ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left ht hx.le
      _ = 1 / x := by field_simp
      _ ≤ 1 := (div_le_one hx).2 h1.le

-- This is a bound on one finite normalized list, not attainment of the limiting sharp ratio.
example : seqRevenueList (gridInstance 3 (1 / 2) 2) < (2.620165 : ℝ) :=
  (triangular_seqRevenue_le (valid_gridInstance (by norm_num) (by norm_num))
    (fun _ hx => concrete_grid_ap hx)).trans_lt
      MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.cStar_mem.2

end MathlibExtTest.SequentialAnonymousGap.LowerBound
