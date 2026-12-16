/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Well-stirred versus parallel-tube hepatic clearance ordering

For identical positive hepatic blood flow, unbound drug fraction and intrinsic metabolic
clearance, the parallel-tube sinusoidal model always predicts strictly greater hepatic
clearance than the well-stirred venous-equilibrium model, while both agree in
the low- and high-extraction limits (Pang–Rowland hepatic clearance ordering).

Sources: M. Rowland, L. Z. Benet, and G. G. Graham, "Clearance concepts in
pharmacokinetics", Journal of Pharmacokinetics and Biopharmaceutics 1(2) (1973), 123–136,
https://doi.org/10.1007/BF01059626; K. S. Pang and M. Rowland, "Hepatic clearance of
drugs. I. Theoretical considerations of a 'well-stirred' model and a 'parallel tube'
model", Journal of Pharmacokinetics and Biopharmaceutics 5(6) (1977), 625–653,
https://doi.org/10.1007/BF01059688.
-/

@[expose] public section

namespace WantedExt.Biology.HepaticClearanceOrderingWanted

open Filter Set Topology

/-- The well-stirred venous-equilibrium hepatic extraction ratio at
`x = fu * CLint / QH`: `x / (1 + x)`. -/
noncomputable def extractionWS (x : ℝ) : ℝ :=
  x / (1 + x)

/-- The parallel-tube sinusoidal hepatic extraction ratio at `x = fu * CLint / QH`:
`1 - e^{-x}`. -/
noncomputable def extractionPT (x : ℝ) : ℝ :=
  1 - Real.exp (-x)

/-- The well-stirred hepatic clearance `QH * fu * CLint / (QH + fu * CLint)`. -/
noncomputable def clearanceWS (QH fu CLint : ℝ) : ℝ :=
  QH * fu * CLint / (QH + fu * CLint)

/-- The parallel-tube hepatic clearance `QH * (1 - e^{-fu * CLint / QH})`. -/
noncomputable def clearancePT (QH fu CLint : ℝ) : ℝ :=
  QH * (1 - Real.exp (-(fu * CLint / QH)))

/-- **Pang–Rowland hepatic clearance ordering.** Fix hepatic blood flow `QH > 0`, unbound
blood fraction `fu ∈ (0, 1]` and intrinsic hepatic metabolic clearance `CLint > 0`, and put
`x = fu * CLint / QH > 0`. The well-stirred venous-equilibrium model predicts extraction
`E^WS = x / (1 + x)` and clearance `CL_H^WS = QH * E^WS`, while the parallel-tube sinusoidal
model predicts `E^PT = 1 - e^{-x}` and `CL_H^PT = QH * E^PT`.

1. For every `x > 0`, `0 < CL_H^WS < CL_H^PT < QH`: the parallel-tube model always predicts
   strictly greater clearance.
2. As `x → 0⁺`, both `E^WS(x) / x → 1` and `E^PT(x) / x → 1` (low-extraction
   capacity-limited limit).
3. As `x → ∞`, both `CL_H^WS → QH` and `CL_H^PT → QH`, while the surviving-fraction ratio
   `(1 - E^PT) / (1 - E^WS) = (1 + x) * e^{-x} → 0` (high-extraction perfusion-limited
   limit).

Sources: M. Rowland, L. Z. Benet, and G. G. Graham, "Clearance concepts in
pharmacokinetics", Journal of Pharmacokinetics and Biopharmaceutics 1(2) (1973), 123–136,
https://doi.org/10.1007/BF01059626; K. S. Pang and M. Rowland, "Hepatic clearance of
drugs. I. Theoretical considerations of a 'well-stirred' model and a 'parallel tube'
model", Journal of Pharmacokinetics and Biopharmaceutics 5(6) (1977), 625–653,
https://doi.org/10.1007/BF01059688. -/
public theorem hepatic_clearance_ordering
    {QH fu CLint : ℝ} (hQ : 0 < QH) (hfu : fu ∈ Ioc (0 : ℝ) 1) (hCL : 0 < CLint) :
    clearanceWS QH fu CLint = QH * extractionWS (fu * CLint / QH) ∧
    clearancePT QH fu CLint = QH * extractionPT (fu * CLint / QH) ∧
    (∀ y : ℝ, 0 < y →
      0 < QH * extractionWS y ∧
      QH * extractionWS y < QH * extractionPT y ∧
      QH * extractionPT y < QH) ∧
    Tendsto (fun y : ℝ => extractionWS y / y) (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 1) ∧
    Tendsto (fun y : ℝ => extractionPT y / y) (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 1) ∧
    Tendsto (fun y : ℝ => QH * extractionWS y) atTop (𝓝 QH) ∧
    Tendsto (fun y : ℝ => QH * extractionPT y) atTop (𝓝 QH) ∧
    (∀ y : ℝ, 0 < y →
      (1 - extractionPT y) / (1 - extractionWS y) = (1 + y) * Real.exp (-y)) ∧
    Tendsto (fun y : ℝ => (1 - extractionPT y) / (1 - extractionWS y)) atTop (𝓝 0)
    := by
  have hWS (y : ℝ) (hy : 0 < y) : extractionWS y = 1 - (1 + y)⁻¹ := by
    unfold extractionWS
    have hd : 1 + y ≠ 0 := ne_of_gt (by linarith)
    field_simp
    ring
  have hratio (y : ℝ) (hy : 0 < y) :
      (1 - extractionPT y) / (1 - extractionWS y) = (1 + y) * Real.exp (-y) := by
    rw [hWS y hy, extractionPT]
    simp only [sub_sub_cancel, div_inv_eq_mul]
    ring
  have hlowWS : Tendsto (fun y : ℝ => extractionWS y / y)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 1) := by
    have hlim : Tendsto (fun y : ℝ => (1 + y)⁻¹)
        (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 1) := by
      simpa using ((tendsto_const_nhds.add tendsto_id).inv₀
        (by norm_num : (1 : ℝ) + 0 ≠ 0)).mono_left nhdsWithin_le_nhds
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    change 0 < y at hy
    unfold extractionWS
    field_simp
  have hderiv : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
  have hlowPT : Tendsto (fun y : ℝ => extractionPT y / y)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 1) := by
    simpa [extractionPT, div_eq_mul_inv, mul_comm] using hderiv.tendsto_slope_zero_right
  have hinv : Tendsto (fun y : ℝ => (1 + y)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have hhighWS : Tendsto (fun y : ℝ => QH * extractionWS y) atTop (𝓝 QH) := by
    have hlim : Tendsto (fun y : ℝ => QH * (1 - (1 + y)⁻¹)) atTop (𝓝 QH) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul QH
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [hWS y hy]
  have hhighPT : Tendsto (fun y : ℝ => QH * extractionPT y) atTop (𝓝 QH) := by
    simpa [extractionPT] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero).const_mul QH
  have htail : Tendsto (fun y : ℝ => (1 - extractionPT y) / (1 - extractionWS y))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun y : ℝ => (1 + y) * Real.exp (-y)) atTop (𝓝 0) := by
      simpa [add_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.add
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (hratio y hy).symm
  refine ⟨?_, rfl, ?_, hlowWS, hlowPT, hhighWS, hhighPT, hratio, htail⟩
  · unfold clearanceWS extractionWS
    have hp : 0 < fu * CLint := mul_pos hfu.1 hCL
    have hd : QH + fu * CLint ≠ 0 := ne_of_gt (add_pos hQ hp)
    field_simp
  · intro y hy
    have hd : 0 < 1 + y := by linarith
    have he : Real.exp (-y) < (1 + y)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_lt_inv₀ (Real.exp_pos y) hd |>.2
        (by simpa [add_comm] using Real.add_one_lt_exp hy.ne')
    have hord : extractionWS y < extractionPT y := by
      rw [hWS y hy, extractionPT]
      linarith
    refine ⟨mul_pos hQ (div_pos hy hd), mul_lt_mul_of_pos_left hord hQ, ?_⟩
    have hlt : extractionPT y < 1 := by
      unfold extractionPT
      linarith [Real.exp_pos (-y)]
    simpa using mul_lt_mul_of_pos_left hlt hQ

end WantedExt.Biology.HepaticClearanceOrderingWanted
