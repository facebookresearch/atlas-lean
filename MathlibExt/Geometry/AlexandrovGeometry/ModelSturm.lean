/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Geometry.AlexandrovGeometry.FourPointComparison

import MathlibExt.Analysis.ODE.SturmComparison
import MathlibExt.Geometry.AlexandrovGeometry.ModelTrigQuotient
import MathlibExt.MeasureTheory.Integral.IntervalIntegral.MonotoneRatio

/-!
# Sturm-type bounds and monotone ratios for the model sine

This file specialises `MathlibExt.Analysis.ODE.SturmComparison` and
`MathlibExt.MeasureTheory.Integral.IntervalIntegral.MonotoneRatio` to the model sine
`sn_κ = AlexandrovGeometry.modelSin κ`, whose derivative is the model cosine
`cs_κ = AlexandrovGeometry.modelCos κ`. Throughout, `b ≤ π / √κ` when `κ > 0`, so that `sn_κ > 0`
on `(0, b)`.

## Main results

* `AlexandrovGeometry.monotoneOn_div_modelSin_sq_of_energy_inequality` and
  `AlexandrovGeometry.modelSin_sq_mul_le_of_energy_inequality`: if `w' = 2 ψ`, `ψ' = P` on
  `(0, b)`, `w` is continuous from the right at `0`, `ψ` has right derivative `P (0)` at `0`,
  `w (0) = ψ (0) = 0`, `w > 0` on `(0, b)`, and `ψ ^ 2 ≤ w E`, `E - κ w ≤ P` there, then
  `w / sn_κ ^ 2` is monotone on `(0, b)` and `sn_κ (t) ^ 2 P (0) ≤ w (t)`.
* `AlexandrovGeometry.le_modelSin_sq_mul_of_mul_sub_mul_nonpos`: if instead
  `sn_κ ψ - cs_κ w ≤ 0` on `(0, b)`, then `w (t) ≤ sn_κ (t) ^ 2 P (0)`.
* `AlexandrovGeometry.antitoneOn_integral_div_integral_modelSin_pow`: for `m : ℕ` and `Θ`
  continuous on `[0, b]`, if `Θ / sn_κ ^ m` is antitone on `(0, b]` (now with `b < π / √κ` when
  `κ > 0`), then
  `R ↦ (∫ t in 0..R, Θ t) / (∫ t in 0..R, sn_κ t ^ m)` is antitone on `(0, b]`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer, 2018, Theorem 11.9 (the
  scalar estimates in its proof) and Theorem 11.19 (the integration step of its proof).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set MeasureTheory

namespace AlexandrovGeometry

variable {w ψ P E : ℝ → ℝ} {κ b : ℝ}

/-- On `(0, b)`, with `b ≤ π / √κ` when `κ > 0`, the model sine is positive. -/
private theorem modelSin_pos_of_mem_Ioo (hb : 0 < κ → b ≤ Real.pi / √κ) {s : ℝ}
    (hs : s ∈ Ioo 0 b) : 0 < modelSin κ s :=
  modelSin_pos hs.1 fun hκ ↦ hs.2.trans_le (hb hκ)

/-- **Monotone ratio for the model sine.** Let `b ≤ π / √κ` if `κ > 0`. Let `w' = 2 ψ` and
`ψ' = P` on `(0, b)`, with `w` continuous from the right at `0`, `w (0) = 0` and `w > 0` on
`(0, b)`. If for some `E` the inequalities `ψ ^ 2 ≤ w E` and `E - κ w ≤ P` hold on `(0, b)`, then
`w / sn_κ ^ 2` is monotone on `(0, b)`. -/
theorem monotoneOn_div_modelSin_sq_of_energy_inequality (hb : 0 < κ → b ≤ Real.pi / √κ)
    (hw : ∀ s ∈ Ioo 0 b, HasDerivAt w (2 * ψ s) s) (hψ : ∀ s ∈ Ioo 0 b, HasDerivAt ψ (P s) s)
    (hw₀ : ContinuousWithinAt w (Ici 0) 0) (hw0 : w 0 = 0) (hwpos : ∀ s ∈ Ioo 0 b, 0 < w s)
    (hcs : ∀ s ∈ Ioo 0 b, ψ s ^ 2 ≤ w s * E s) (hP : ∀ s ∈ Ioo 0 b, E s - κ * w s ≤ P s) :
    MonotoneOn (fun s ↦ w s / modelSin κ s ^ 2) (Ioo 0 b) :=
  monotoneOn_div_sq_of_energy_inequality hw hψ (fun s _ ↦ hasDerivAt_modelSin κ s)
    (fun s _ ↦ hasDerivAt_modelCos κ s) hw₀
    (hasDerivAt_modelCos κ 0).continuousAt.continuousWithinAt hw0
    (fun _ hs ↦ modelSin_pos_of_mem_Ioo hb hs) hwpos hcs hP

/-- **Lower bound by the model sine.** Let `b ≤ π / √κ` if `κ > 0`. Let `w' = 2 ψ` and `ψ' = P` on
`(0, b)`, with `w` continuous from the right at `0`, `ψ` having right derivative `P (0)` at `0`,
`w (0) = ψ (0) = 0` and `w > 0` on `(0, b)`. If for some `E` the inequalities `ψ ^ 2 ≤ w E` and
`E - κ w ≤ P` hold on `(0, b)`, then `sn_κ (t) ^ 2 P (0) ≤ w (t)` for every `t ∈ (0, b)`. -/
theorem modelSin_sq_mul_le_of_energy_inequality (hb : 0 < κ → b ≤ Real.pi / √κ)
    (hw : ∀ s ∈ Ioo 0 b, HasDerivAt w (2 * ψ s) s) (hψ : ∀ s ∈ Ioo 0 b, HasDerivAt ψ (P s) s)
    (hw₀ : ContinuousWithinAt w (Ici 0) 0) (hψ₀ : HasDerivWithinAt ψ (P 0) (Ici 0) 0)
    (hw0 : w 0 = 0) (hψ0 : ψ 0 = 0) (hwpos : ∀ s ∈ Ioo 0 b, 0 < w s)
    (hcs : ∀ s ∈ Ioo 0 b, ψ s ^ 2 ≤ w s * E s) (hP : ∀ s ∈ Ioo 0 b, E s - κ * w s ≤ P s) :
    ∀ t ∈ Ioo 0 b, modelSin κ t ^ 2 * P 0 ≤ w t :=
  sq_mul_le_of_energy_inequality hw hψ (fun s _ ↦ hasDerivAt_modelSin κ s)
    (fun s _ ↦ hasDerivAt_modelCos κ s) hw₀ hψ₀ (hasDerivAt_modelSin κ 0).hasDerivWithinAt
    (hasDerivAt_modelCos κ 0).continuousAt.continuousWithinAt hw0 hψ0 (modelSin_zero_right κ)
    (modelCos_zero_right κ) (fun _ hs ↦ modelSin_pos_of_mem_Ioo hb hs) hwpos hcs hP

/-- **Upper bound by the model sine.** Let `b ≤ π / √κ` if `κ > 0`. Let `w' = 2 ψ` on `(0, b)`, with
`w` continuous from the right at `0`, `ψ` having right derivative `P (0)` at `0` and
`w (0) = ψ (0) = 0`. If `sn_κ ψ - cs_κ w ≤ 0` on `(0, b)`, then `w (t) ≤ sn_κ (t) ^ 2 P (0)` for
every `t ∈ (0, b)`. -/
theorem le_modelSin_sq_mul_of_mul_sub_mul_nonpos (hb : 0 < κ → b ≤ Real.pi / √κ)
    (hw : ∀ s ∈ Ioo 0 b, HasDerivAt w (2 * ψ s) s) (hw₀ : ContinuousWithinAt w (Ici 0) 0)
    (hψ₀ : HasDerivWithinAt ψ (P 0) (Ici 0) 0) (hw0 : w 0 = 0) (hψ0 : ψ 0 = 0)
    (hA : ∀ s ∈ Ioo 0 b, modelSin κ s * ψ s - modelCos κ s * w s ≤ 0) :
    ∀ t ∈ Ioo 0 b, w t ≤ modelSin κ t ^ 2 * P 0 :=
  le_sq_mul_of_mul_sub_mul_nonpos hw (fun s _ ↦ hasDerivAt_modelSin κ s) hw₀ hψ₀
    (hasDerivAt_modelSin κ 0).hasDerivWithinAt hw0 hψ0 (modelSin_zero_right κ)
    (modelCos_zero_right κ) (fun _ hs ↦ modelSin_pos_of_mem_Ioo hb hs) hA

/-- **Monotone ratio of integrals against the model sine.** Let `b < π / √κ` if `κ > 0`, let `m` be
a natural number and `Θ : ℝ → ℝ` continuous on `[0, b]`. If `Θ / sn_κ ^ m` is antitone on `(0, b]`,
then `R ↦ (∫ t in 0..R, Θ t) / (∫ t in 0..R, sn_κ t ^ m)` is antitone on `(0, b]`. -/
theorem antitoneOn_integral_div_integral_modelSin_pow {Θ : ℝ → ℝ} (m : ℕ)
    (hb : 0 < κ → b < Real.pi / √κ) (hΘ : ContinuousOn Θ (Icc 0 b))
    (hΘsn : AntitoneOn (fun t ↦ Θ t / modelSin κ t ^ m) (Ioc 0 b)) :
    AntitoneOn (fun R ↦ (∫ t in 0..R, Θ t) / (∫ t in 0..R, modelSin κ t ^ m)) (Ioc 0 b) := by
  have hsn : Continuous (modelSin κ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_modelSin κ t).continuousAt
  exact antitoneOn_integral_div_integral hΘ (hsn.pow m).continuousOn
    (fun t ht ↦ pow_pos (modelSin_pos ht.1 fun hκ ↦ ht.2.trans_lt (hb hκ)) m) hΘsn

end AlexandrovGeometry
