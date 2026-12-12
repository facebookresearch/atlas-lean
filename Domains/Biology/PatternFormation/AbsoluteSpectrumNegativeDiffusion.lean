/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import WantedExt.Biology.SignChangingDiffusionWanted
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# Absolute spectrum and the minimal speed of negative-diffusion logistic fronts

For the sign-changing-diffusivity logistic equation `U_t = (D(U)U_x)_x + λU(1−U)` with
`D(0) = D_i`, `D(1) = D_g`, `D_i > 4 D_g > 0`, and a travelling wave `û(z)`, `z = x − ct`, of
speed `c`, Y. Li, P. van Heijster, R. Marangell and M. J. Simpson desingularise the
linearisation into a regular operator whose far-field behaviour is governed by the constant
matrices

`A_±(Λ) = [[0, 1], [D_±(Λ − R'_±), −c]]`,  `(D_+, R'_+) = (D_i, λ)`, `(D_-, R'_-) = (D_g, −λ)`.

The boundary of the unweighted essential spectrum is the pair of parabolas
`Λ_±(k) = −D_± k² + i c k + R'_±`, and the absolute spectra are the real half-lines
`σ⁺_abs = {Λ < λ − c²/(4D_i)}`, `σ⁻_abs = {Λ < −λ − c²/(4D_g)}`. The onset of absolute
instability is the minimal speed `c* = 2√(λ D_i)`.

This module fixes those quantities and proves the algebraic facts of the page's items 1 and 2;
the weighted-space results (items 3–5) are stated.

## Main definitions

* `farFieldMatrix`: the matrices `A_±(Λ)` as `2×2` complex matrices.
* `essBoundary`: the parabola `Λ_±(k)`.
* `absSpectrumPlus`, `absSpectrumMinus`: the two absolute-spectrum half-lines.
* `minimalSpeed`: `c* = 2√(λ D_i)`.
* `IsWeightedStable`: the right edge of the weighted essential spectrum lies strictly left of
  the imaginary axis.

## Main results

* `essBoundary_plus_zero`: `Λ_+(0) = λ > 0`, so every wave is unstable in the unweighted space.
* `absSpectrumMinus_subset`: `σ⁻_abs` lies in the open left half-line.
* `absSpectrumPlus_subset_iff`: `σ⁺_abs` lies in the open left half-line iff `c ≥ c*`, and at
  `c = c*` its supremum is `0`.

The weighted-stability dichotomy of items 3–5 is stated in
`WantedExt.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusionWanted`.

## References

* Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, "Travelling wave solutions in a
  negative nonlinear diffusion–reaction model", *Journal of Mathematical Biology* 81 (2020),
  1495–1522, <https://doi.org/10.1007/s00285-020-01547-1>, Section 3, equations (35)–(37).
-/

open Complex Matrix

@[expose] public section

namespace Domains.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusion

/-- **Parameters of the spectral problem**: the two far-field diffusivities `D_i` (at the
`+∞` state `0`) and `D_g` (at the `−∞` state `1`), the proliferation rate `λ`, and the wave
speed `c`, in the regime `D_i > 4 D_g > 0`, `λ > 0`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
Section 3. -/
structure Params where
  /-- Diffusivity at the leading edge (the `0` state). -/
  Di : ℝ
  /-- Diffusivity at the trailing edge (the `1` state). -/
  Dg : ℝ
  /-- Proliferation rate. -/
  lam : ℝ
  /-- Wave speed. -/
  c : ℝ

namespace Params

variable (P : Params)

/-- The standing regime `λ > 0` and `D_i > 4 D_g > 0`. -/
structure Admissible : Prop where
  /-- Positive proliferation. -/
  lam_pos : 0 < P.lam
  /-- Positive grouped diffusivity. -/
  Dg_pos : 0 < P.Dg
  /-- The leading diffusivity dominates. -/
  Di_gt : 4 * P.Dg < P.Di

/-- The far-field diffusivity `D_+ = D_i` at `+∞`, `D_- = D_g` at `−∞`
(`true` selects the leading edge). -/
def farD (plus : Bool) : ℝ := if plus then P.Di else P.Dg

/-- The far-field reaction slope `R'_+ = λ` at `+∞`, `R'_- = −λ` at `−∞`. -/
def farR (plus : Bool) : ℝ := if plus then P.lam else -P.lam

/-- **The far-field matrix** `A_±(Λ) = [[0, 1], [D_±(Λ − R'_±), −c]]` of the desingularised
operator.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
Section 3, the matrices `A_±(Λ)`. -/
noncomputable def farFieldMatrix (plus : Bool) (Λ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; (P.farD plus : ℂ) * (Λ - (P.farR plus : ℂ)), (-P.c : ℂ)]

/-- **The essential-spectrum boundary parabola** `Λ_±(k) = −D_± k² + i c k + R'_±`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
Section 3, equation preceding (35). -/
noncomputable def essBoundary (plus : Bool) (k : ℝ) : ℂ :=
  (-(P.farD plus) * k ^ 2 + P.farR plus : ℝ) + (P.c * k : ℝ) * Complex.I

/-- **The absolute spectrum at the leading edge**, the half-line `{Λ < λ − c²/(4 D_i)}`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
equation (35). -/
def absSpectrumPlus : Set ℝ := {Λ | Λ < P.lam - P.c ^ 2 / (4 * P.Di)}

/-- **The absolute spectrum at the trailing edge**, the half-line `{Λ < −λ − c²/(4 D_g)}`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
equation (36). -/
def absSpectrumMinus : Set ℝ := {Λ | Λ < -P.lam - P.c ^ 2 / (4 * P.Dg)}

/-- **The minimal speed** `c* = 2√(λ D_i)`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
Section 3 (`c* = 2√(λ D_i)`). -/
noncomputable def minimalSpeed : ℝ := 2 * Real.sqrt (P.lam * P.Di)

/-- **The parabola at the leading edge has value `λ` at `k = 0`.** Since `λ > 0`, the
unweighted essential spectrum reaches the positive real axis and every wave is spectrally
unstable there.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
Section 3, item 1. -/
@[simp] theorem essBoundary_plus_zero : P.essBoundary true 0 = (P.lam : ℂ) := by
  simp [essBoundary, farD, farR]

/-- **The trailing absolute spectrum lies in the open left half-line.** For admissible
parameters `σ⁻_abs ⊆ (−∞, 0)`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
item 2. -/
theorem absSpectrumMinus_subset (hP : P.Admissible) :
    P.absSpectrumMinus ⊆ Set.Iio 0 := by
  intro Λ hΛ
  have hc2 : 0 ≤ P.c ^ 2 := sq_nonneg _
  have hDg : 0 < P.Dg := hP.Dg_pos
  have h1 : 0 ≤ P.c ^ 2 / (4 * P.Dg) := by positivity
  have hmem : Λ < -P.lam - P.c ^ 2 / (4 * P.Dg) := hΛ
  simp only [Set.mem_Iio]
  nlinarith [hP.lam_pos, h1, hmem]

/-- **The leading absolute spectrum lies in the open left half-line exactly when its supremum
is nonpositive**, that is when `λ ≤ c²/(4 D_i)`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
item 2 and equation (35). -/
theorem absSpectrumPlus_subset_iff :
    P.absSpectrumPlus ⊆ Set.Iio 0 ↔ P.lam ≤ P.c ^ 2 / (4 * P.Di) := by
  have hsup : P.lam - P.c ^ 2 / (4 * P.Di) ≤ 0 ↔ P.lam ≤ P.c ^ 2 / (4 * P.Di) := by
    rw [sub_nonpos]
  rw [← hsup]
  constructor
  · intro h
    by_contra hpos
    rw [not_le] at hpos
    have hmid : (P.lam - P.c ^ 2 / (4 * P.Di)) / 2 ∈ P.absSpectrumPlus :=
      (by linarith : (P.lam - P.c ^ 2 / (4 * P.Di)) / 2 < P.lam - P.c ^ 2 / (4 * P.Di))
    have := h hmid
    rw [Set.mem_Iio] at this
    linarith
  · intro h Λ hΛ
    have hΛ' : Λ < P.lam - P.c ^ 2 / (4 * P.Di) := hΛ
    rw [Set.mem_Iio]; linarith

/-- **At the minimal speed the supremum of the leading absolute spectrum is `0`.** Since
`c* = 2√(λ D_i)`, `λ − (c*)²/(4 D_i) = 0`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
item 2 ("at `c = c*` its supremum is `0`"). -/
theorem absSpectrumPlus_sup_eq_zero_at_minimalSpeed (hP : P.Admissible)
    (hc : P.c = P.minimalSpeed) : P.lam - P.c ^ 2 / (4 * P.Di) = 0 := by
  have hDi : 0 < P.Di := by linarith [hP.Di_gt, hP.Dg_pos]
  rw [hc, minimalSpeed, mul_pow, Real.sq_sqrt (by nlinarith [hP.lam_pos, hDi])]
  field_simp
  ring

/-- **Above the minimal speed the supremum is strictly negative**, so `σ⁺_abs` lies in the
open left half-line.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
item 2. -/
theorem absSpectrumPlus_subset_of_minimalSpeed_lt (hP : P.Admissible)
    (hc : P.minimalSpeed < P.c) : P.absSpectrumPlus ⊆ Set.Iio 0 := by
  have hDi : 0 < P.Di := by linarith [hP.Di_gt, hP.Dg_pos]
  have hm : 0 ≤ P.minimalSpeed := by
    rw [minimalSpeed]; positivity
  rw [P.absSpectrumPlus_subset_iff, le_div_iff₀ (by positivity)]
  have hsq : P.minimalSpeed ^ 2 < P.c ^ 2 := by nlinarith [hc, hm]
  have hmsq : P.minimalSpeed ^ 2 = 4 * (P.lam * P.Di) := by
    rw [minimalSpeed, mul_pow, Real.sq_sqrt (by nlinarith [hP.lam_pos, hDi])]; ring
  nlinarith [hsq, hmsq]

end Params

end Domains.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusion

