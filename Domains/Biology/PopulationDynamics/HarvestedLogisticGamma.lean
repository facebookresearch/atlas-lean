/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The Gamma stationary law of the harvested stochastic logistic model

A population with growth rate `r > 0` and carrying capacity `K > 0`, harvested at per-capita
rate `λ ∈ [0, r)` under multiplicative noise of intensity `ε > 0`, follows

`dX = [rX(1 − X/K) − λX] dt + ε X dB`.

With `r₁ = r − λ`, `K₁ = K(1 − λ/r)` the drift is `r₁ X(1 − X/K₁)`, and in `Y = X/K₁`,
`τ = r₁ t` the equation becomes `dY = Y(1 − Y) dτ + γ Y dB`, `γ = ε/√(r − λ)`. When `γ² < 2`
the Fokker–Planck equation has the stationary density `p(y) = M y^{2/γ² − 2} e^{−2y/γ²}`, a
Gamma law of shape `2/γ² − 1` and scale `γ²/2`, with mode `max(1 − γ², 0)`.

## Main definitions

* `drift`, `diffusion`: the coefficients of the original SDE.
* `r1`, `K1`, `gamma`: the rescaling constants.
* `statDensity`, `shape`, `scale`, `mode`, `normConst`: the stationary density, its Gamma
  parameters and its normalising constant.
* `generator`: `L f y = y(1 − y) f'(y) + (γ²/2) y² f''(y)`.
* `IsStationaryDensity`: the zero-flux (stationary Fokker–Planck) condition on `(0, ∞)`.

## Main results

* `drift_eq`: `rX(1 − X/K) − λX = r₁ X(1 − X/K₁)`.
* `statDensity_eq_gammaPDFReal`: the density is Mathlib's Gamma density of shape `2/γ² − 1`
  and rate `2/γ²`, and `lintegral_statDensity_eq_one` normalises it on `(0, ∞)`.
* `isStationaryDensity_statDensity`: it solves the stationary Fokker–Planck equation in
  zero-flux form, and `exists_eq_statDensity_of_isStationaryDensity` shows every zero-flux
  solution is of this form.
* `not_integrableOn_statDensity_of_ge`: for `γ² ≥ 2` no zero-flux solution is integrable near
  the origin, so no stationary density exists.
* `statDensity_le_statDensity_mode`: the mode `max(1 − γ², 0)` maximises the density.
* `statExists_iff`: the stationary density exists (`γ² < 2`) iff `ε² < 2(r − λ)`.
* `tendsto_statDensity_zero_of_lt`, `tendsto_statDensity_of_eq_one`,
  `tendsto_statDensity_atTop_of_gt`: the near-zero transition at `γ² = 1`.

The explicit strong solution and the extinction result are stated in
`WantedExt.Biology.PopulationDynamics.HarvestedLogisticGammaWanted`.

## References

* A. Tesfay, D. Tesfay, J. Brannan and J. Duan, "A logistic-harvest model with Allee effect
  under multiplicative noise", *Stochastics and Dynamics* 21 (2021), 2150044,
  <https://doi.org/10.1142/S0219493721500441>; read in arXiv:2008.01692v1, Section 3.2,
  equations (3.4)–(3.8) (the explicit solution) and Section 3.3, Theorem 1 (the stationary
  density).
-/

open Real

@[expose] public section

namespace Domains.Biology.PopulationDynamics.HarvestedLogisticGamma

/-- **Parameters of the harvested stochastic logistic model**: growth rate `r`, carrying
capacity `K`, harvesting rate `λ` and noise intensity `ε`. -/
structure Params where
  /-- Intrinsic growth rate. -/
  r : ℝ
  /-- Carrying capacity. -/
  K : ℝ
  /-- Per-capita harvesting rate. -/
  lam : ℝ
  /-- Noise intensity. -/
  eps : ℝ

namespace Params

variable (P : Params)

/-- The standing regime: `r, K, ε > 0` and `0 ≤ λ < r`. -/
structure Admissible : Prop where
  /-- Positive growth rate. -/
  r_pos : 0 < P.r
  /-- Positive carrying capacity. -/
  K_pos : 0 < P.K
  /-- Positive noise. -/
  eps_pos : 0 < P.eps
  /-- Nonnegative harvesting. -/
  lam_nonneg : 0 ≤ P.lam
  /-- Harvesting below the growth rate. -/
  lam_lt : P.lam < P.r

/-- **The drift** of the original SDE, `rX(1 − X/K) − λX`. -/
noncomputable def drift (x : ℝ) : ℝ := P.r * x * (1 - x / P.K) - P.lam * x

/-- **The diffusion coefficient** of the original SDE, `εX`. -/
def diffusion (x : ℝ) : ℝ := P.eps * x

/-- **The net growth rate after harvesting**, `r₁ = r − λ`. -/
def r1 : ℝ := P.r - P.lam

/-- **The harvested carrying capacity**, `K₁ = K(1 − λ/r)`. -/
noncomputable def K1 : ℝ := P.K * (1 - P.lam / P.r)

/-- **The rescaled noise intensity**, `γ = ε/√(r − λ)`. -/
noncomputable def gamma : ℝ := P.eps / Real.sqrt (P.r - P.lam)

/-- **The drift in the harvested parametrisation**: `rX(1 − X/K) − λX = r₁ X(1 − X/K₁)`.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.2, equations (3.4)–(3.8) (arXiv:2008.01692v1). -/
theorem drift_eq (hP : P.Admissible) (x : ℝ) :
    P.drift x = P.r1 * x * (1 - x / P.K1) := by
  have hr := hP.r_pos
  have hK := hP.K_pos
  have hrl : 0 < P.r - P.lam := by linarith [hP.lam_lt]
  have hK1 : P.K1 ≠ 0 := by
    rw [K1]
    have : (1 : ℝ) - P.lam / P.r > 0 := by
      rw [gt_iff_lt, sub_pos, div_lt_one hr]; linarith [hP.lam_lt]
    positivity
  rw [drift, r1, K1]
  field_simp
  ring

end Params

/-- **The stationary density** `p(y) = M y^{2/γ² − 2} e^{−2y/γ²}` on `(0, ∞)`, with `M` the
Gamma normalising constant.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.3, Theorem 1 (arXiv:2008.01692v1). -/
noncomputable def statDensity (gamma M y : ℝ) : ℝ :=
  M * y ^ (2 / gamma ^ 2 - 2) * Real.exp (-2 * y / gamma ^ 2)

/-- **The Gamma shape** `2/γ² − 1`. -/
noncomputable def shape (gamma : ℝ) : ℝ := 2 / gamma ^ 2 - 1

/-- **The Gamma scale** `γ²/2`. -/
noncomputable def scale (gamma : ℝ) : ℝ := gamma ^ 2 / 2

/-- **The mode** of the stationary density, `max(1 − γ², 0)`. -/
noncomputable def mode (gamma : ℝ) : ℝ := max (1 - gamma ^ 2) 0

/-- **The generator** `L f y = y(1 − y) f'(y) + (γ²/2) y² f''(y)` of the rescaled equation
`dY = Y(1 − Y) dτ + γ Y dB`.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.2 (arXiv:2008.01692v1). -/
noncomputable def generator (gamma : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  y * (1 - y) * deriv f y + gamma ^ 2 / 2 * y ^ 2 * deriv (deriv f) y

/-- **The zero-flux (stationary Fokker–Planck) condition** for the rescaled equation
`dY = Y(1 − Y) dτ + γ Y dB`: the probability flux `μ(y) p(y) − ½(σ²(y) p(y))'` vanishes on
`(0, ∞)`, with `μ(y) = y(1 − y)` and `σ²(y) = γ² y²`.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.3, Theorem 1 (arXiv:2008.01692v1). -/
def IsStationaryDensity (gamma : ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ y : ℝ, 0 < y →
    HasDerivAt (fun z => gamma ^ 2 / 2 * z ^ 2 * p z) (y * (1 - y) * p y) y

/-- **The Gamma shape, scale and mode** in terms of `γ`. -/
theorem shape_scale_mode (gamma : ℝ) :
    shape gamma = 2 / gamma ^ 2 - 1 ∧ scale gamma = gamma ^ 2 / 2 ∧
      mode gamma = max (1 - gamma ^ 2) 0 := ⟨rfl, rfl, rfl⟩


/-! ### The Gamma identification, stationarity and normalisation -/

/-- **The normalising constant** `M = (2/γ²)^{a} / Γ(a)` with `a = 2/γ² − 1` the shape, so
that `statDensity γ M` is the Gamma density of shape `a` and rate `2/γ²`.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.3, Theorem 1 (arXiv:2008.01692v1). -/
noncomputable def normConst (gamma : ℝ) : ℝ :=
  (2 / gamma ^ 2) ^ (shape gamma) / Real.Gamma (shape gamma)

/-- **The stationary density is the Gamma density** of shape `2/γ² − 1` and rate `2/γ²`
(scale `γ²/2`): `statDensity γ (normConst γ) y = gammaPDFReal (shape γ) (1/scale γ) y` for
`y ≥ 0`.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.3, Theorem 1 (arXiv:2008.01692v1). -/
theorem statDensity_eq_gammaPDFReal {gamma : ℝ} (hγ : gamma ≠ 0) {y : ℝ} (hy : 0 ≤ y) :
    statDensity gamma (normConst gamma) y =
      ProbabilityTheory.gammaPDFReal (shape gamma) (1 / scale gamma) y := by
  have hinv : 1 / scale gamma = 2 / gamma ^ 2 := by
    rw [scale]; field_simp
  simp only [ProbabilityTheory.gammaPDFReal, hy, ↓reduceIte]
  rw [hinv, statDensity, normConst, shape]
  ring_nf

/-- **The density integrates to one on the positive half-line** when the shape is positive,
that is when `γ² < 2`, so `statDensity γ (normConst γ)` is a probability density there. The
converse — that no normalisable solution exists for `γ² ≥ 2` — is
`not_integrableOn_statDensity_of_ge`.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.3, Theorem 1 (arXiv:2008.01692v1). -/
theorem lintegral_statDensity_eq_one {gamma : ℝ} (hγ0 : 0 < gamma) (hγ : gamma ^ 2 < 2) :
    ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (statDensity gamma (normConst gamma) y) = 1 := by
  have hsq : 0 < gamma ^ 2 := by positivity
  have hshape : 0 < shape gamma := by
    rw [shape, sub_pos, lt_div_iff₀ hsq]; linarith
  have hrate : 0 < 1 / scale gamma := by rw [scale]; positivity
  have hone := ProbabilityTheory.lintegral_gammaPDF_eq_one hshape hrate
  have hsplit := MeasureTheory.lintegral_add_compl
    (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (ProbabilityTheory.gammaPDF (shape gamma) (1 / scale gamma))
    (measurableSet_Ioi (a := (0 : ℝ)))
  have hcompl : ∫⁻ y in (Set.Ioi (0 : ℝ))ᶜ,
      ProbabilityTheory.gammaPDF (shape gamma) (1 / scale gamma) y = 0 := by
    rw [Set.compl_Ioi, MeasureTheory.setLIntegral_congr
      (MeasureTheory.Iio_ae_eq_Iic (a := (0 : ℝ))).symm,
      MeasureTheory.setLIntegral_congr_fun measurableSet_Iio
        (fun x (hx : x < 0) => ProbabilityTheory.gammaPDF_of_neg hx),
      MeasureTheory.lintegral_zero]
  have hIoi : ∫⁻ y in Set.Ioi (0 : ℝ),
      ProbabilityTheory.gammaPDF (shape gamma) (1 / scale gamma) y = 1 := by
    rw [hone, hcompl, add_zero] at hsplit; exact hsplit
  rw [← hIoi]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun y (hy : 0 < y) => ?_)
  rw [ProbabilityTheory.gammaPDF, statDensity_eq_gammaPDFReal hγ0.ne' hy.le]


/-- **The density solves the stationary Fokker–Planck equation in zero-flux form.** For any
constant `M`, `statDensity γ M` satisfies `IsStationaryDensity γ`: the probability flux of
`dY = Y(1−Y)dτ + γY dB` vanishes on `(0, ∞)`.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.3, Theorem 1 (arXiv:2008.01692v1). -/
theorem isStationaryDensity_statDensity {gamma : ℝ} (hγ : gamma ≠ 0) (M : ℝ) :
    IsStationaryDensity gamma (statDensity gamma M) := by
  intro y hy
  have hsq : (0 : ℝ) < gamma ^ 2 := by positivity
  set b : ℝ := 2 / gamma ^ 2 - 2 with hb
  set r : ℝ := 2 / gamma ^ 2 with hr
  have hbr : b + 2 = r := by rw [hb, hr]; ring
  -- the function equals (γ²M/2) · z^(b+2) · e^{−rz} near y
  have hEq : ∀ z : ℝ, 0 < z →
      gamma ^ 2 / 2 * z ^ 2 * statDensity gamma M z
        = gamma ^ 2 * M / 2 * (z ^ (b + 2) * Real.exp (-r * z)) := by
    intro z hz
    rw [statDensity, ← hb]
    have hpow : z ^ (b + 2) = z ^ b * z ^ 2 := by
      rw [Real.rpow_add hz]
      congr 1
      rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hexp : Real.exp (-2 * z / gamma ^ 2) = Real.exp (-r * z) := by
      congr 1; rw [hr]; field_simp
    rw [hpow, hexp]; ring
  -- derivative of the clean form
  have h1 : HasDerivAt (fun z : ℝ => z ^ (b + 2)) ((b + 2) * y ^ (b + 2 - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy.ne')
  have h2 : HasDerivAt (fun z : ℝ => Real.exp (-r * z)) (Real.exp (-r * y) * -r) y := by
    have hlin : HasDerivAt (fun z : ℝ => -r * z) (-r) y := by
      simpa using (hasDerivAt_id y).const_mul (-r)
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-r * y)).comp y hlin
  have hprod := (h1.mul h2).const_mul (gamma ^ 2 * M / 2)
  -- the derivative value equals y(1−y)·p(y)
  have hval : gamma ^ 2 * M / 2 *
      ((b + 2) * y ^ (b + 2 - 1) * Real.exp (-r * y) + y ^ (b + 2) * (Real.exp (-r * y) * -r))
        = y * (1 - y) * statDensity gamma M y := by
    have h21 : b + 2 - 1 = b + 1 := by ring
    have hy1 : y ^ (b + 1) = y ^ b * y := by
      rw [Real.rpow_add hy, Real.rpow_one]
    have hy2 : y ^ (b + 2) = y ^ b * y ^ 2 := by
      rw [Real.rpow_add hy]
      congr 1
      rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hexp : Real.exp (-2 * y / gamma ^ 2) = Real.exp (-r * y) := by
      congr 1; rw [hr]; field_simp
    rw [statDensity, ← hb, hexp, h21, hy1, hy2, hbr]
    have hrv : gamma ^ 2 * r = 2 := by rw [hr]; field_simp
    have hE := Real.exp (-r * y)
    linear_combination (M * (y ^ b) * Real.exp (-r * y) * (y - y ^ 2) / 2) * hrv
  rw [← hval]
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hy] with z hz using hEq z hz

/-- **The stationary density exists exactly when `ε² < 2(r − λ)`.** In the admissible regime
`γ² < 2` is equivalent to `ε² < 2(r − λ)`.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.3, Theorem 1 (arXiv:2008.01692v1). -/
theorem statExists_iff {P : Params} (hP : P.Admissible) :
    P.gamma ^ 2 < 2 ↔ P.eps ^ 2 < 2 * (P.r - P.lam) := by
  have hrl : 0 < P.r - P.lam := by linarith [hP.lam_lt]
  have hsq : P.gamma ^ 2 = P.eps ^ 2 / (P.r - P.lam) := by
    rw [Params.gamma, div_pow, Real.sq_sqrt hrl.le]
  rw [hsq, div_lt_iff₀ hrl]

/-- **Near zero the density vanishes for `γ² < 1`.** The exponent `2/γ² − 2` is then positive,
so `y^{2/γ² − 2} → 0` as `y → 0⁺`.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.3, Theorem 1 (arXiv:2008.01692v1). -/
theorem statDensity_exponent_pos {gamma : ℝ} (hγ0 : gamma ≠ 0) (hγ : gamma ^ 2 < 1) :
    0 < 2 / gamma ^ 2 - 2 := by
  have hpos : 0 < gamma ^ 2 := by positivity
  rw [sub_pos, lt_div_iff₀ hpos]
  nlinarith [hγ]

/-- **The exponent is zero exactly at `γ² = 1`.** The density then stays bounded near zero.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.3, Theorem 1 (arXiv:2008.01692v1). -/
theorem statDensity_exponent_eq_zero {gamma : ℝ} (hγ : gamma ^ 2 = 1) :
    2 / gamma ^ 2 - 2 = 0 := by rw [hγ]; norm_num

/-- **The exponent is negative for `1 < γ² < 2`.** The density then blows up near zero while
the population persists.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.3, Theorem 1 (arXiv:2008.01692v1). -/
theorem statDensity_exponent_neg {gamma : ℝ} (hγ : 1 < gamma ^ 2) :
    2 / gamma ^ 2 - 2 < 0 := by
  have hpos : 0 < gamma ^ 2 := by positivity
  rw [sub_neg, div_lt_iff₀ hpos]
  nlinarith [hγ]




/-- **The mode maximises the density.** When `γ² < 1` the mode `1 − γ²` is positive and
`statDensity γ M` attains its maximum over `(0, ∞)` there, for every positive `M`.

The proof is `log t ≤ t − 1`: with `b = 2/γ² − 2` and `r = 2/γ²` one has `b = r(1 − γ²)`, so
`b log y − r y ≤ b log m − r m` with `m = 1 − γ²`.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.3, Theorem 1 (arXiv:2008.01692v1). -/
theorem statDensity_le_statDensity_mode {gamma M : ℝ} (hγ0 : 0 < gamma) (hγ : gamma ^ 2 < 1)
    (hM : 0 < M) {y : ℝ} (hy : 0 < y) :
    statDensity gamma M y ≤ statDensity gamma M (mode gamma) := by
  have hsq : (0 : ℝ) < gamma ^ 2 := by positivity
  have hm : mode gamma = 1 - gamma ^ 2 := by rw [mode, max_eq_left (by linarith)]
  have hmpos : 0 < 1 - gamma ^ 2 := by linarith
  set b : ℝ := 2 / gamma ^ 2 - 2 with hb
  set r : ℝ := 2 / gamma ^ 2 with hr
  have hbr : b = r * (1 - gamma ^ 2) := by rw [hb, hr]; field_simp
  -- the logarithmic comparison
  have hlog : (1 - gamma ^ 2) * Real.log (y / (1 - gamma ^ 2)) ≤ y - (1 - gamma ^ 2) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy hmpos)
    have := mul_le_mul_of_nonneg_left h hmpos.le
    calc (1 - gamma ^ 2) * Real.log (y / (1 - gamma ^ 2))
        ≤ (1 - gamma ^ 2) * (y / (1 - gamma ^ 2) - 1) := this
      _ = y - (1 - gamma ^ 2) := by field_simp
  have hsplit : Real.log (y / (1 - gamma ^ 2)) = Real.log y - Real.log (1 - gamma ^ 2) :=
    Real.log_div hy.ne' hmpos.ne'
  have hkey : b * Real.log y - r * y ≤ b * Real.log (1 - gamma ^ 2) - r * (1 - gamma ^ 2) := by
    rw [hsplit] at hlog
    have hrpos : 0 < r := by rw [hr]; positivity
    have hmul := mul_le_mul_of_nonneg_left hlog hrpos.le
    rw [hbr]
    nlinarith [hmul]
  -- exponentiate
  have hexpy : statDensity gamma M y = M * Real.exp (b * Real.log y - r * y) := by
    rw [statDensity, ← hb, Real.rpow_def_of_pos hy, Real.exp_sub]
    have : Real.exp (-2 * y / gamma ^ 2) = (Real.exp (r * y))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; rw [hr]; field_simp
    rw [this, mul_comm b (Real.log y)]
    field_simp
  have hexpm : statDensity gamma M (mode gamma)
      = M * Real.exp (b * Real.log (1 - gamma ^ 2) - r * (1 - gamma ^ 2)) := by
    rw [hm, statDensity, ← hb, Real.rpow_def_of_pos hmpos, Real.exp_sub]
    have : Real.exp (-2 * (1 - gamma ^ 2) / gamma ^ 2) = (Real.exp (r * (1 - gamma ^ 2)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; rw [hr]; field_simp
    rw [this, mul_comm b (Real.log (1 - gamma ^ 2))]
    field_simp
  rw [hexpy, hexpm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hkey) hM.le

/-! ### Uniqueness of the zero-flux solution -/

/-- The flux kernel `h(y) = y^{2/γ²} e^{−2y/γ²}`, the solution of `h' = (2(1−y)/(γ²y)) h`. -/
private noncomputable def fluxKernel (gamma y : ℝ) : ℝ :=
  y ^ (2 / gamma ^ 2) * Real.exp (-2 * y / gamma ^ 2)

private theorem fluxKernel_pos {gamma y : ℝ} (hy : 0 < y) : 0 < fluxKernel gamma y := by
  rw [fluxKernel]
  exact mul_pos (Real.rpow_pos_of_pos hy _) (Real.exp_pos _)

private theorem hasDerivAt_fluxKernel {gamma : ℝ} (hγ : gamma ≠ 0) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fluxKernel gamma)
      (2 * (1 - y) / (gamma ^ 2 * y) * fluxKernel gamma y) y := by
  have hsq : (0 : ℝ) < gamma ^ 2 := by positivity
  set r : ℝ := 2 / gamma ^ 2 with hr
  have h1 : HasDerivAt (fun z : ℝ => z ^ r) (r * y ^ (r - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy.ne')
  have h2 : HasDerivAt (fun z : ℝ => Real.exp (-2 * z / gamma ^ 2))
      (Real.exp (-2 * y / gamma ^ 2) * -r) y := by
    have hlin : HasDerivAt (fun z : ℝ => -2 * z / gamma ^ 2) (-r) y := by
      have : HasDerivAt (fun z : ℝ => -2 * z / gamma ^ 2) (-2 / gamma ^ 2) y := by
        simpa [div_eq_mul_inv, mul_assoc] using
          ((hasDerivAt_id y).const_mul (-2 : ℝ)).div_const (gamma ^ 2)
      rw [hr]; simpa [neg_div] using this
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-2 * y / gamma ^ 2)).comp y hlin
  have hprod := h1.mul h2
  have hval : r * y ^ (r - 1) * Real.exp (-2 * y / gamma ^ 2) +
      y ^ r * (Real.exp (-2 * y / gamma ^ 2) * -r)
        = 2 * (1 - y) / (gamma ^ 2 * y) * fluxKernel gamma y := by
    have hy1 : y ^ r = y ^ (r - 1) * y := by
      rw [← Real.rpow_add_one hy.ne' (r - 1)]; ring_nf
    rw [fluxKernel, hy1, hr]
    field_simp
    ring
  rw [← hval]
  exact hprod

/-- **The zero-flux solution is unique up to a constant.** Every solution of the stationary
Fokker–Planck equation in zero-flux form on `(0, ∞)` is `statDensity γ M` for some `M`.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.3, Theorem 1 (arXiv:2008.01692v1). -/
theorem exists_eq_statDensity_of_isStationaryDensity {gamma : ℝ} (hγ : gamma ≠ 0)
    {p : ℝ → ℝ} (hp : IsStationaryDensity gamma p) :
    ∃ M : ℝ, ∀ y : ℝ, 0 < y → p y = statDensity gamma M y := by
  have hsq : (0 : ℝ) < gamma ^ 2 := by positivity
  set g : ℝ → ℝ := fun z => gamma ^ 2 / 2 * z ^ 2 * p z with hg
  set q : ℝ → ℝ := fun z => g z / fluxKernel gamma z with hq
  -- q has zero derivative on (0, ∞)
  have hqderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt q 0 y := by
    intro y hy
    have hy0 : 0 < y := hy
    have hgd : HasDerivAt g (y * (1 - y) * p y) y := hp y hy0
    have hkd := hasDerivAt_fluxKernel hγ hy0
    have hk0 : fluxKernel gamma y ≠ 0 := (fluxKernel_pos hy0).ne'
    have hdiv := hgd.div hkd hk0
    have hgy : g y = gamma ^ 2 / 2 * y ^ 2 * p y := rfl
    have hnum : y * (1 - y) * p y * fluxKernel gamma y -
        g y * (2 * (1 - y) / (gamma ^ 2 * y) * fluxKernel gamma y) = 0 := by
      rw [hgy]; field_simp; ring
    rw [hnum, zero_div] at hdiv
    exact hdiv
  -- hence q is constant on the connected set (0, ∞)
  have hconv : Convex ℝ (Set.Ioi (0 : ℝ)) := convex_Ioi 0
  have hdiff : DifferentiableOn ℝ q (Set.Ioi (0 : ℝ)) := fun y hy =>
    ((hqderiv y hy).differentiableAt).differentiableWithinAt
  have hfzero : ∀ y ∈ Set.Ioi (0 : ℝ), fderivWithin ℝ q (Set.Ioi (0 : ℝ)) y = 0 := by
    intro y hy
    have huniq : UniqueDiffWithinAt ℝ (Set.Ioi (0 : ℝ)) y := isOpen_Ioi.uniqueDiffWithinAt hy
    have := (hqderiv y hy).hasFDerivAt.hasFDerivWithinAt (s := Set.Ioi (0 : ℝ))
    rw [this.fderivWithin huniq]
    ext
    simp
  have hconst : ∀ y ∈ Set.Ioi (0 : ℝ), q y = q 1 :=
    fun y hy => hconv.is_const_of_fderivWithin_eq_zero hdiff hfzero hy (by norm_num)
  refine ⟨2 * q 1 / gamma ^ 2, fun y hy => ?_⟩
  have hk0 : fluxKernel gamma y ≠ 0 := (fluxKernel_pos hy).ne'
  have hqy : g y / fluxKernel gamma y = q 1 := hconst y hy
  have hgy : gamma ^ 2 / 2 * y ^ 2 * p y = q 1 * fluxKernel gamma y := by
    rw [div_eq_iff hk0] at hqy; exact hqy
  have hyy : y ^ (2 / gamma ^ 2) = y ^ (2 / gamma ^ 2 - 2) * y ^ 2 := by
    rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy]; ring_nf
  rw [fluxKernel, hyy] at hgy
  have hy2 : (y : ℝ) ^ 2 ≠ 0 := by positivity
  rw [statDensity]
  have hgsq : gamma ^ 2 ≠ 0 := hsq.ne'
  field_simp at hgy ⊢
  linarith [hgy]


/-- **No stationary density when `γ² ≥ 2`.** Every zero-flux solution is
`M y^{2/γ² − 2} e^{−2y/γ²}`, whose exponent is at most `−1` when `γ² ≥ 2`, so a nonzero one
is not integrable near the origin and cannot be normalised.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.3, Theorem 1 (arXiv:2008.01692v1). -/
theorem not_integrableOn_statDensity_of_ge {gamma M : ℝ} (hγ0 : 0 < gamma) (hγ : 2 ≤ gamma ^ 2)
    (hM : M ≠ 0) :
    ¬ MeasureTheory.IntegrableOn (statDensity gamma M) (Set.Ioo (0 : ℝ) 1) := by
  intro hint
  have hsq : (0 : ℝ) < gamma ^ 2 := by positivity
  have hexp : 2 / gamma ^ 2 - 2 ≤ -1 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hsq]; linarith
  -- the exponential factor is bounded below on (0,1), so y^(2/γ²−2) would be integrable too
  have hbound : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      Real.exp (-2 / gamma ^ 2) ≤ Real.exp (-2 * y / gamma ^ 2) := by
    intro y hy
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff_of_pos_right hsq]
    nlinarith [hy.1, hy.2]
  have hrpow : MeasureTheory.IntegrableOn (fun y : ℝ => y ^ (2 / gamma ^ 2 - 2))
      (Set.Ioo (0 : ℝ) 1) := by
    have hdom : MeasureTheory.IntegrableOn
        (fun y : ℝ => |M|⁻¹ * Real.exp (2 / gamma ^ 2) * statDensity gamma M y)
        (Set.Ioo (0 : ℝ) 1) := hint.const_mul _
    have hmeas : MeasureTheory.AEStronglyMeasurable
        (fun y : ℝ => y ^ (2 / gamma ^ 2 - 2))
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      fun_prop
    refine MeasureTheory.Integrable.mono hdom hmeas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with y hy
    have hy0 : 0 < y := hy.1
    have hyp : 0 < y ^ (2 / gamma ^ 2 - 2) := Real.rpow_pos_of_pos hy0 _
    have hM0 : 0 < |M| := abs_pos.mpr hM
    have hEle : Real.exp (-2 / gamma ^ 2) ≤ Real.exp (-2 * y / gamma ^ 2) := hbound y hy
    have hEE : Real.exp (2 / gamma ^ 2) * Real.exp (-2 / gamma ^ 2) = 1 := by
      rw [← Real.exp_add, show 2 / gamma ^ 2 + -2 / gamma ^ 2 = 0 by ring, Real.exp_zero]
    have hEpos : (0:ℝ) < Real.exp (-2 * y / gamma ^ 2) := Real.exp_pos _
    have hE2pos : (0:ℝ) < Real.exp (2 / gamma ^ 2) := Real.exp_pos _
    have hrhs : ‖|M|⁻¹ * Real.exp (2 / gamma ^ 2) * statDensity gamma M y‖
        = y ^ (2 / gamma ^ 2 - 2) *
            (Real.exp (2 / gamma ^ 2) * Real.exp (-2 * y / gamma ^ 2)) := by
      rw [statDensity, Real.norm_eq_abs]
      rw [show |M|⁻¹ * Real.exp (2 / gamma ^ 2) *
            (M * y ^ (2 / gamma ^ 2 - 2) * Real.exp (-2 * y / gamma ^ 2))
          = (|M|⁻¹ * M) * (y ^ (2 / gamma ^ 2 - 2) *
            (Real.exp (2 / gamma ^ 2) * Real.exp (-2 * y / gamma ^ 2))) by ring,
        abs_mul, abs_of_pos (by positivity : (0:ℝ) < y ^ (2 / gamma ^ 2 - 2) *
          (Real.exp (2 / gamma ^ 2) * Real.exp (-2 * y / gamma ^ 2)))]
      have habs : |(|M|⁻¹ * M)| = 1 := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ |M|⁻¹),
          inv_mul_cancel₀ hM0.ne']
      rw [habs, one_mul]
    rw [Real.norm_eq_abs, abs_of_pos hyp, hrhs]
    have hge : (1:ℝ) ≤ Real.exp (2 / gamma ^ 2) * Real.exp (-2 * y / gamma ^ 2) := by
      calc (1:ℝ) = Real.exp (2 / gamma ^ 2) * Real.exp (-2 / gamma ^ 2) := hEE.symm
        _ ≤ Real.exp (2 / gamma ^ 2) * Real.exp (-2 * y / gamma ^ 2) :=
          mul_le_mul_of_nonneg_left hEle hE2pos.le
    nlinarith [hyp, hge]
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)] at hrpow
  linarith

/-! ### The noise-induced transition: the density near zero -/

/-- The exponential factor tends to `1` at the origin. -/
private theorem tendsto_expFactor {gamma : ℝ} :
    Filter.Tendsto (fun y : ℝ => Real.exp (-2 * y / gamma ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hcont : Filter.Tendsto (fun y : ℝ => Real.exp (-2 * y / gamma ^ 2)) (nhds 0)
      (nhds (Real.exp (-2 * 0 / gamma ^ 2))) :=
    (Real.continuous_exp.comp (by fun_prop)).tendsto 0
  have hval : Real.exp (-2 * (0 : ℝ) / gamma ^ 2) = 1 := by norm_num
  rw [hval] at hcont
  exact hcont.mono_left nhdsWithin_le_nhds

/-- **The density vanishes at the origin when `γ² < 1`.** The exponent `2/γ² − 2` is then
positive, so `p(y) → 0` as `y ↓ 0`.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.3, Theorem 1 (arXiv:2008.01692v1). -/
theorem tendsto_statDensity_zero_of_lt {gamma M : ℝ} (hγ0 : 0 < gamma) (hγ : gamma ^ 2 < 1) :
    Filter.Tendsto (statDensity gamma M) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hexp : 0 < 2 / gamma ^ 2 - 2 := statDensity_exponent_pos hγ0.ne' hγ
  have hrpow : Filter.Tendsto (fun y : ℝ => y ^ (2 / gamma ^ 2 - 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont := (Real.continuousAt_rpow_const 0 (2 / gamma ^ 2 - 2) (Or.inr hexp.le)).tendsto
    rw [Real.zero_rpow hexp.ne'] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have hmul := (hrpow.const_mul M).mul (tendsto_expFactor (gamma := gamma))
  rw [mul_zero, mul_one] at hmul
  exact hmul.congr fun y => by rw [statDensity]

/-- **The density stays bounded at the origin when `γ² = 1`**, tending to `M`: the exponent is
then `0`.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.3, Theorem 1 (arXiv:2008.01692v1). -/
theorem tendsto_statDensity_of_eq_one {gamma M : ℝ} (hγ : gamma ^ 2 = 1) :
    Filter.Tendsto (statDensity gamma M) (nhdsWithin 0 (Set.Ioi 0)) (nhds M) := by
  have hzero : (2 : ℝ) / gamma ^ 2 - 2 = 0 := by rw [hγ]; norm_num
  have hone : Filter.Tendsto (fun y : ℝ => M * y ^ (2 / gamma ^ 2 - 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds M) := by
    refine Filter.Tendsto.congr' ?_ (tendsto_const_nhds (x := M))
    filter_upwards [self_mem_nhdsWithin] with y _
    rw [hzero, Real.rpow_zero, mul_one]
  have hmul := hone.mul (tendsto_expFactor (gamma := gamma))
  rw [mul_one] at hmul
  exact hmul.congr fun y => by rw [statDensity]

/-- **The density blows up at the origin when `1 < γ² < 2`**, while the population still
persists: the exponent is then negative.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.3, Theorem 1 (arXiv:2008.01692v1). -/
theorem tendsto_statDensity_atTop_of_gt {gamma M : ℝ} (hM : 0 < M) (hγ : 1 < gamma ^ 2) :
    Filter.Tendsto (statDensity gamma M) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hexp : 2 / gamma ^ 2 - 2 < 0 := statDensity_exponent_neg hγ
  have hrpow : Filter.Tendsto (fun y : ℝ => y ^ (2 / gamma ^ 2 - 2))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_rpow_neg_nhdsGT_zero hexp
  have hmul : Filter.Tendsto (fun y : ℝ => M * y ^ (2 / gamma ^ 2 - 2))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hM hrpow
  have hfin := hmul.atTop_mul_pos one_pos (tendsto_expFactor (gamma := gamma))
  exact hfin.congr fun y => by rw [statDensity]

/-- **The mode is `1 − γ²` below `γ² = 1` and `0` above it**, reaching `0` at `γ² = 1`.

Above `γ² = 1` the value `0` is the location of the supremum rather than an attained maximum:
at `γ² = 1` the density increases to `M` as `y ↓ 0` (`tendsto_statDensity_of_eq_one`) and for
`1 < γ² < 2` it is unbounded there (`tendsto_statDensity_atTop_of_gt`), so the maximisation
statement `statDensity_le_statDensity_mode` is confined to `γ² < 1`. -/
theorem mode_eq {gamma : ℝ} :
    (gamma ^ 2 ≤ 1 → mode gamma = 1 - gamma ^ 2) ∧
      (1 ≤ gamma ^ 2 → mode gamma = 0) := by
  constructor
  · intro h; rw [mode, max_eq_left (by linarith)]
  · intro h; rw [mode, max_eq_right (by linarith)]

end Domains.Biology.PopulationDynamics.HarvestedLogisticGamma
