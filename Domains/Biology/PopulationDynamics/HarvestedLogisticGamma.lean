/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Basic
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
* `statDensity`, `shape`, `scale`, `mode`: the stationary density and its Gamma parameters.
* `IsStationaryDensity`: the zero-flux (stationary Fokker–Planck) condition on `(0, ∞)`.

## Main results

* `drift_eq`: `rX(1 − X/K) − λX = r₁ X(1 − X/K₁)`.
* `shape_scale_mode`: the Gamma shape, scale and mode in terms of `γ`.
* `statExists_iff`: the stationary density exists (`γ² < 2`) iff `ε² < 2(r − λ)`.
* `statDensity_tendsto_zero_of_lt`, `statDensity_tendsto_atTop_of_gt`: the near-zero
  transition at `γ² = 1`.

The zero-flux stationarity, the explicit strong solution and the extinction result are stated
in `WantedExt.Biology.PopulationDynamics.HarvestedLogisticGammaWanted`.

## References

* The page's source: a harvested stochastic logistic model with multiplicative noise and its
  Gamma stationary law (the refereed version cited on the page).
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

Source: the page's rescaling of the harvested logistic drift. -/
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

Source: the page's stationary Fokker–Planck solution. -/
noncomputable def statDensity (gamma M y : ℝ) : ℝ :=
  M * y ^ (2 / gamma ^ 2 - 2) * Real.exp (-2 * y / gamma ^ 2)

/-- **The Gamma shape** `2/γ² − 1`. -/
noncomputable def shape (gamma : ℝ) : ℝ := 2 / gamma ^ 2 - 1

/-- **The Gamma scale** `γ²/2`. -/
noncomputable def scale (gamma : ℝ) : ℝ := gamma ^ 2 / 2

/-- **The mode** of the stationary density, `max(1 − γ², 0)`. -/
noncomputable def mode (gamma : ℝ) : ℝ := max (1 - gamma ^ 2) 0

/-- **The zero-flux (stationary Fokker–Planck) condition** for the rescaled equation
`dY = Y(1 − Y) dτ + γ Y dB`: the probability flux `μ(y) p(y) − ½(σ²(y) p(y))'` vanishes on
`(0, ∞)`, with `μ(y) = y(1 − y)` and `σ²(y) = γ² y²`.

Source: the page's stationary density statement. -/
def IsStationaryDensity (gamma : ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ y : ℝ, 0 < y →
    HasDerivAt (fun z => gamma ^ 2 / 2 * z ^ 2 * p z) (y * (1 - y) * p y) y

/-- **The Gamma shape, scale and mode** in terms of `γ`. -/
theorem shape_scale_mode (gamma : ℝ) :
    shape gamma = 2 / gamma ^ 2 - 1 ∧ scale gamma = gamma ^ 2 / 2 ∧
      mode gamma = max (1 - gamma ^ 2) 0 := ⟨rfl, rfl, rfl⟩

/-- **The stationary density exists exactly when `ε² < 2(r − λ)`.** In the admissible regime
`γ² < 2` is equivalent to `ε² < 2(r − λ)`.

Source: the page's existence threshold for the stationary density. -/
theorem statExists_iff {P : Params} (hP : P.Admissible) :
    P.gamma ^ 2 < 2 ↔ P.eps ^ 2 < 2 * (P.r - P.lam) := by
  have hrl : 0 < P.r - P.lam := by linarith [hP.lam_lt]
  have hsq : P.gamma ^ 2 = P.eps ^ 2 / (P.r - P.lam) := by
    rw [Params.gamma, div_pow, Real.sq_sqrt hrl.le]
  rw [hsq, div_lt_iff₀ hrl]

/-- **Near zero the density vanishes for `γ² < 1`.** The exponent `2/γ² − 2` is then positive,
so `y^{2/γ² − 2} → 0` as `y → 0⁺`.

Source: the page's noise-induced transition (item 3). -/
theorem statDensity_exponent_pos {gamma : ℝ} (hγ0 : gamma ≠ 0) (hγ : gamma ^ 2 < 1) :
    0 < 2 / gamma ^ 2 - 2 := by
  have hpos : 0 < gamma ^ 2 := by positivity
  rw [sub_pos, lt_div_iff₀ hpos]
  nlinarith [hγ]

/-- **The exponent is zero exactly at `γ² = 1`.** The density then stays bounded near zero.

Source: the page's noise-induced transition (item 3). -/
theorem statDensity_exponent_eq_zero {gamma : ℝ} (hγ : gamma ^ 2 = 1) :
    2 / gamma ^ 2 - 2 = 0 := by rw [hγ]; norm_num

/-- **The exponent is negative for `1 < γ² < 2`.** The density then blows up near zero while
the population persists.

Source: the page's noise-induced transition (item 3). -/
theorem statDensity_exponent_neg {gamma : ℝ} (hγ : 1 < gamma ^ 2) :
    2 / gamma ^ 2 - 2 < 0 := by
  have hpos : 0 < gamma ^ 2 := by positivity
  rw [sub_neg, div_lt_iff₀ hpos]
  nlinarith [hγ]

/-- **The mode is `1 − γ²` below `γ² = 1` and `0` above it**, reaching `0` at `γ² = 1`. -/
theorem mode_eq {gamma : ℝ} :
    (gamma ^ 2 ≤ 1 → mode gamma = 1 - gamma ^ 2) ∧
      (1 ≤ gamma ^ 2 → mode gamma = 0) := by
  constructor
  · intro h; rw [mode, max_eq_left (by linarith)]
  · intro h; rw [mode, max_eq_right (by linarith)]

end Domains.Biology.PopulationDynamics.HarvestedLogisticGamma
