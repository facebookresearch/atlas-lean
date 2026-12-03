/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Probability.Distributions.LogNormal
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fokker–Planck equilibria of kinetic tumour growth models with clinical uncertainty

Medaglia et al. describe a tumour by its volume `x > 0` and collect the uncertain clinical
parameters in a random vector `z`. In one transition of size `ε` the volume changes as
`x' = x + Φ^ε_δ(x / x_L) x + x η_ε`, where `x_L > 0` is a carrying volume, `η_ε` is centred
noise with variance `ε σ²`, and `Φ^ε_δ / ε → Φ_δ` as `ε → 0⁺`, with
`Φ_δ(y) = (μ / (2 δ)) (1 - y ^ δ)` (von Bertalanffy growth for `-1 ≤ δ < 0`) and its limit
`Φ_0(y) = -(μ / 2) log y` as `δ → 0` (Gompertz growth). In the time scale `τ = ε t` the weak
form of the kinetic equation converges to that of the Fokker–Planck equation
`∂_τ f = ∂_x [-Φ_δ(x / x_L) x f + (σ² / 2) ∂_x (x² f)]` with no flux at `x = 0`. Its unique
equilibrium is lognormal for Gompertz growth and an Amoroso (generalized inverse gamma) law for
von Bertalanffy growth, and the Amoroso equilibria tend to the lognormal one as `δ → 0⁻`. The
stochastic Galerkin system obtained by expanding `f` in orthonormal polynomials of `z` is
stable in `L²`.

## Conventions

* The parameters are a growth rate `μ > 0` (the source takes `μ ∈ (0, 1)`), a noise level
  `σ ≠ 0`, a carrying volume `x_L > 0` and a growth exponent `δ`; `γ = σ² / μ`. The clinical
  parameters `z` enter only through `μ`, `σ`, `x_L` (and `δ`), so every statement about the
  Fokker–Planck equation holds for each fixed value of `z`.
* Densities are functions `ℝ → ℝ`; the closed-form equilibria vanish for `x ≤ 0`, and
  normalization and moments are integrals over `(0, ∞)`. Derivatives are Lean's `deriv`, which
  is `0` at a point of non-differentiability.
* The von Bertalanffy results are stated for every `δ < 0`, which contains the source's range
  `-1 ≤ δ < 0`.
* The lognormal exponent is `-(log x - k)² / (2 γ)`, the law of `exp Y` with `Y` normal of mean
  `k` and variance `γ`. The quasi-invariant limit assumes `⟨|η_ε|³⟩ / ε → 0`. The Galerkin bound
  is `e^{(M + 1) C_A τ}`, the factor `M + 1` coming from the Cauchy–Schwarz inequality.

## Main definitions

* `transition`, `microTransition`: the transition functions `Φ_δ` and `Φ^ε_δ`.
* `flux`, `fokkerPlanck`: the probability flux and the Fokker–Planck operator.
* `IsNoFluxEquilibrium`: stationary probability densities with no flux at `0`.
* `lognormalEquilibrium`, `amorosoEquilibrium` (with `amorosoShape` and `amorosoScale`): the
  closed-form equilibria.
* `collisionIncrement`, `fokkerPlanckGenerator`: the two sides of the weak forms.
* `galerkinEnergy`: the `L²` energy of the stochastic Galerkin coefficients.

## Main results

* `eqOn_lognormalEquilibrium`, `eqOn_amorosoEquilibrium` with
  `isNoFluxEquilibrium_lognormalEquilibrium`, `isNoFluxEquilibrium_amorosoEquilibrium`: the
  equilibria exist and are unique.
* `stationary_lognormalEquilibrium`, `stationary_amorosoEquilibrium`: the stationary
  Fokker–Planck equation in second-order form.
* `integral_rpow_mul_lognormalEquilibrium`, `integral_rpow_mul_amorosoEquilibrium` and the
  `integrableOn_*`, `variance_*` and `tendsto_rpow_mul_amorosoEquilibrium_atTop` lemmas:
  normalization, moments and tails.
* `transition_mul_eq`, `tendsto_transition_zero`: the von Bertalanffy form of the growth law and
  its Gompertz limit.
* `tendsto_amorosoEquilibrium_lognormalEquilibrium`: the Gompertz limit of the equilibria.
* `integral_integral_lognormalEquilibrium`, `integral_integral_amorosoEquilibrium`: averaging
  the equilibria over the law of the clinical parameters gives a probability density.
* `tendsto_integral_collisionIncrement_div`: the quasi-invariant (Fokker–Planck) limit.
* `galerkinEnergy_le`: `L²` stability of the stochastic Galerkin system.

## References

* A. Medaglia, G. Colelli, L. Farina, A. Bacila, P. Bini, E. Marchioni, S. Figini,
  A. Pichiecchio, M. Zanella, "Uncertainty quantification and control of kinetic models of
  tumour growth under clinical uncertainties", International Journal of Non-Linear Mechanics
  141 (2022), 103933, <https://doi.org/10.1016/j.ijnonlinmec.2022.103933>; preprint
  arXiv:2110.05814, Sections 2.1 and 2.2 (transition functions, Fokker–Planck limit and
  equilibria) and Section 5.1 (Theorem 5.1).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.KineticTumourGrowth

open Real MeasureTheory Filter Topology Set ProbabilityTheory

noncomputable section

/-- **Transition function of the kinetic tumour growth model.** For a relative tumour volume
`y = x / x_L`, a growth rate `μ` and a growth exponent `δ`, `Φ_δ(y) = (μ / (2 δ)) (1 - y ^ δ)`
for `δ ≠ 0` (with `Real.rpow`) and `Φ_0(y) = -(μ / 2) log y` for `δ = 0`. For `δ ≠ 0`,
`x > 0` and `x_L > 0` the growth rate `Φ_δ(x / x_L) x` of the deterministic law
`dx/dt = Φ_δ(x / x_L) x` is `p x ^ (δ + 1) - q x` with `q = -μ / (2 δ)` and
`p = -μ / (2 δ x_L ^ δ)` (`transition_mul_eq`), the von Bertalanffy form for `-1 ≤ δ < 0`, and
the Gompertz branch is the limit of the other one as `δ → 0` (`tendsto_transition_zero`). The
function is meant for `y > 0`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.1, equations (3), (4) and (5), and
Section 2.2, equation (10). -/
def transition (μ δ y : ℝ) : ℝ :=
  if δ = 0 then -(μ / 2) * log y else μ / (2 * δ) * (1 - y ^ δ)

/-- **Probability flux of the Fokker–Planck equation with uncertainty.** For a density `f`, the
flux at `x` is `J[f](x) = -Φ_δ(x / x_L) x f(x) + (σ² / 2) d/dx (x² f(x))`, with
`Φ_δ = transition μ δ` and the derivative taken by `deriv`. The Fokker–Planck equation is
`∂_τ f = ∂_x J[f]`, and the no-flux boundary condition asks `J[f] = 0` at `x = 0`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, equations (11) and (12). -/
def flux (μ σ xL δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(transition μ δ (x / xL) * x * f x) + σ ^ 2 / 2 * deriv (fun y => y ^ 2 * f y) x

/-- **Fokker–Planck operator.** `∂_x J[f](x)` for the flux `J[f]` of `flux`, that is
`∂_x [-Φ_δ(x / x_L) x f + (σ² / 2) ∂_x (x² f)]` at `x`: the right-hand side of the
Fokker–Planck equation `∂_τ f = ∂_x J[f]`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, equation (11). -/
def fokkerPlanck (μ σ xL δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (flux μ σ xL δ f) x

/-- **No-flux equilibrium distribution of the Fokker–Planck equation.** A function `f` is a
stationary probability density of `∂_τ f = ∂_x J[f]` on `(0, ∞)` with no flux at `0` (`flux`,
`fokkerPlanck`) when `f` and `J[f]` are differentiable on `(0, ∞)`, `∂_x J[f](x) = 0` for every
`x > 0`, `J[f](x) → 0` as `x → 0⁺`, `f(x) ≥ 0` for `x > 0`, and `∫_{(0, ∞)} f(x) dx = 1`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, equations (11) and (12) and the
equilibrium equation that follows them. -/
structure IsNoFluxEquilibrium (μ σ xL δ : ℝ) (f : ℝ → ℝ) : Prop where
  differentiableOn : DifferentiableOn ℝ f (Ioi 0)
  differentiableOn_flux : DifferentiableOn ℝ (flux μ σ xL δ f) (Ioi 0)
  stationary : ∀ x, 0 < x → fokkerPlanck μ σ xL δ f x = 0
  tendsto_flux : Tendsto (flux μ σ xL δ f) (𝓝[>] 0) (𝓝 0)
  nonneg : ∀ x, 0 < x → 0 ≤ f x
  integral_eq_one : ∫ x in Ioi 0, f x = 1

/-- **Lognormal equilibrium of Gompertz growth.** With `γ = σ² / μ` and `k = log x_L - γ`,
`f^∞(x) = exp(-(log x - k)² / (2 γ)) / (√(2 π γ) x)` for `x > 0`, and `0` for `x ≤ 0`. For
`μ > 0` and `σ ≠ 0` it is the density of `exp Y` with `Y` normal of mean `k` and variance `γ`
(`integral_mul_lognormalEquilibrium`), and if also `x_L > 0` it is the unique no-flux
equilibrium of Gompertz growth (`eqOn_lognormalEquilibrium`).

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the lognormal density after equation
(13). -/
def lognormalEquilibrium (μ σ xL x : ℝ) : ℝ :=
  if 0 < x then
    1 / (√(2 * π * (σ ^ 2 / μ)) * x) *
      exp (-(log x - (log xL - σ ^ 2 / μ)) ^ 2 / (2 * (σ ^ 2 / μ)))
  else 0

/-- **Shape parameter of the Amoroso equilibrium.** `k = 1 / (γ |δ|) + 1`, with `γ = σ² / μ`;
`k > 1` when `μ > 0`, `σ ≠ 0` and `δ ≠ 0` (`one_lt_amorosoShape`). The formula is meant for
`δ ≠ 0`: at `δ = 0` Lean's convention `1 / 0 = 0` gives `k = 1`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, after equation (13). -/
def amorosoShape (μ σ δ : ℝ) : ℝ := 1 / (σ ^ 2 / μ * |δ|) + 1

/-- **Scale parameter of the Amoroso equilibrium.** `θ = x_L (1 / (γ δ²)) ^ (1 / |δ|)`, with
`γ = σ² / μ`. The formula is meant for `δ ≠ 0`: at `δ = 0` Lean's conventions `1 / 0 = 0` and
`0 ^ 0 = 1` give `θ = x_L`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, after equation (13). -/
def amorosoScale (μ σ xL δ : ℝ) : ℝ := xL * (1 / (σ ^ 2 / μ * δ ^ 2)) ^ (1 / |δ|)

/-- **Amoroso equilibrium of von Bertalanffy growth.** With the shape `k` (`amorosoShape`) and
the scale `θ` (`amorosoScale`),
`f^∞(x) = (|δ| / Γ(k / |δ|)) θ ^ k / x ^ (k + 1) exp(-(θ / x) ^ |δ|)` for `x > 0`, and `0` for
`x ≤ 0`. For `μ > 0`, `σ ≠ 0`, `x_L > 0` and `δ < 0` it is a probability density on `(0, ∞)`,
a generalized inverse gamma (Amoroso) law (`integral_amorosoEquilibrium`), and the unique
no-flux equilibrium (`eqOn_amorosoEquilibrium`).

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the Amoroso density after equation (13).
-/
def amorosoEquilibrium (μ σ xL δ x : ℝ) : ℝ :=
  if 0 < x then
    |δ| / Gamma (amorosoShape μ σ δ / |δ|) * amorosoScale μ σ xL δ ^ amorosoShape μ σ δ /
      x ^ (amorosoShape μ σ δ + 1) * exp (-(amorosoScale μ σ xL δ / x) ^ |δ|)
  else 0

/-! ### The growth potential -/

-- The growth potential `E_δ(y) = (e^(δ y) - 1 - δ y) / δ²` (`y² / 2` at `δ = 0`), in the
-- variable `y = log (x / x_L)`; the equilibria are proportional to `exp(-E_δ(y) / γ) / x²`.
private def gpot (δ y : ℝ) : ℝ :=
  if δ = 0 then y ^ 2 / 2 else (exp (δ * y) - 1 - δ * y) / δ ^ 2

-- The derivative `∂_y E_δ(y)`, with `Φ_δ(e^y) = -(μ / 2) ∂_y E_δ(y)`.
private def gpot' (δ y : ℝ) : ℝ :=
  if δ = 0 then y else (exp (δ * y) - 1) / δ

private lemma hasDerivAt_gpot (δ y : ℝ) : HasDerivAt (gpot δ) (gpot' δ y) y := by
  by_cases hδ : δ = 0
  · have hg : gpot δ = fun y => y ^ 2 / 2 := funext fun y => by simp [gpot, hδ]
    rw [hg]
    simp only [gpot', hδ, ite_true]
    exact ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by push_cast; ring)
  · have hg : gpot δ = fun y => (exp (δ * y) - 1 - δ * y) / δ ^ 2 :=
      funext fun y => by simp [gpot, hδ]
    rw [hg]
    simp only [gpot', hδ, ite_false]
    have h1 : HasDerivAt (fun y => exp (δ * y)) (exp (δ * y) * δ) y :=
      ((hasDerivAt_id' y).const_mul δ).exp.congr_deriv (by ring)
    exact (((h1.sub_const 1).sub ((hasDerivAt_id' y).const_mul δ)).div_const (δ ^ 2)).congr_deriv
      (by field_simp)

private lemma transition_eq_gpot' (μ δ : ℝ) {y : ℝ} (hy : 0 < y) :
    transition μ δ y = -(μ / 2) * gpot' δ (log y) := by
  by_cases hδ : δ = 0
  · simp [transition, gpot', hδ]
  · simp only [transition, gpot', hδ, ite_false]
    rw [rpow_def_of_pos hy, mul_comm (log y) δ]
    field_simp
    ring

-- The unnormalized equilibrium `exp(-(μ / σ²) E_δ(log (x / x_L))) / x²`, of zero flux.
private def prof (μ σ xL δ x : ℝ) : ℝ :=
  exp (-(μ / σ ^ 2) * gpot δ (log (x / xL))) / x ^ 2

private lemma hasDerivAt_sq_mul_prof (μ σ δ : ℝ) {xL x : ℝ} (hxL : 0 < xL) (hx : 0 < x) :
    HasDerivAt (fun y => y ^ 2 * prof μ σ xL δ y)
      (exp (-(μ / σ ^ 2) * gpot δ (log (x / xL))) * (-(μ / σ ^ 2) * gpot' δ (log (x / xL)) * x⁻¹))
      x := by
  have hlog : HasDerivAt (fun y => log (y / xL)) x⁻¹ x :=
    (((hasDerivAt_id' x).div_const xL).log (div_pos hx hxL).ne').congr_deriv (by field_simp)
  have hg := ((hasDerivAt_gpot δ (log (x / xL))).comp x hlog).const_mul (-(μ / σ ^ 2))
  have he := (hasDerivAt_exp _).comp x hg
  refine (he.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hx] with y hy
    simp only [prof, Function.comp]
    field_simp [(ne_of_gt (show (0:ℝ) < y from hy))]
  · simp only [Function.comp]
    ring

private lemma flux_prof (μ δ : ℝ) {σ xL x : ℝ} (hσ : σ ≠ 0) (hxL : 0 < xL) (hx : 0 < x) :
    flux μ σ xL δ (prof μ σ xL δ) x = 0 := by
  rw [flux, (hasDerivAt_sq_mul_prof μ σ δ hxL hx).deriv, transition_eq_gpot' μ δ (div_pos hx hxL),
    prof]
  field_simp
  ring

private lemma lognormal_eq_mul_prof {μ σ xL x : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) (hxL : 0 < xL)
    (hx : 0 < x) :
    lognormalEquilibrium μ σ xL x =
      xL * exp (-(σ ^ 2 / μ) / 2) / √(2 * π * (σ ^ 2 / μ)) * prof μ σ xL 0 x := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  have key : exp (-(log x - (log xL - σ ^ 2 / μ)) ^ 2 / (2 * (σ ^ 2 / μ))) =
      exp (-(μ / σ ^ 2) * ((log x - log xL) ^ 2 / 2)) * exp (-(σ ^ 2 / μ) / 2) * (xL / x) := by
    rw [show xL / x = exp (-(log x - log xL)) by
      rw [exp_neg, exp_sub, exp_log hx, exp_log hxL]; field_simp]
    rw [← exp_add, ← exp_add]
    congr 1
    field_simp
    ring
  simp only [lognormalEquilibrium, prof, gpot, hx, ↓reduceIte, log_div hx.ne' hxL.ne']
  rw [key]
  field_simp

private lemma amoroso_eq_mul_prof {μ σ xL δ x : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) (hxL : 0 < xL)
    (hδ : δ < 0) (hx : 0 < x) :
    amorosoEquilibrium μ σ xL δ x =
      |δ| / Gamma (amorosoShape μ σ δ / |δ|) * amorosoScale μ σ xL δ ^ amorosoShape μ σ δ *
        exp (log xL / (σ ^ 2 / μ * δ) - 1 / (σ ^ 2 / μ * δ ^ 2)) * prof μ σ xL δ x := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hγ : 0 < σ ^ 2 / μ := div_pos hσ2 hμ
  have habs : |δ| = -δ := abs_of_neg hδ
  have ha : 0 < -δ := neg_pos.mpr hδ
  have hδ2 : 0 < δ ^ 2 := by nlinarith
  have hb : 0 < 1 / (σ ^ 2 / μ * δ ^ 2) := by positivity
  have hθ : amorosoScale μ σ xL δ / x =
      xL / x * (1 / (σ ^ 2 / μ * δ ^ 2)) ^ (1 / -δ) := by
    rw [amorosoScale, habs]; ring
  have hpow : (amorosoScale μ σ xL δ / x) ^ |δ| =
      exp (δ * log (x / xL)) * (1 / (σ ^ 2 / μ * δ ^ 2)) := by
    rw [hθ, habs, mul_rpow (div_pos hxL hx).le (rpow_nonneg hb.le _), ← rpow_mul hb.le,
      one_div_mul_cancel ha.ne', rpow_one, rpow_def_of_pos (div_pos hxL hx), log_div hxL.ne' hx.ne',
      log_div hx.ne' hxL.ne']
    congr 2
    ring
  have hxk : x ^ (amorosoShape μ σ δ + 1) = exp (log x * (amorosoShape μ σ δ + 1)) :=
    rpow_def_of_pos hx _
  have hx2 : x ^ 2 = exp (log x * 2) := by
    rw [← rpow_def_of_pos hx]; norm_cast
  simp only [amorosoEquilibrium, prof, gpot, hx, hδ.ne, ↓reduceIte]
  rw [hpow, hxk, hx2, amorosoShape, habs]
  rw [div_eq_mul_inv, div_eq_mul_inv _ (exp (log x * 2)), ← exp_neg, ← exp_neg, mul_assoc,
    mul_assoc,
    mul_assoc, mul_assoc, ← exp_add, ← exp_add, ← exp_add]
  congr 3
  have hδ0 : δ ≠ 0 := hδ.ne
  rw [log_div hx.ne' hxL.ne']
  field_simp
  ring

private lemma flux_congr (μ σ xL δ : ℝ) {f g : ℝ → ℝ} {c x : ℝ}
    (h : f =ᶠ[𝓝 x] fun y => c * g y) :
    flux μ σ xL δ f x = c * flux μ σ xL δ g x := by
  have h1 : f x = c * g x := h.eq_of_nhds
  have h2 : deriv (fun y => y ^ 2 * f y) x = c * deriv (fun y => y ^ 2 * g y) x := by
    have h3 : (fun y => y ^ 2 * f y) =ᶠ[𝓝 x] fun y => c * (y ^ 2 * g y) :=
      h.mono fun y hy => by simp only [hy]; ring
    rw [h3.deriv_eq, deriv_const_mul_field']
  simp only [flux, h1, h2]
  ring

/-! ### Normalization and moments -/

private lemma integral_rpow_neg_mul_exp_neg_div_rpow {a θ s : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (hs : 0 < s) :
    ∫ x in Ioi 0, x ^ (-(s + 1)) * exp (-(θ / x) ^ a) = θ ^ (-s) * (1 / a) * Gamma (s / a) := by
  have h1 := integral_comp_rpow_Ioi (fun y : ℝ => y ^ (s - 1) * exp (-(θ ^ a) * y ^ a))
    (p := -1) (by norm_num)
  have h2 := integral_rpow_mul_exp_neg_mul_rpow (p := a) (q := s - 1) (b := θ ^ a) ha
    (by linarith) (rpow_pos_of_pos hθ a)
  rw [h2] at h1
  rw [← setIntegral_congr_fun measurableSet_Ioi (f := fun x : ℝ =>
    (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • ((x ^ (-1 : ℝ)) ^ (s - 1) *
      exp (-(θ ^ a) * (x ^ (-1 : ℝ)) ^ a))), h1]
  · rw [← rpow_mul hθ.le, show s - 1 + 1 = s by ring, show a * (-s / a) = -s by field_simp]
  · intro x hx
    have hx : 0 < x := hx
    simp only [smul_eq_mul, abs_neg, abs_one, one_mul]
    rw [← rpow_mul hx.le, ← rpow_mul hx.le, ← mul_assoc, ← rpow_add hx]
    congr 1
    · congr 1
      ring
    · rw [div_rpow hθ.le hx.le, show (-1 : ℝ) * a = -a by ring, rpow_neg hx.le]
      rw [neg_mul, div_eq_mul_inv]

private lemma amorosoScale_pos {μ σ xL δ : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) (hxL : 0 < xL)
    (hδ : δ ≠ 0) : 0 < amorosoScale μ σ xL δ := by
  have hb : 0 < 1 / (σ ^ 2 / μ * δ ^ 2) := by positivity
  exact mul_pos hxL (rpow_pos_of_pos hb _)

/-- **The Amoroso shape exceeds one.** For `μ > 0`, `σ ≠ 0` and `δ ≠ 0`,
`k = 1 / (γ |δ|) + 1 > 1`, with `γ = σ² / μ`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, after equation (13). -/
theorem one_lt_amorosoShape {μ σ δ : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) (hδ : δ ≠ 0) :
    1 < amorosoShape μ σ δ := by
  have : 0 < 1 / (σ ^ 2 / μ * |δ|) := by
    have := abs_pos.mpr hδ
    positivity
  rw [amorosoShape]
  linarith

/-- **Power moments of the Amoroso equilibrium.** For `μ > 0`, `σ ≠ 0`, `x_L > 0`, `δ < 0` and a
real `n < k`, the Amoroso equilibrium `f^∞` with shape `k` and scale `θ` has
`∫_{(0, ∞)} x ^ n f^∞(x) dx = θ ^ n Γ((k - n) / |δ|) / Γ(k / |δ|)`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the Amoroso density after equation (13).
-/
theorem integral_rpow_mul_amorosoEquilibrium {μ σ xL δ n : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0)
    (hxL : 0 < xL) (hδ : δ < 0) (hn : n < amorosoShape μ σ δ) :
    ∫ x in Ioi 0, x ^ n * amorosoEquilibrium μ σ xL δ x =
      amorosoScale μ σ xL δ ^ n * Gamma ((amorosoShape μ σ δ - n) / |δ|) /
        Gamma (amorosoShape μ σ δ / |δ|) := by
  set k := amorosoShape μ σ δ with hk
  set θ := amorosoScale μ σ xL δ with hθdef
  have hθ : 0 < θ := amorosoScale_pos hμ hσ hxL hδ.ne
  have ha : 0 < |δ| := abs_pos.mpr hδ.ne
  have hk0 : 0 < k := lt_trans one_pos (one_lt_amorosoShape hμ hσ hδ.ne)
  have hG : 0 < Gamma (k / |δ|) := Gamma_pos_of_pos (div_pos hk0 ha)
  have hcongr : ∀ x ∈ Ioi (0 : ℝ), x ^ n * amorosoEquilibrium μ σ xL δ x =
      |δ| / Gamma (k / |δ|) * θ ^ k * (x ^ (-((k - n) + 1)) * exp (-(θ / x) ^ |δ|)) := by
    intro x hx
    have hx : 0 < x := hx
    simp only [amorosoEquilibrium, hx, ↓reduceIte, ← hk, ← hθdef]
    rw [show -((k - n) + 1) = n - (k + 1) by ring, rpow_sub hx]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_rpow_neg_mul_exp_neg_div_rpow ha hθ (sub_pos.mpr hn)]
  have hθk : θ ^ k * θ ^ (-(k - n)) = θ ^ n := by
    rw [← rpow_add hθ]
    congr 1
    ring
  field_simp
  rw [← hθk]

/-- **Normalization of the Amoroso equilibrium.** For `μ > 0`, `σ ≠ 0`, `x_L > 0` and `δ < 0`,
`∫_{(0, ∞)} f^∞(x) dx = 1` for the Amoroso equilibrium `f^∞`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the Amoroso density after equation (13).
-/
theorem integral_amorosoEquilibrium {μ σ xL δ : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) (hxL : 0 < xL)
    (hδ : δ < 0) : ∫ x in Ioi 0, amorosoEquilibrium μ σ xL δ x = 1 := by
  have hk0 : 0 < amorosoShape μ σ δ := lt_trans one_pos (one_lt_amorosoShape hμ hσ hδ.ne)
  have h := integral_rpow_mul_amorosoEquilibrium (n := 0) hμ hσ hxL hδ hk0
  have hG : 0 < Gamma (amorosoShape μ σ δ / |δ|) :=
    Gamma_pos_of_pos (div_pos hk0 (abs_pos.mpr hδ.ne))
  simp only [rpow_zero, one_mul, sub_zero] at h
  rw [h, div_self hG.ne']

/-- **The Amoroso equilibrium is nonnegative.** For `μ > 0`, `σ ≠ 0`, `x_L > 0` and `δ < 0`,
`f^∞(x) ≥ 0` for every real `x`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the Amoroso density after equation (13).
-/
theorem amorosoEquilibrium_nonneg {μ σ xL δ : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) (hxL : 0 < xL)
    (hδ : δ < 0) (x : ℝ) : 0 ≤ amorosoEquilibrium μ σ xL δ x := by
  have hk0 : 0 < amorosoShape μ σ δ := lt_trans one_pos (one_lt_amorosoShape hμ hσ hδ.ne)
  have hG : 0 < Gamma (amorosoShape μ σ δ / |δ|) :=
    Gamma_pos_of_pos (div_pos hk0 (abs_pos.mpr hδ.ne))
  have hθ := amorosoScale_pos hμ hσ hxL hδ.ne
  unfold amorosoEquilibrium
  split_ifs with hx
  · have := abs_nonneg δ
    positivity
  · exact le_rfl

private lemma amoroso_gamma_shift {μ σ δ : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) (hδ : δ ≠ 0) :
    (amorosoShape μ σ δ - 1) / |δ| = μ / (σ ^ 2 * δ ^ 2) := by
  have ha : 0 < |δ| := abs_pos.mpr hδ
  rw [amorosoShape, add_sub_cancel_right, ← sq_abs δ]
  field_simp

/-- **Mean of the Amoroso equilibrium.** For `μ > 0`, `σ ≠ 0`, `x_L > 0` and `δ < 0`, the mean
tumour volume at equilibrium is
`∫_{(0, ∞)} x f^∞(x) dx = θ Γ(μ / (σ² δ²)) / Γ(k / |δ|)`, where `k` and `θ` are the shape and
scale and `μ / (σ² δ²) = (k - 1) / |δ|`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the Amoroso density after equation (13).
-/
theorem integral_mul_amorosoEquilibrium_eq_mean {μ σ xL δ : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0)
    (hxL : 0 < xL) (hδ : δ < 0) :
    ∫ x in Ioi 0, x * amorosoEquilibrium μ σ xL δ x =
      amorosoScale μ σ xL δ * Gamma (μ / (σ ^ 2 * δ ^ 2)) /
        Gamma (amorosoShape μ σ δ / |δ|) := by
  have h := integral_rpow_mul_amorosoEquilibrium (n := 1) hμ hσ hxL hδ
    (one_lt_amorosoShape hμ hσ hδ.ne)
  simp only [rpow_one] at h
  rw [h, amoroso_gamma_shift hμ hσ hδ.ne]

private lemma integrableOn_rpow_mul_amoroso_of_lt {μ σ xL δ n : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0)
    (hxL : 0 < xL) (hδ : δ < 0) (hn : n < amorosoShape μ σ δ) :
    IntegrableOn (fun x => x ^ n * amorosoEquilibrium μ σ xL δ x) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_rpow_mul_amorosoEquilibrium hμ hσ hxL hδ hn]
  have ha : 0 < |δ| := abs_pos.mpr hδ.ne
  have hk0 : 0 < amorosoShape μ σ δ := lt_trans one_pos (one_lt_amorosoShape hμ hσ hδ.ne)
  have := amorosoScale_pos hμ hσ hxL hδ.ne
  have := Gamma_pos_of_pos (div_pos (sub_pos.mpr hn) ha)
  have := Gamma_pos_of_pos (div_pos hk0 ha)
  positivity

/-- **Fat tails of the Amoroso equilibrium.** For `μ > 0`, `σ ≠ 0`, `x_L > 0` and `δ < 0`, and a
real `n`, the moment function `x ↦ x ^ n f^∞(x)` is integrable on `(0, ∞)` exactly when
`n < k`, the shape of the equilibrium: the moments of order `k` and higher are infinite.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the remark on fat tails after equation
(13). -/
theorem integrableOn_rpow_mul_amorosoEquilibrium_iff {μ σ xL δ : ℝ} (n : ℝ) (hμ : 0 < μ)
    (hσ : σ ≠ 0) (hxL : 0 < xL) (hδ : δ < 0) :
    IntegrableOn (fun x => x ^ n * amorosoEquilibrium μ σ xL δ x) (Ioi 0) ↔
      n < amorosoShape μ σ δ := by
  refine ⟨fun h => ?_, integrableOn_rpow_mul_amoroso_of_lt hμ hσ hxL hδ⟩
  by_contra hn
  rw [not_lt] at hn
  set k := amorosoShape μ σ δ with hk
  set θ := amorosoScale μ σ xL δ with hθdef
  have hθ : 0 < θ := amorosoScale_pos hμ hσ hxL hδ.ne
  have ha : 0 < |δ| := abs_pos.mpr hδ.ne
  have hk0 : 0 < k := lt_trans one_pos (one_lt_amorosoShape hμ hσ hδ.ne)
  have hG : 0 < Gamma (k / |δ|) := Gamma_pos_of_pos (div_pos hk0 ha)
  set C := |δ| / Gamma (k / |δ|) * θ ^ k * exp (-1) with hC
  have hCpos : 0 < C := by have := rpow_pos_of_pos hθ k; positivity
  have hint : IntegrableOn (fun x : ℝ => x ^ (n - k - 1)) (Ioi θ) := by
    refine Integrable.mono' ((h.mono_set (Ioi_subset_Ioi hθ.le)).const_mul C⁻¹)
      ((continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt
        (lt_trans hθ hx))).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx : θ < x := hx
    have hx0 : 0 < x := lt_trans hθ hx
    simp only [Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hx0 _),
      amorosoEquilibrium, hx0, ↓reduceIte, ← hk, ← hθdef]
    have hle : (θ / x) ^ |δ| ≤ 1 :=
      rpow_le_one (div_pos hθ hx0).le ((div_le_one hx0).mpr hx.le) ha.le
    have hexp : exp (-1) ≤ exp (-(θ / x) ^ |δ|) := exp_le_exp.mpr (by linarith)
    rw [le_inv_mul_iff₀ hCpos, hC, show n - k - 1 = n - (k + 1) by ring, rpow_sub hx0]
    have h1 : 0 ≤ x ^ n / x ^ (k + 1) := by positivity
    have h2 : 0 ≤ |δ| / Gamma (k / |δ|) * θ ^ k := by
      have := rpow_pos_of_pos hθ k; positivity
    calc |δ| / Gamma (k / |δ|) * θ ^ k * exp (-1) * (x ^ n / x ^ (k + 1))
        ≤ |δ| / Gamma (k / |δ|) * θ ^ k * exp (-(θ / x) ^ |δ|) * (x ^ n / x ^ (k + 1)) := by
          gcongr
      _ = x ^ n * (|δ| / Gamma (k / |δ|) * θ ^ k / x ^ (k + 1) * exp (-(θ / x) ^ |δ|)) := by
          ring
  have := (integrableOn_Ioi_rpow_iff hθ).mp hint
  linarith

/-- **Polynomial decay of the Amoroso equilibrium.** For `δ < 0`, with shape `k` and scale `θ`,
`x ^ (k + 1) f^∞(x) → (|δ| / Γ(k / |δ|)) θ ^ k` as `x → ∞`: the equilibrium decays like
`x ^ -(k + 1)`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the remark on polynomial decay after
equation (13). -/
theorem tendsto_rpow_mul_amorosoEquilibrium_atTop {μ σ xL δ : ℝ} (hδ : δ < 0) :
    Tendsto (fun x => x ^ (amorosoShape μ σ δ + 1) * amorosoEquilibrium μ σ xL δ x) atTop
      (𝓝 (|δ| / Gamma (amorosoShape μ σ δ / |δ|) *
        amorosoScale μ σ xL δ ^ amorosoShape μ σ δ)) := by
  set k := amorosoShape μ σ δ with hk
  set θ := amorosoScale μ σ xL δ with hθdef
  have ha : 0 < |δ| := abs_pos.mpr hδ.ne
  have hlim : Tendsto (fun x : ℝ => exp (-(θ / x) ^ |δ|)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ => θ / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1 : Tendsto (fun x : ℝ => (θ / x) ^ |δ|) atTop (𝓝 0) := by
      have := ((continuousAt_rpow_const 0 |δ| (Or.inr ha.le)).tendsto).comp h0
      rwa [zero_rpow ha.ne'] at this
    have h2 : Tendsto (fun x : ℝ => -(θ / x) ^ |δ|) atTop (𝓝 0) := by simpa using h1.neg
    have h3 := (Real.continuous_exp.tendsto 0).comp h2
    rw [exp_zero] at h3
    exact h3
  have hmain := hlim.const_mul (|δ| / Gamma (k / |δ|) * θ ^ k)
  rw [mul_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [Ioi_mem_atTop 0] with x hx
  have hx : 0 < x := hx
  simp only [amorosoEquilibrium, hx, ↓reduceIte, ← hk, ← hθdef]
  have : x ^ (k + 1) ≠ 0 := (rpow_pos_of_pos hx _).ne'
  field_simp

/-- **Variance of the Amoroso equilibrium.** For `μ > 0`, `σ ≠ 0`, `x_L > 0`, `δ < 0` and
`σ² |δ| < μ` (that is, `k > 2`), with mean `m = θ Γ(μ / (σ² δ²)) / Γ(k / |δ|)`,
`∫_{(0, ∞)} (x - m)² f^∞(x) dx = θ² (a - b²)`, where `a = Γ((k - 2) / |δ|) / Γ(k / |δ|)` and
`b = Γ(μ / (σ² δ²)) / Γ(k / |δ|)`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the Amoroso density after equation (13).
-/
theorem variance_amorosoEquilibrium {μ σ xL δ : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) (hxL : 0 < xL)
    (hδ : δ < 0) (hvar : σ ^ 2 * |δ| < μ) :
    ∫ x in Ioi 0, (x - amorosoScale μ σ xL δ * Gamma (μ / (σ ^ 2 * δ ^ 2)) /
        Gamma (amorosoShape μ σ δ / |δ|)) ^ 2 * amorosoEquilibrium μ σ xL δ x =
      amorosoScale μ σ xL δ ^ 2 *
        (Gamma ((amorosoShape μ σ δ - 2) / |δ|) / Gamma (amorosoShape μ σ δ / |δ|) -
          (Gamma (μ / (σ ^ 2 * δ ^ 2)) / Gamma (amorosoShape μ σ δ / |δ|)) ^ 2) := by
  set k := amorosoShape μ σ δ with hk
  set θ := amorosoScale μ σ xL δ with hθdef
  set m := θ * Gamma (μ / (σ ^ 2 * δ ^ 2)) / Gamma (k / |δ|) with hm
  have ha : 0 < |δ| := abs_pos.mpr hδ.ne
  have hk2 : 2 < k := by
    have hγa : σ ^ 2 / μ * |δ| < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hμ]; exact hvar
    have hγa0 : 0 < σ ^ 2 / μ * |δ| := by have : 0 < σ ^ 2 := by positivity
                                          positivity
    have : 1 < 1 / (σ ^ 2 / μ * |δ|) := by rw [lt_div_iff₀ hγa0]; linarith
    rw [hk, amorosoShape]; linarith
  have hk1 : (1 : ℝ) < k := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have i0 := integrableOn_rpow_mul_amoroso_of_lt (n := 0) hμ hσ hxL hδ hk0
  have i1 := integrableOn_rpow_mul_amoroso_of_lt (n := 1) hμ hσ hxL hδ hk1
  have i2 := integrableOn_rpow_mul_amoroso_of_lt (n := 2) hμ hσ hxL hδ hk2
  simp only [rpow_zero, one_mul, rpow_one] at i0 i1
  have i2' : IntegrableOn (fun x => x ^ 2 * amorosoEquilibrium μ σ xL δ x) (Ioi 0) := by
    refine i2.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only
    norm_cast
  have h2 := integral_rpow_mul_amorosoEquilibrium (n := 2) hμ hσ hxL hδ hk2
  rw [show (fun x : ℝ => x ^ (2 : ℝ) * amorosoEquilibrium μ σ xL δ x) =
    fun x => x ^ 2 * amorosoEquilibrium μ σ xL δ x by funext x; norm_cast] at h2
  have e : (fun x => (x - m) ^ 2 * amorosoEquilibrium μ σ xL δ x) = fun x =>
      (x ^ 2 * amorosoEquilibrium μ σ xL δ x - 2 * m * (x * amorosoEquilibrium μ σ xL δ x)) +
        m ^ 2 * amorosoEquilibrium μ σ xL δ x := by
    funext x; ring
  rw [e, integral_add (f := fun x => x ^ 2 * amorosoEquilibrium μ σ xL δ x -
      2 * m * (x * amorosoEquilibrium μ σ xL δ x)) (g := fun x => m ^ 2 *
      amorosoEquilibrium μ σ xL δ x) (i2'.fun_sub (i1.const_mul _)) (i0.const_mul _),
    integral_sub (f := fun x => x ^ 2 * amorosoEquilibrium μ σ xL δ x)
      (g := fun x => 2 * m * (x * amorosoEquilibrium μ σ xL δ x)) i2' (i1.const_mul _),
    integral_const_mul, integral_const_mul, h2,
    integral_mul_amorosoEquilibrium_eq_mean hμ hσ hxL hδ,
    integral_amorosoEquilibrium hμ hσ hxL hδ]
  rw [show θ ^ (2 : ℝ) = θ ^ 2 by norm_cast, hm]
  ring

private lemma measurableEmbedding_exp' : MeasurableEmbedding Real.exp :=
  MeasurableEmbedding.of_measurable_inverse measurable_exp
    (by rw [range_exp]; exact measurableSet_Ioi) measurable_log log_exp

/-- **The lognormal equilibrium is the density of the log-normal law.** For `μ > 0`, `σ ≠ 0` and
every `g : ℝ → ℝ`, `∫_{(0, ∞)} g(x) f^∞(x) dx = ∫ g dP`, where `f^∞` is the lognormal
equilibrium and `P = logNormalMeasure (log x_L - γ) γ` is the law of `exp Y` for `Y` normal of
mean `log x_L - γ` and variance `γ = σ² / μ`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the lognormal density after equation
(13). -/
theorem integral_mul_lognormalEquilibrium {μ σ : ℝ} (xL : ℝ) (hμ : 0 < μ) (hσ : σ ≠ 0)
    (g : ℝ → ℝ) :
    ∫ x in Ioi 0, g x * lognormalEquilibrium μ σ xL x =
      ∫ x, g x ∂logNormalMeasure (log xL - σ ^ 2 / μ) (σ ^ 2 / μ).toNNReal := by
  have hγ : 0 < σ ^ 2 / μ := by positivity
  have hv : (σ ^ 2 / μ).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hγ).ne'
  have hcoe : ((σ ^ 2 / μ).toNNReal : ℝ) = σ ^ 2 / μ := Real.coe_toNNReal _ hγ.le
  rw [logNormalMeasure, measurableEmbedding_exp'.integral_map,
    integral_gaussianReal_eq_integral_smul hv]
  have himg := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := exp) (f' := exp)
    MeasurableSet.univ (fun t _ => (hasDerivAt_exp t).hasDerivWithinAt) exp_injective.injOn
    (fun x => g x * lognormalEquilibrium μ σ xL x)
  rw [image_univ, range_exp, Measure.restrict_univ] at himg
  rw [himg]
  congr 1
  funext t
  simp only [lognormalEquilibrium, exp_pos, ↓reduceIte, log_exp, smul_eq_mul,
    abs_of_pos (exp_pos t), gaussianPDFReal, hcoe]
  field_simp

/-- **Normalization of the lognormal equilibrium.** For `μ > 0` and `σ ≠ 0`,
`∫_{(0, ∞)} f^∞(x) dx = 1` for the lognormal equilibrium `f^∞`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the lognormal density after equation
(13). -/
theorem integral_lognormalEquilibrium {μ σ : ℝ} (xL : ℝ) (hμ : 0 < μ) (hσ : σ ≠ 0) :
    ∫ x in Ioi 0, lognormalEquilibrium μ σ xL x = 1 := by
  have h := integral_mul_lognormalEquilibrium xL hμ hσ (fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  simp

/-- **The lognormal equilibrium is nonnegative.** `f^∞(x) ≥ 0` for all parameters and every
real `x`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the lognormal density after equation
(13). -/
theorem lognormalEquilibrium_nonneg (μ σ xL x : ℝ) : 0 ≤ lognormalEquilibrium μ σ xL x := by
  unfold lognormalEquilibrium
  split_ifs with hx
  · have := sqrt_nonneg (2 * π * (σ ^ 2 / μ))
    positivity
  · exact le_rfl

/-- **Power moments of the lognormal equilibrium.** For `μ > 0`, `σ ≠ 0` and every real `n`,
`∫_{(0, ∞)} x ^ n f^∞(x) dx = exp(n (log x_L - γ) + γ n² / 2)`, with `γ = σ² / μ`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the lognormal density after equation
(13). -/
theorem integral_rpow_mul_lognormalEquilibrium {μ σ : ℝ} (xL n : ℝ) (hμ : 0 < μ)
    (hσ : σ ≠ 0) :
    ∫ x in Ioi 0, x ^ n * lognormalEquilibrium μ σ xL x =
      exp (n * (log xL - σ ^ 2 / μ) + σ ^ 2 / μ * n ^ 2 / 2) := by
  have hγ : 0 < σ ^ 2 / μ := by positivity
  have hcoe : ((σ ^ 2 / μ).toNNReal : ℝ) = σ ^ 2 / μ := Real.coe_toNNReal _ hγ.le
  rw [integral_mul_lognormalEquilibrium xL hμ hσ, logNormalMeasure,
    measurableEmbedding_exp'.integral_map]
  have h := congrFun (mgf_id_gaussianReal (μ := log xL - σ ^ 2 / μ)
    (v := (σ ^ 2 / μ).toNNReal)) n
  simp only [mgf, id, hcoe] at h
  rw [show (fun t => exp t ^ n) = fun t => exp (n * t) by
    funext t; rw [rpow_def_of_pos (exp_pos t), log_exp, mul_comm], h]
  congr 1
  ring

/-- **Thin tails of the lognormal equilibrium.** For `μ > 0`, `σ ≠ 0` and every real `n`, the
moment function `x ↦ x ^ n f^∞(x)` is integrable on `(0, ∞)`: every moment is finite.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the remark on slim tails after equation
(13). -/
theorem integrableOn_rpow_mul_lognormalEquilibrium {μ σ : ℝ} (xL n : ℝ) (hμ : 0 < μ)
    (hσ : σ ≠ 0) :
    IntegrableOn (fun x => x ^ n * lognormalEquilibrium μ σ xL x) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_rpow_mul_lognormalEquilibrium xL n hμ hσ]
  exact (exp_pos _).ne'

/-- **Mean of the lognormal equilibrium.** For `μ > 0`, `σ ≠ 0` and `x_L > 0`, the mean tumour
volume at equilibrium is `∫_{(0, ∞)} x f^∞(x) dx = x_L exp(-γ / 2)`, with `γ = σ² / μ`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the lognormal density after equation
(13). -/
theorem integral_mul_lognormalEquilibrium_eq_mean {μ σ xL : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0)
    (hxL : 0 < xL) :
    ∫ x in Ioi 0, x * lognormalEquilibrium μ σ xL x = xL * exp (-(σ ^ 2 / μ) / 2) := by
  have h := integral_rpow_mul_lognormalEquilibrium xL 1 hμ hσ
  simp only [rpow_one] at h
  rw [h, show 1 * (log xL - σ ^ 2 / μ) + σ ^ 2 / μ * 1 ^ 2 / 2 = log xL + (-(σ ^ 2 / μ) / 2) by
    ring, exp_add, exp_log hxL]

/-- **Variance of the lognormal equilibrium.** For `μ > 0`, `σ ≠ 0` and `x_L > 0`, with
`γ = σ² / μ`,
`∫_{(0, ∞)} (x - x_L exp(-γ / 2))² f^∞(x) dx = x_L² exp(-γ) (exp γ - 1)`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the lognormal density after equation
(13). -/
theorem variance_lognormalEquilibrium {μ σ xL : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) (hxL : 0 < xL) :
    ∫ x in Ioi 0, (x - xL * exp (-(σ ^ 2 / μ) / 2)) ^ 2 * lognormalEquilibrium μ σ xL x =
      xL ^ 2 * exp (-(σ ^ 2 / μ)) * (exp (σ ^ 2 / μ) - 1) := by
  set m := xL * exp (-(σ ^ 2 / μ) / 2) with hm
  have i0 := integrableOn_rpow_mul_lognormalEquilibrium xL 0 hμ hσ
  have i1 := integrableOn_rpow_mul_lognormalEquilibrium xL 1 hμ hσ
  have i2 := integrableOn_rpow_mul_lognormalEquilibrium xL 2 hμ hσ
  simp only [rpow_zero, one_mul, rpow_one] at i0 i1
  have i2' : IntegrableOn (fun x => x ^ 2 * lognormalEquilibrium μ σ xL x) (Ioi 0) := by
    refine i2.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only
    norm_cast
  have hsplit : ∫ x in Ioi 0, (x - m) ^ 2 * lognormalEquilibrium μ σ xL x =
      (∫ x in Ioi 0, x ^ 2 * lognormalEquilibrium μ σ xL x) -
        2 * m * (∫ x in Ioi 0, x * lognormalEquilibrium μ σ xL x) +
          m ^ 2 * ∫ x in Ioi 0, lognormalEquilibrium μ σ xL x := by
    have e : (fun x => (x - m) ^ 2 * lognormalEquilibrium μ σ xL x) = fun x =>
        (x ^ 2 * lognormalEquilibrium μ σ xL x - 2 * m * (x * lognormalEquilibrium μ σ xL x)) +
          m ^ 2 * lognormalEquilibrium μ σ xL x := by
      funext x; ring
    rw [e, integral_add (f := fun x => x ^ 2 * lognormalEquilibrium μ σ xL x -
        2 * m * (x * lognormalEquilibrium μ σ xL x)) (g := fun x => m ^ 2 *
        lognormalEquilibrium μ σ xL x) (i2'.fun_sub (i1.const_mul _)) (i0.const_mul _),
      integral_sub (f := fun x => x ^ 2 * lognormalEquilibrium μ σ xL x)
        (g := fun x => 2 * m * (x * lognormalEquilibrium μ σ xL x)) i2' (i1.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hsplit, integral_mul_lognormalEquilibrium_eq_mean hμ hσ hxL,
    integral_lognormalEquilibrium xL hμ hσ]
  have h2 := integral_rpow_mul_lognormalEquilibrium xL 2 hμ hσ
  rw [show (fun x : ℝ => x ^ (2 : ℝ) * lognormalEquilibrium μ σ xL x) =
    fun x => x ^ 2 * lognormalEquilibrium μ σ xL x by funext x; norm_cast] at h2
  rw [h2, hm]
  have e1 : exp (2 * (log xL - σ ^ 2 / μ) + σ ^ 2 / μ * 2 ^ 2 / 2) = xL ^ 2 := by
    rw [show 2 * (log xL - σ ^ 2 / μ) + σ ^ 2 / μ * 2 ^ 2 / 2 = 2 * log xL by ring,
      show (2 : ℝ) * log xL = ((2 : ℕ) : ℝ) * log xL by norm_num, exp_nat_mul, exp_log hxL]
  have e2 : exp (-(σ ^ 2 / μ) / 2) * exp (-(σ ^ 2 / μ) / 2) = exp (-(σ ^ 2 / μ)) := by
    rw [← exp_add]; congr 1; ring
  have e3 : exp (σ ^ 2 / μ) * exp (-(σ ^ 2 / μ)) = 1 := by rw [← exp_add]; simp
  rw [e1]
  linear_combination (-xL ^ 2) * e3 + (-xL ^ 2) * e2

/-! ### Zero flux, stationarity and uniqueness -/

private lemma prof_pos (μ σ xL δ : ℝ) {x : ℝ} (hx : 0 < x) : 0 < prof μ σ xL δ x := by
  unfold prof
  positivity

private lemma differentiableAt_prof (μ σ δ : ℝ) {xL x : ℝ} (hxL : 0 < xL) (hx : 0 < x) :
    DifferentiableAt ℝ (prof μ σ xL δ) x :=
  ((((hasDerivAt_gpot δ _).differentiableAt.comp x
    ((differentiableAt_id.div_const xL).log (div_pos hx hxL).ne')).const_mul _).exp).div
      (differentiableAt_pow 2) (by positivity)

private lemma differentiableAt_transition (μ δ : ℝ) {xL x : ℝ} (hxL : 0 < xL) (hx : 0 < x) :
    DifferentiableAt ℝ (fun y => transition μ δ (y / xL)) x := by
  by_cases hδ : δ = 0
  · simp only [transition, hδ, ↓reduceIte]
    exact ((differentiableAt_id.div_const xL).log (div_pos hx hxL).ne').const_mul _
  · simp only [transition, hδ, ↓reduceIte]
    exact (((differentiableAt_id.div_const xL).rpow_const
      (Or.inl (div_pos hx hxL).ne')).const_sub 1).const_mul _

private lemma stationary_of_flux_eq_zero {μ σ xL δ : ℝ} {f : ℝ → ℝ} (hσ : σ ≠ 0) {x : ℝ}
    (hx : 0 < x) (hflux : ∀ y, 0 < y → flux μ σ xL δ f y = 0)
    (hA : DifferentiableAt ℝ (fun y => transition μ δ (y / xL) * y * f y) x) :
    -deriv (fun y => transition μ δ (y / xL) * y * f y) x +
        σ ^ 2 / 2 * deriv (fun y => deriv (fun z => z ^ 2 * f z) y) x = 0 ∧
      fokkerPlanck μ σ xL δ f x = 0 := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hev : (fun y => deriv (fun z => z ^ 2 * f z) y) =ᶠ[𝓝 x]
      fun y => 2 / σ ^ 2 * (transition μ δ (y / xL) * y * f y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have h := hflux y hy
    rw [flux] at h
    calc deriv (fun z => z ^ 2 * f z) y
        = 2 / σ ^ 2 * (σ ^ 2 / 2 * deriv (fun z => z ^ 2 * f z) y) := by field_simp
      _ = 2 / σ ^ 2 * (transition μ δ (y / xL) * y * f y) := by
          rw [show σ ^ 2 / 2 * deriv (fun z => z ^ 2 * f z) y =
            transition μ δ (y / xL) * y * f y by linarith]
  have hfl : flux μ σ xL δ f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using hflux y hy
  constructor
  · rw [hev.deriv_eq, deriv_const_mul _ hA]
    field_simp
    ring
  · rw [fokkerPlanck, hfl.deriv_eq, deriv_const]

private lemma isNoFluxEquilibrium_of_eq_mul_prof {μ σ xL δ c : ℝ} {f : ℝ → ℝ} (hσ : σ ≠ 0)
    (hxL : 0 < xL) (hf : ∀ x, 0 < x → f x = c * prof μ σ xL δ x)
    (hnn : ∀ x, 0 < x → 0 ≤ f x) (hint : ∫ x in Ioi 0, f x = 1) :
    IsNoFluxEquilibrium μ σ xL δ f ∧ ∀ x, 0 < x →
      -deriv (fun y => transition μ δ (y / xL) * y * f y) x +
        σ ^ 2 / 2 * deriv (fun y => deriv (fun z => z ^ 2 * f z) y) x = 0 := by
  have hev : ∀ x, 0 < x → f =ᶠ[𝓝 x] fun y => c * prof μ σ xL δ y := fun x hx => by
    filter_upwards [Ioi_mem_nhds hx] with y hy using hf y hy
  have hdiff : ∀ x, 0 < x → DifferentiableAt ℝ f x := fun x hx =>
    ((differentiableAt_prof μ σ δ hxL hx).const_mul c).congr_of_eventuallyEq (hev x hx)
  have hflux : ∀ x, 0 < x → flux μ σ xL δ f x = 0 := fun x hx => by
    rw [flux_congr μ σ xL δ (hev x hx), flux_prof μ δ hσ hxL hx, mul_zero]
  have hfl : ∀ x, 0 < x → flux μ σ xL δ f =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [Ioi_mem_nhds hx] with y hy using hflux y hy
  have hA : ∀ x, 0 < x →
      DifferentiableAt ℝ (fun y => transition μ δ (y / xL) * y * f y) x := fun x hx =>
    ((differentiableAt_transition μ δ hxL hx).mul differentiableAt_id).mul (hdiff x hx)
  refine ⟨⟨fun x hx => (hdiff x hx).differentiableWithinAt,
    fun x hx => ((differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
      (hfl x hx)).differentiableWithinAt,
    fun x hx => (stationary_of_flux_eq_zero hσ hx hflux (hA x hx)).2, ?_, hnn, hint⟩,
    fun x hx => (stationary_of_flux_eq_zero hσ hx hflux (hA x hx)).1⟩
  exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hflux y hy).symm)

private lemma eq_mul_prof_of_isNoFluxEquilibrium {μ σ xL δ : ℝ} {f : ℝ → ℝ} (hσ : σ ≠ 0)
    (hxL : 0 < xL) (hf : IsNoFluxEquilibrium μ σ xL δ f) :
    ∃ C, ∀ x, 0 < x → f x = C * prof μ σ xL δ x := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  -- The flux is constant on `(0, ∞)`, and the no-flux condition makes it zero.
  have hconst : ∀ x ∈ Ioi (0 : ℝ), flux μ σ xL δ f x = flux μ σ xL δ f 1 := fun x hx =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hf.differentiableOn_flux
      (fun y hy => hf.stationary y hy) hx (by norm_num : (1 : ℝ) ∈ Ioi 0)
  have hlim : Tendsto (flux μ σ xL δ f) (𝓝[>] 0) (𝓝 (flux μ σ xL δ f 1)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hconst y hy).symm)
  have h0 := tendsto_nhds_unique hlim hf.tendsto_flux
  have hJ : ∀ x, 0 < x → flux μ σ xL δ f x = 0 := fun x hx => by rw [hconst x hx, h0]
  -- The ratio `x ^ 2 f(x) / (x ^ 2 prof(x))` has zero derivative.
  set g : ℝ → ℝ := fun y => y ^ 2 * f y with hg
  set Q : ℝ → ℝ := fun y => y ^ 2 * prof μ σ xL δ y with hQ
  have hQpos : ∀ y, 0 < y → 0 < Q y := fun y hy => by
    simp only [hQ]; have := prof_pos μ σ xL δ hy; positivity
  have hderiv : ∀ y, 0 < y → HasDerivAt (fun y => g y / Q y) 0 y := fun y hy => by
    have hfd : DifferentiableAt ℝ f y :=
      (hf.differentiableOn y hy).differentiableAt (Ioi_mem_nhds hy)
    have hgd : HasDerivAt g (deriv g y) y :=
      ((differentiableAt_pow 2).mul hfd).hasDerivAt
    have hgv : deriv g y = -(μ / σ ^ 2) * gpot' δ (log (y / xL)) * y * f y := by
      have h := hJ y hy
      rw [flux, transition_eq_gpot' μ δ (div_pos hy hxL)] at h
      have h' : σ ^ 2 / 2 * deriv g y = -(μ / 2) * gpot' δ (log (y / xL)) * y * f y := by
        simp only [hg]; linarith
      field_simp
      linear_combination 2 * h'
    have hQd := hasDerivAt_sq_mul_prof μ σ δ hxL hy
    have hdiv := hgd.div hQd (hQpos y hy).ne'
    convert hdiv using 1
    have hQy : Q y = exp (-(μ / σ ^ 2) * gpot δ (log (y / xL))) := by
      simp only [hQ, prof]; field_simp
    rw [hgv, ← hQy]
    simp only [hg]
    field_simp
    ring
  have hq : ∀ x ∈ Ioi (0 : ℝ), g x / Q x = g 1 / Q 1 := fun x hx =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun y hy => (hderiv y (mem_Ioi.mp hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => (hderiv y (mem_Ioi.mp hy)).deriv) hx (by norm_num : (1 : ℝ) ∈ Ioi 0)
  refine ⟨g 1 / Q 1, fun x hx => ?_⟩
  have h := hq x hx
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  have hpx := (prof_pos μ σ xL δ hx).ne'
  simp only [hg, hQ] at h ⊢
  rw [← h]
  field_simp

private lemma eqOn_of_isNoFluxEquilibrium {μ σ xL δ c : ℝ} {f g : ℝ → ℝ} (hσ : σ ≠ 0)
    (hxL : 0 < xL) (hf : IsNoFluxEquilibrium μ σ xL δ f)
    (hg : ∀ x, 0 < x → g x = c * prof μ σ xL δ x) (hgint : ∫ x in Ioi 0, g x = 1) :
    EqOn f g (Ioi 0) := by
  obtain ⟨C, hC⟩ := eq_mul_prof_of_isNoFluxEquilibrium hσ hxL hf
  have h1 := hf.integral_eq_one
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => hC x (mem_Ioi.mp hx)),
    integral_const_mul] at h1
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => hg x (mem_Ioi.mp hx)),
    integral_const_mul] at hgint
  have hZ : ∫ x in Ioi 0, prof μ σ xL δ x ≠ 0 := by
    intro h; rw [h, mul_zero] at hgint; exact zero_ne_one hgint
  have hCc : C = c := mul_right_cancel₀ hZ (h1.trans hgint.symm)
  intro x hx
  rw [hC x (mem_Ioi.mp hx), hg x (mem_Ioi.mp hx), hCc]

/-- **The lognormal law is a no-flux equilibrium of Gompertz growth.** For `μ > 0`, `σ ≠ 0` and
`x_L > 0`, the lognormal equilibrium is a stationary probability density of the Fokker–Planck
equation with `δ = 0` and no flux at `0` (`IsNoFluxEquilibrium`).

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, equation (13) and the lognormal density
after it. -/
theorem isNoFluxEquilibrium_lognormalEquilibrium {μ σ xL : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0)
    (hxL : 0 < xL) : IsNoFluxEquilibrium μ σ xL 0 (lognormalEquilibrium μ σ xL) :=
  (isNoFluxEquilibrium_of_eq_mul_prof hσ hxL (fun _ hx => lognormal_eq_mul_prof hμ hσ hxL hx)
    (fun x _ => lognormalEquilibrium_nonneg μ σ xL x) (integral_lognormalEquilibrium xL hμ hσ)).1

/-- **Stationary Fokker–Planck equation for the lognormal equilibrium.** For `μ > 0`, `σ ≠ 0`,
`x_L > 0` and `x > 0`, the lognormal equilibrium `f^∞` satisfies
`-∂_x [Φ_0(x / x_L) x f^∞(x)] + (σ² / 2) ∂²_x [x² f^∞(x)] = 0`, with
`Φ_0(y) = -(μ / 2) log y`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, equations (11) and (13). -/
theorem stationary_lognormalEquilibrium {μ σ xL x : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0)
    (hxL : 0 < xL) (hx : 0 < x) :
    -deriv (fun y => transition μ 0 (y / xL) * y * lognormalEquilibrium μ σ xL y) x +
      σ ^ 2 / 2 * deriv (fun y => deriv (fun z => z ^ 2 * lognormalEquilibrium μ σ xL z) y) x =
        0 :=
  (isNoFluxEquilibrium_of_eq_mul_prof hσ hxL (fun _ hx => lognormal_eq_mul_prof hμ hσ hxL hx)
    (fun x _ => lognormalEquilibrium_nonneg μ σ xL x)
    (integral_lognormalEquilibrium xL hμ hσ)).2 x hx

/-- **Zero flux of the lognormal equilibrium.** For `μ > 0`, `σ ≠ 0`, `x_L > 0` and `x > 0`,
`-Φ_0(x / x_L) x f^∞(x) + (σ² / 2) ∂_x [x² f^∞(x)] = 0` for the lognormal equilibrium `f^∞`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the equilibrium equation after equation
(12). -/
theorem flux_lognormalEquilibrium {μ σ xL x : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) (hxL : 0 < xL)
    (hx : 0 < x) : flux μ σ xL 0 (lognormalEquilibrium μ σ xL) x = 0 := by
  have hev : lognormalEquilibrium μ σ xL =ᶠ[𝓝 x] fun y =>
      xL * exp (-(σ ^ 2 / μ) / 2) / √(2 * π * (σ ^ 2 / μ)) * prof μ σ xL 0 y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using lognormal_eq_mul_prof hμ hσ hxL hy
  rw [flux_congr μ σ xL 0 hev, flux_prof μ 0 hσ hxL hx, mul_zero]

/-- **Uniqueness of the Gompertz equilibrium.** For `μ > 0`, `σ ≠ 0` and `x_L > 0`, every
no-flux equilibrium `f` of the Fokker–Planck equation with `δ = 0` (`IsNoFluxEquilibrium`)
equals the lognormal equilibrium on `(0, ∞)`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, after equation (12). -/
theorem eqOn_lognormalEquilibrium {μ σ xL : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) (hxL : 0 < xL)
    {f : ℝ → ℝ} (hf : IsNoFluxEquilibrium μ σ xL 0 f) :
    EqOn f (lognormalEquilibrium μ σ xL) (Ioi 0) :=
  eqOn_of_isNoFluxEquilibrium hσ hxL hf (fun _ hx => lognormal_eq_mul_prof hμ hσ hxL hx)
    (integral_lognormalEquilibrium xL hμ hσ)

/-- **The Amoroso law is a no-flux equilibrium of von Bertalanffy growth.** For `μ > 0`, `σ ≠ 0`,
`x_L > 0` and `δ < 0`, the Amoroso equilibrium is a stationary probability density of the
Fokker–Planck equation with no flux at `0` (`IsNoFluxEquilibrium`).

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, equation (13) and the Amoroso density
after it. -/
theorem isNoFluxEquilibrium_amorosoEquilibrium {μ σ xL δ : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0)
    (hxL : 0 < xL) (hδ : δ < 0) :
    IsNoFluxEquilibrium μ σ xL δ (amorosoEquilibrium μ σ xL δ) :=
  (isNoFluxEquilibrium_of_eq_mul_prof hσ hxL
    (fun _ hx => amoroso_eq_mul_prof hμ hσ hxL hδ hx)
    (fun x _ => amorosoEquilibrium_nonneg hμ hσ hxL hδ x)
    (integral_amorosoEquilibrium hμ hσ hxL hδ)).1

/-- **Stationary Fokker–Planck equation for the Amoroso equilibrium.** For `μ > 0`, `σ ≠ 0`,
`x_L > 0`, `δ < 0` and `x > 0`, the Amoroso equilibrium `f^∞` satisfies
`-∂_x [Φ_δ(x / x_L) x f^∞(x)] + (σ² / 2) ∂²_x [x² f^∞(x)] = 0`, with
`Φ_δ(y) = (μ / (2 δ)) (1 - y ^ δ)`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, equations (11) and (13). -/
theorem stationary_amorosoEquilibrium {μ σ xL δ x : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0)
    (hxL : 0 < xL) (hδ : δ < 0) (hx : 0 < x) :
    -deriv (fun y => transition μ δ (y / xL) * y * amorosoEquilibrium μ σ xL δ y) x +
      σ ^ 2 / 2 *
        deriv (fun y => deriv (fun z => z ^ 2 * amorosoEquilibrium μ σ xL δ z) y) x = 0 :=
  (isNoFluxEquilibrium_of_eq_mul_prof hσ hxL
    (fun _ hx => amoroso_eq_mul_prof hμ hσ hxL hδ hx)
    (fun x _ => amorosoEquilibrium_nonneg hμ hσ hxL hδ x)
    (integral_amorosoEquilibrium hμ hσ hxL hδ)).2 x hx

/-- **Zero flux of the Amoroso equilibrium.** For `μ > 0`, `σ ≠ 0`, `x_L > 0`, `δ < 0` and
`x > 0`, `-Φ_δ(x / x_L) x f^∞(x) + (σ² / 2) ∂_x [x² f^∞(x)] = 0` for the Amoroso equilibrium
`f^∞`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the equilibrium equation after equation
(12). -/
theorem flux_amorosoEquilibrium {μ σ xL δ x : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) (hxL : 0 < xL)
    (hδ : δ < 0) (hx : 0 < x) : flux μ σ xL δ (amorosoEquilibrium μ σ xL δ) x = 0 := by
  have hev : amorosoEquilibrium μ σ xL δ =ᶠ[𝓝 x] fun y =>
      |δ| / Gamma (amorosoShape μ σ δ / |δ|) * amorosoScale μ σ xL δ ^ amorosoShape μ σ δ *
        exp (log xL / (σ ^ 2 / μ * δ) - 1 / (σ ^ 2 / μ * δ ^ 2)) * prof μ σ xL δ y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using amoroso_eq_mul_prof hμ hσ hxL hδ hy
  rw [flux_congr μ σ xL δ hev, flux_prof μ δ hσ hxL hx, mul_zero]

/-- **Uniqueness of the von Bertalanffy equilibrium.** For `μ > 0`, `σ ≠ 0`, `x_L > 0` and
`δ < 0`, every no-flux equilibrium `f` of the Fokker–Planck equation (`IsNoFluxEquilibrium`)
equals the Amoroso equilibrium on `(0, ∞)`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, after equation (12). -/
theorem eqOn_amorosoEquilibrium {μ σ xL δ : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) (hxL : 0 < xL)
    (hδ : δ < 0) {f : ℝ → ℝ} (hf : IsNoFluxEquilibrium μ σ xL δ f) :
    EqOn f (amorosoEquilibrium μ σ xL δ) (Ioi 0) :=
  eqOn_of_isNoFluxEquilibrium hσ hxL hf (fun _ hx => amoroso_eq_mul_prof hμ hσ hxL hδ hx)
    (integral_amorosoEquilibrium hμ hσ hxL hδ)

/-! ### The Gompertz limit `δ → 0` -/

private lemma tendsto_gpot'_zero (t : ℝ) : Tendsto (fun δ => gpot' δ t) (𝓝 0) (𝓝 t) := by
  have hd : HasDerivAt (fun δ : ℝ => exp (δ * t)) t 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).mul_const t).exp
    simpa using this
  have hs := hd.tendsto_slope_zero
  have hne : Tendsto (fun δ => gpot' δ t) (𝓝[≠] 0) (𝓝 t) := by
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : δ ≠ 0 := hδ
    simp only [gpot', hδ', ↓reduceIte, zero_add, zero_mul, exp_zero, smul_eq_mul]
    rw [inv_mul_eq_div]
  have hc : ContinuousAt (fun δ => gpot' δ t) 0 := by
    refine continuousWithinAt_compl_self.mp ?_
    simpa [ContinuousWithinAt, gpot'] using hne
  simpa [gpot'] using hc.tendsto

/-- **von Bertalanffy form of the growth law.** For `δ ≠ 0`, `x_L > 0` and `x > 0`, the growth
rate of the deterministic law `dx/dt = Φ_δ(x / x_L) x` is
`Φ_δ(x / x_L) x = p x ^ (δ + 1) - q x` with `p = -μ / (2 δ x_L ^ δ)` and `q = -μ / (2 δ)`, the
von Bertalanffy form for `-1 ≤ δ < 0`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.1, equations (3) and (5). -/
theorem transition_mul_eq {μ δ xL x : ℝ} (hδ : δ ≠ 0) (hxL : 0 < xL) (hx : 0 < x) :
    transition μ δ (x / xL) * x = -(μ / (2 * δ * xL ^ δ)) * x ^ (δ + 1) - -(μ / (2 * δ)) * x := by
  have hp : xL ^ δ ≠ 0 := (rpow_pos_of_pos hxL δ).ne'
  simp only [transition, hδ, ↓reduceIte]
  rw [div_rpow hx.le hxL.le, rpow_add hx, rpow_one]
  field_simp
  ring

/-- **Gompertz limit of the transition function.** For every `μ` and `y > 0`,
`Φ_δ(y) → -(μ / 2) log y` as `δ → 0`, so the Gompertz branch `δ = 0` of `transition` is the
continuous extension of the von Bertalanffy and logistic branches.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.1, equations (3) and (4). -/
theorem tendsto_transition_zero (μ : ℝ) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun δ => transition μ δ y) (𝓝 0) (𝓝 (-(μ / 2) * log y)) := by
  have h := (tendsto_gpot'_zero (log y)).const_mul (-(μ / 2))
  refine h.congr' (Eventually.of_forall fun δ => ?_)
  simp only [transition_eq_gpot' μ δ hy]

private lemma abs_gpot_sub_le {δ y : ℝ} (hδy : |δ * y| ≤ 1) :
    |gpot δ y - y ^ 2 / 2| ≤ |δ| * |y| ^ 3 := by
  by_cases hδ : δ = 0
  · simp [gpot, hδ]
  have hb := Real.exp_bound hδy (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, Nat.succ_eq_add_one, Nat.cast_ofNat] at hb
  norm_num at hb
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hrw : gpot δ y - y ^ 2 / 2 = (exp (δ * y) - (1 + δ * y + (δ * y) ^ 2 / 2)) / δ ^ 2 := by
    simp only [gpot, hδ, ↓reduceIte]
    field_simp
    ring
  rw [hrw, abs_div, abs_of_pos hδ2, div_le_iff₀ hδ2]
  have h0 : 0 ≤ (|δ| * |y|) ^ 3 := pow_nonneg (mul_nonneg (abs_nonneg δ) (abs_nonneg y)) 3
  calc |exp (δ * y) - (1 + δ * y + (δ * y) ^ 2 / 2)|
      ≤ (|δ| * |y|) ^ 3 * (2 / 9) := hb
    _ ≤ (|δ| * |y|) ^ 3 := by nlinarith
    _ = |δ| * |y| ^ 3 * δ ^ 2 := by
        rw [mul_pow, ← sq_abs δ]
        ring

private lemma tendsto_gpot_zero (y : ℝ) : Tendsto (fun δ => gpot δ y) (𝓝 0) (𝓝 (y ^ 2 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun δ : ℝ => |δ| * |y| ^ 3) (𝓝 0) (𝓝 0) := by
    exact (continuous_abs.mul continuous_const).tendsto' 0 0 (by simp)
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), |δ * y| ≤ 1 := by
    have : Tendsto (fun δ : ℝ => |δ * y|) (𝓝 0) (𝓝 0) := by
      exact (continuous_id'.mul continuous_const).abs.tendsto' 0 0 (by simp)
    exact this.eventually (Iic_mem_nhds one_pos)
  refine squeeze_zero' (Eventually.of_forall fun δ => norm_nonneg _) ?_ hlim
  filter_upwards [hev] with δ hδ
  rw [Real.norm_eq_abs]
  exact abs_gpot_sub_le hδ

private lemma tendsto_prof_zero (μ σ xL x : ℝ) :
    Tendsto (fun δ => prof μ σ xL δ x) (𝓝 0) (𝓝 (prof μ σ xL 0 x)) := by
  have h := (Real.continuous_exp.tendsto _).comp
    ((tendsto_gpot_zero (log (x / xL))).const_mul (-(μ / σ ^ 2)))
  have h2 := h.div_const (x ^ 2)
  simpa [prof, gpot, Function.comp_def] using h2

private lemma gpot_nonneg {δ : ℝ} (y : ℝ) : 0 ≤ gpot δ y := by
  unfold gpot
  split_ifs
  · positivity
  · have := add_one_le_exp (δ * y)
    have : 0 ≤ exp (δ * y) - 1 - δ * y := by linarith
    positivity

private lemma sq_half_le_gpot {δ y : ℝ} (hδ : δ < 0) (hy : y ≤ 0) : y ^ 2 / 2 ≤ gpot δ y := by
  have hu : 0 ≤ δ * y := mul_nonneg_of_nonpos_of_nonpos hδ.le hy
  have hq := quadratic_le_exp_of_nonneg hu
  have hδ2 : 0 < δ ^ 2 := by nlinarith
  simp only [gpot, hδ.ne, ↓reduceIte]
  rw [le_div_iff₀ hδ2]
  nlinarith

private lemma integrableOn_prof_zero {μ σ xL : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) (hxL : 0 < xL) :
    IntegrableOn (prof μ σ xL 0) (Ioi 0) := by
  have hL := integrableOn_rpow_mul_lognormalEquilibrium xL 0 hμ hσ
  simp only [rpow_zero, one_mul] at hL
  set c := xL * exp (-(σ ^ 2 / μ) / 2) / √(2 * π * (σ ^ 2 / μ)) with hc
  have hγ : 0 < σ ^ 2 / μ := by positivity
  have hcpos : 0 < c :=
    div_pos (mul_pos hxL (exp_pos _)) (sqrt_pos.mpr (show 0 < 2 * π * (σ ^ 2 / μ) by positivity))
  refine IntegrableOn.congr_fun (hL.const_mul c⁻¹) (fun x hx => ?_) measurableSet_Ioi
  rw [lognormal_eq_mul_prof hμ hσ hxL hx, ← hc]
  field_simp

private lemma tendsto_integral_prof {μ σ xL : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) (hxL : 0 < xL) :
    Tendsto (fun δ => ∫ x in Ioi 0, prof μ σ xL δ x) (𝓝[<] 0)
      (𝓝 (∫ x in Ioi 0, prof μ σ xL 0 x)) := by
  have hc : 0 < μ / σ ^ 2 := by positivity
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => prof μ σ xL 0 x + (Ioi xL).indicator (fun x => (x ^ 2)⁻¹) x) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun δ => ContinuousOn.aestronglyMeasurable
      (fun x hx => (differentiableAt_prof μ σ δ hxL hx).continuousAt.continuousWithinAt)
      measurableSet_Ioi
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ : δ < 0 := hδ
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx : 0 < x := hx
    rw [Real.norm_eq_abs, abs_of_pos (prof_pos μ σ xL δ hx)]
    have hind : 0 ≤ (Ioi xL).indicator (fun x : ℝ => (x ^ 2)⁻¹) x :=
      indicator_nonneg (fun y _ => by positivity) x
    by_cases hy : log (x / xL) ≤ 0
    · have h1 : prof μ σ xL δ x ≤ prof μ σ xL 0 x := by
        have he : -(μ / σ ^ 2) * gpot δ (log (x / xL)) ≤
            -(μ / σ ^ 2) * gpot 0 (log (x / xL)) := by
          have := sq_half_le_gpot hδ hy
          simp only [gpot, ↓reduceIte] at this ⊢
          nlinarith
        exact div_le_div_of_nonneg_right (exp_le_exp.mpr he) (by positivity)
      linarith
    · have hx' : xL < x := by
        rw [not_le, log_pos_iff (div_pos hx hxL).le, one_lt_div hxL] at hy
        exact hy
      rw [indicator_of_mem (show x ∈ Ioi xL from hx')]
      have h1 : prof μ σ xL δ x ≤ (x ^ 2)⁻¹ := by
        simp only [prof]
        rw [div_eq_mul_inv]
        have : exp (-(μ / σ ^ 2) * gpot δ (log (x / xL))) ≤ 1 := by
          rw [exp_le_one_iff]
          have := gpot_nonneg (δ := δ) (log (x / xL))
          nlinarith
        have : 0 ≤ (x ^ 2)⁻¹ := by positivity
        nlinarith
      have h2 := (prof_pos μ σ xL 0 hx).le
      linarith
  · refine (integrableOn_prof_zero hμ hσ hxL).add ?_
    have hr := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hxL
    have hr' : IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Ioi xL) := by
      refine hr.congr_fun (fun x hx => ?_) measurableSet_Ioi
      have hx : 0 < x := lt_trans hxL hx
      simp only
      rw [rpow_neg hx.le]
      norm_cast
    exact (hr'.integrable_indicator measurableSet_Ioi).restrict
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => ?_)
    exact (tendsto_prof_zero μ σ xL x).mono_left nhdsWithin_le_nhds

private lemma eq_prof_div_of_eq_mul_prof {μ σ xL δ c : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x, 0 < x → f x = c * prof μ σ xL δ x) (hint : ∫ x in Ioi 0, f x = 1) :
    (∫ x in Ioi 0, prof μ σ xL δ x) ≠ 0 ∧
      ∀ x, 0 < x → f x = prof μ σ xL δ x / ∫ y in Ioi 0, prof μ σ xL δ y := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => hf x (mem_Ioi.mp hx)),
    integral_const_mul] at hint
  have hZ : (∫ x in Ioi 0, prof μ σ xL δ x) ≠ 0 := by
    intro h; rw [h, mul_zero] at hint; exact zero_ne_one hint
  refine ⟨hZ, fun x hx => ?_⟩
  rw [hf x hx, eq_div_iff hZ]
  linear_combination prof μ σ xL δ x * hint

/-- **Gompertz limit of the von Bertalanffy equilibria.** For `μ > 0`, `σ ≠ 0`, `x_L > 0` and
`x > 0`, the Amoroso equilibrium at `x` tends to the lognormal equilibrium at `x` as `δ → 0⁻`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, equation (13) and the two equilibria
after it. -/
theorem tendsto_amorosoEquilibrium_lognormalEquilibrium {μ σ xL x : ℝ} (hμ : 0 < μ)
    (hσ : σ ≠ 0) (hxL : 0 < xL) (hx : 0 < x) :
    Tendsto (fun δ => amorosoEquilibrium μ σ xL δ x) (𝓝[<] 0)
      (𝓝 (lognormalEquilibrium μ σ xL x)) := by
  obtain ⟨hZ0, hL⟩ := eq_prof_div_of_eq_mul_prof
    (fun _ hy => lognormal_eq_mul_prof hμ hσ hxL hy) (integral_lognormalEquilibrium xL hμ hσ)
  rw [hL x hx]
  refine (((tendsto_prof_zero μ σ xL x).mono_left nhdsWithin_le_nhds).div
    (tendsto_integral_prof hμ hσ hxL) hZ0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact ((eq_prof_div_of_eq_mul_prof (fun _ hy => amoroso_eq_mul_prof hμ hσ hxL hδ hy)
    (integral_amorosoEquilibrium hμ hσ hxL hδ)).2 x hx).symm

/-! ### Averaging over the clinical parameters -/

private lemma integral_Ioi_integral_eq_one {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z)
    [IsProbabilityMeasure ρ] (F : Z → ℝ → ℝ) (hF : Measurable (Function.uncurry F))
    (hnn : ∀ z x, 0 ≤ F z x) (h1 : ∀ z, ∫ x in Ioi 0, F z x = 1) :
    ∫ x in Ioi 0, ∫ z, F z x ∂ρ = 1 := by
  have hint : Integrable (Function.uncurry F) (ρ.prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff hF.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z => Integrable.of_integral_ne_zero (by
      simp only [Function.uncurry_apply_pair]; rw [h1 z]; exact one_ne_zero), ?_⟩
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (hnn _ _), h1]
    exact integrable_const 1
  rw [← integral_integral_swap (f := F) hint]
  simp [h1]

private lemma measurable_gamma_comp {Z : Type*} [MeasurableSpace Z] {g : Z → ℝ}
    (hg : Measurable g) (hpos : ∀ z, 0 < g z) : Measurable fun z => Gamma (g z) := by
  classical
  have hc : ContinuousOn Gamma (Ioi 0) := fun s hs =>
    (Real.differentiableAt_Gamma fun m => by
      have : (0 : ℝ) < s := hs
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      intro h; linarith).continuousAt.continuousWithinAt
  have hm : Measurable ((Ioi (0 : ℝ)).piecewise Gamma fun _ => 1) :=
    hc.measurable_piecewise continuousOn_const measurableSet_Ioi
  have heq : (fun z => Gamma (g z)) = ((Ioi (0 : ℝ)).piecewise Gamma fun _ => 1) ∘ g :=
    funext fun z => by simp [Function.comp, Set.piecewise, show g z ∈ Ioi (0 : ℝ) from hpos z]
  rw [heq]
  exact hm.comp hg

/-- **Average of the Gompertz equilibria over the clinical parameters.** Let the clinical
parameters `z` have a probability law `ρ` on a measurable space `Z`, and let `μ(z) > 0`,
`σ(z) ≠ 0` and `x_L(z)` depend measurably on `z`. Then the average of the lognormal equilibria
`f^∞_z` over `ρ` is a probability density on `(0, ∞)`:
`∫_{(0, ∞)} ∫ f^∞_z(x) dρ(z) dx = 1`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2 (the random vector `z` with law `ρ`) and
Section 2.2. -/
theorem integral_integral_lognormalEquilibrium {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z)
    [IsProbabilityMeasure ρ] {μ σ xL : Z → ℝ} (hμm : Measurable μ) (hσm : Measurable σ)
    (hxLm : Measurable xL) (hμ : ∀ z, 0 < μ z) (hσ : ∀ z, σ z ≠ 0) :
    ∫ x in Ioi 0, ∫ z, lognormalEquilibrium (μ z) (σ z) (xL z) x ∂ρ = 1 := by
  refine integral_Ioi_integral_eq_one ρ _ ?_ (fun z x => lognormalEquilibrium_nonneg _ _ _ x)
    (fun z => integral_lognormalEquilibrium (xL z) (hμ z) (hσ z))
  unfold Function.uncurry lognormalEquilibrium
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (by fun_prop)
    measurable_const

/-- **Average of the von Bertalanffy equilibria over the clinical parameters.** Let the clinical
parameters `z` have a probability law `ρ` on a measurable space `Z`, and let `μ(z) > 0`,
`σ(z) ≠ 0`, `x_L(z) > 0` and `δ(z) < 0` depend measurably on `z`. Then the average of the
Amoroso equilibria `f^∞_z` over `ρ` is a probability density on `(0, ∞)`:
`∫_{(0, ∞)} ∫ f^∞_z(x) dρ(z) dx = 1`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2 (the random vector `z` with law `ρ`) and
Section 2.2. -/
theorem integral_integral_amorosoEquilibrium {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z)
    [IsProbabilityMeasure ρ] {μ σ xL δ : Z → ℝ} (hμm : Measurable μ) (hσm : Measurable σ)
    (hxLm : Measurable xL) (hδm : Measurable δ) (hμ : ∀ z, 0 < μ z) (hσ : ∀ z, σ z ≠ 0)
    (hxL : ∀ z, 0 < xL z) (hδ : ∀ z, δ z < 0) :
    ∫ x in Ioi 0, ∫ z, amorosoEquilibrium (μ z) (σ z) (xL z) (δ z) x ∂ρ = 1 := by
  refine integral_Ioi_integral_eq_one ρ _ ?_
    (fun z x => amorosoEquilibrium_nonneg (hμ z) (hσ z) (hxL z) (hδ z) x)
    (fun z => integral_amorosoEquilibrium (hμ z) (hσ z) (hxL z) (hδ z))
  have hG : Measurable fun z => Gamma (amorosoShape (μ z) (σ z) (δ z) / |δ z|) :=
    measurable_gamma_comp (by unfold amorosoShape; fun_prop) fun z =>
      div_pos (lt_trans one_pos (one_lt_amorosoShape (hμ z) (hσ z) (hδ z).ne))
        (abs_pos.mpr (hδ z).ne)
  have hk : Measurable fun z => amorosoShape (μ z) (σ z) (δ z) := by
    unfold amorosoShape; fun_prop
  have hθ : Measurable fun z => amorosoScale (μ z) (σ z) (xL z) (δ z) := by
    unfold amorosoScale; fun_prop
  unfold Function.uncurry amorosoEquilibrium
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  have hG' : Measurable fun p : Z × ℝ =>
      Gamma (amorosoShape (μ p.1) (σ p.1) (δ p.1) / |δ p.1|) := hG.comp measurable_fst
  have hk' : Measurable fun p : Z × ℝ => amorosoShape (μ p.1) (σ p.1) (δ p.1) :=
    hk.comp measurable_fst
  have hθ' : Measurable fun p : Z × ℝ => amorosoScale (μ p.1) (σ p.1) (xL p.1) (δ p.1) :=
    hθ.comp measurable_fst
  have hδ' : Measurable fun p : Z × ℝ => δ p.1 := hδm.comp measurable_fst
  fun_prop

/-! ### The quasi-invariant limit -/

/-- **Microscopic transition function.** For a transition size `ε`, a growth rate `μ`, a death
parameter `λ` (here `lam`, with `λ ∈ [0, 1)` in the source) and `δ ≠ 0`,
`Φ^ε_δ(y) = μ (1 - e^(ε (y ^ δ - 1) / δ)) / ((1 + λ) e^(ε (y ^ δ - 1) / δ) + 1 - λ)`; at `δ = 0`
Lean's division by zero gives a meaningless value.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.1, equation (2). -/
def microTransition (μ lam δ ε y : ℝ) : ℝ :=
  μ * (1 - exp (ε * (y ^ δ - 1) / δ)) / ((1 + lam) * exp (ε * (y ^ δ - 1) / δ) + 1 - lam)

/-- **Small transitions follow the growth law.** For `δ ≠ 0` and all `μ`, `λ` and `y`,
`Φ^ε_δ(y) / ε → Φ_δ(y) = (μ / (2 δ)) (1 - y ^ δ)` as `ε → 0⁺` (`microTransition`,
`transition`).

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.1, equation (2) and the limit after it. -/
theorem tendsto_microTransition_div (μ lam : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (y : ℝ) :
    Tendsto (fun ε => microTransition μ lam δ ε y / ε) (𝓝[>] 0) (𝓝 (transition μ δ y)) := by
  set a := (y ^ δ - 1) / δ with ha
  have hd : HasDerivAt (fun ε : ℝ => exp (ε * a)) a 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).mul_const a).exp
    simpa using this
  have hs : Tendsto (fun ε : ℝ => (exp (ε * a) - 1) / ε) (𝓝[>] 0) (𝓝 a) := by
    refine (hd.tendsto_slope_zero.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)).congr'
      (Eventually.of_forall fun ε => ?_)
    simp only [zero_add, zero_mul, exp_zero, smul_eq_mul]
    rw [inv_mul_eq_div]
  have hden : Tendsto (fun ε : ℝ => (1 + lam) * exp (ε * a) + 1 - lam) (𝓝[>] 0) (𝓝 2) := by
    have : Continuous fun ε : ℝ => (1 + lam) * exp (ε * a) + 1 - lam := by fun_prop
    have h := this.tendsto 0
    simp only [zero_mul, exp_zero, mul_one] at h
    rw [show (1 + lam + 1 - lam : ℝ) = 2 by ring] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hlim := ((hs.const_mul (-μ)).div hden two_ne_zero)
  have heq : transition μ δ y = -μ * a / 2 := by
    simp only [transition, hδ, ↓reduceIte, ha]
    field_simp
    ring
  rw [heq]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : ε ≠ 0 := ne_of_gt hε
  simp only [microTransition, Pi.div_apply]
  rw [show ε * (y ^ δ - 1) / δ = ε * a by rw [ha]; ring]
  field_simp
  ring

/-- **Expected change of a test function in one transition.** For a transition function `Φε`
(at a fixed transition size), the law `ν` of the noise `η`, a carrying volume `x_L` and a test
function `φ`,
`⟨φ(x') - φ(x)⟩ = ∫ (φ(x + Φε(x / x_L) x + x η) - φ(x)) dν(η)`. The source writes its kinetic
equation in the weak form `d/dt ∫ φ f = ∫ ⟨φ(x') - φ(x)⟩ f(x) dx`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2, equations (1) and (8). -/
def collisionIncrement (Φε : ℝ → ℝ) (ν : Measure ℝ) (xL : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ η, (φ (x + Φε (x / xL) * x + x * η) - φ x) ∂ν

/-- **Weak form of the Fokker–Planck operator.** `Φ_δ(x / x_L) x φ'(x) + (σ² / 2) x² φ''(x)`,
with `Φ_δ = transition μ δ`: the source writes its Fokker–Planck equation in the weak form
`d/dτ ∫ φ f = ∫ (Φ_δ(x / x_L) x φ'(x) + (σ² / 2) x² φ''(x)) f(x) dx`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, the weak equation before equation (10).
-/
def fokkerPlanckGenerator (μ σ xL δ : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  transition μ δ (x / xL) * x * deriv φ x + σ ^ 2 / 2 * x ^ 2 * deriv (deriv φ) x

private lemma abs_taylor_two_le {φ : ℝ → ℝ} {K : NNReal} (hφ : Differentiable ℝ φ)
    (hφ' : Differentiable ℝ (deriv φ)) (hK : LipschitzWith K (deriv (deriv φ))) (x h : ℝ) :
    |φ (x + h) - φ x - deriv φ x * h - deriv (deriv φ) x * h ^ 2 / 2| ≤ K * |h| ^ 3 := by
  set r : ℝ → ℝ := fun t => φ (x + t) - φ x - deriv φ x * t - deriv (deriv φ) x * t ^ 2 / 2
    with hr
  set r' : ℝ → ℝ := fun t => deriv φ (x + t) - deriv φ x - deriv (deriv φ) x * t with hr'
  have hrd : ∀ t, HasDerivAt r (r' t) t := fun t => by
    have h1 : HasDerivAt (fun t => φ (x + t)) (deriv φ (x + t)) t :=
      ((hφ (x + t)).hasDerivAt).comp_const_add x t
    have h2 := ((h1.sub_const (φ x)).sub ((hasDerivAt_id' t).const_mul (deriv φ x))).sub
      (((hasDerivAt_pow 2 t).const_mul (deriv (deriv φ) x)).div_const 2)
    refine h2.congr_deriv ?_
    simp only [hr']
    push_cast
    ring
  have hr'd : ∀ t, HasDerivAt r' (deriv (deriv φ) (x + t) - deriv (deriv φ) x) t := fun t => by
    have h1 : HasDerivAt (fun t => deriv φ (x + t)) (deriv (deriv φ) (x + t)) t :=
      ((hφ' (x + t)).hasDerivAt).comp_const_add x t
    refine ((h1.sub_const (deriv φ x)).sub ((hasDerivAt_id' t).const_mul _)).congr_deriv ?_
    ring
  set s := Metric.closedBall (0 : ℝ) |h| with hs
  have hconv : Convex ℝ s := convex_closedBall 0 |h|
  have h0 : (0 : ℝ) ∈ s := Metric.mem_closedBall_self (abs_nonneg h)
  have hmem : ∀ t ∈ s, |t| ≤ |h| := fun t ht => by
    simpa [hs, Metric.mem_closedBall, dist_zero_right] using ht
  -- `|r'(t)| ≤ K h²` on the ball.
  have hb' : ∀ t ∈ s, |r' t| ≤ K * |h| ^ 2 := fun t ht => by
    have := hconv.norm_image_sub_le_of_norm_deriv_le (f := r') (C := K * |h|)
      (fun u _ => (hr'd u).differentiableAt) (fun u hu => by
        rw [(hr'd u).deriv, Real.norm_eq_abs]
        have hl := hK.dist_le_mul (x + u) x
        rw [Real.dist_eq, Real.dist_eq, show x + u - x = u by ring] at hl
        exact hl.trans (mul_le_mul_of_nonneg_left (hmem u hu) K.2)) h0 ht
    simp only [hr', add_zero, sub_self, mul_zero, sub_zero, Real.norm_eq_abs] at this
    calc |r' t| ≤ K * |h| * |t| := by simpa [hr'] using this
      _ ≤ K * |h| * |h| := mul_le_mul_of_nonneg_left (hmem t ht) (by positivity)
      _ = K * |h| ^ 2 := by ring
  have hb := hconv.norm_image_sub_le_of_norm_deriv_le (f := r) (C := K * |h| ^ 2)
    (fun u _ => (hrd u).differentiableAt) (fun u hu => by
      rw [(hrd u).deriv, Real.norm_eq_abs]; exact hb' u hu) h0
    (by rw [hs, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])
  simp only [hr, add_zero, sub_self, mul_zero, zero_pow two_ne_zero, zero_div, sub_zero,
    Real.norm_eq_abs] at hb
  calc _ ≤ K * |h| ^ 2 * |h| := hb
    _ = K * |h| ^ 3 := by ring

private lemma abs_le_one_add_abs_pow_three (η : ℝ) : |η| ≤ 1 + |η| ^ 3 := by
  have ha := abs_nonneg η
  nlinarith [mul_nonneg (sq_nonneg (|η| - 1)) (by linarith : 0 ≤ |η| + 2)]

private lemma sq_le_one_add_abs_pow_three (η : ℝ) : η ^ 2 ≤ 1 + |η| ^ 3 := by
  have ha := abs_nonneg η
  rw [← sq_abs]
  nlinarith [mul_nonneg (sq_nonneg (|η| - 1)) (by linarith : 0 ≤ |η| + 1)]

private lemma abs_add_pow_three_le (a b : ℝ) : |a + b| ^ 3 ≤ 4 * (|a| ^ 3 + |b| ^ 3) := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  calc |a + b| ^ 3 ≤ (|a| + |b|) ^ 3 := by gcongr; exact abs_add_le a b
    _ ≤ 4 * (|a| ^ 3 + |b| ^ 3) := by
      nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (|a| - |b|))]

private lemma collisionIncrement_eq {Φε : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {xL : ℝ} {φ : ℝ → ℝ} {K : NNReal} (hφ : Differentiable ℝ φ)
    (hφ' : Differentiable ℝ (deriv φ)) (hK : LipschitzWith K (deriv (deriv φ)))
    (h3 : Integrable (fun η => |η| ^ 3) ν) (hmean : ∫ η, η ∂ν = 0) (x : ℝ) :
    ∃ R, |R| ≤ 4 * K * |x| ^ 3 * (|Φε (x / xL)| ^ 3 + ∫ η, |η| ^ 3 ∂ν) ∧
      collisionIncrement Φε ν xL φ x = deriv φ x * x * Φε (x / xL) +
        deriv (deriv φ) x / 2 * x ^ 2 * (Φε (x / xL) ^ 2 + ∫ η, η ^ 2 ∂ν) + R := by
  set c := Φε (x / xL) with hc
  set A := deriv φ x with hA
  set B := deriv (deriv φ) x with hB
  set Rf : ℝ → ℝ := fun η =>
    φ (x + c * x + x * η) - φ x - A * (x * (c + η)) - B * (x * (c + η)) ^ 2 / 2 with hRf
  have hcont : Continuous Rf := by
    have := hφ.continuous
    simp only [hRf]
    fun_prop
  have i1 : Integrable (fun η : ℝ => η) ν :=
    Integrable.mono' ((integrable_const 1).add h3) continuous_id.aestronglyMeasurable
      (ae_of_all _ fun η => by
        simp only [Real.norm_eq_abs, Pi.add_apply]; exact abs_le_one_add_abs_pow_three η)
  have i2 : Integrable (fun η : ℝ => η ^ 2) ν :=
    Integrable.mono' ((integrable_const 1).add h3) (continuous_pow 2).aestronglyMeasurable
      (ae_of_all _ fun η => by
        simp only [Real.norm_eq_abs, Pi.add_apply, abs_pow, sq_abs]
        exact sq_le_one_add_abs_pow_three η)
  have hbound : ∀ η, |Rf η| ≤ 4 * K * |x| ^ 3 * (|c| ^ 3 + |η| ^ 3) := fun η => by
    have ht := abs_taylor_two_le hφ hφ' hK x (x * (c + η))
    rw [show x + x * (c + η) = x + c * x + x * η by ring] at ht
    calc |Rf η| ≤ K * |x * (c + η)| ^ 3 := ht
      _ = K * |x| ^ 3 * |c + η| ^ 3 := by rw [abs_mul, mul_pow]; ring
      _ ≤ K * |x| ^ 3 * (4 * (|c| ^ 3 + |η| ^ 3)) := by
          gcongr; exact abs_add_pow_three_le c η
      _ = 4 * K * |x| ^ 3 * (|c| ^ 3 + |η| ^ 3) := by ring
  have ib : Integrable (fun η => 4 * K * |x| ^ 3 * (|c| ^ 3 + |η| ^ 3)) ν :=
    ((integrable_const _).add h3).const_mul _
  have iR : Integrable Rf ν :=
    Integrable.mono' ib hcont.aestronglyMeasurable (ae_of_all _ fun η => by
      rw [Real.norm_eq_abs]; exact hbound η)
  refine ⟨∫ η, Rf η ∂ν, ?_, ?_⟩
  · calc |∫ η, Rf η ∂ν| ≤ ∫ η, |Rf η| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ η, 4 * K * |x| ^ 3 * (|c| ^ 3 + |η| ^ 3) ∂ν :=
          integral_mono iR.abs ib hbound
      _ = 4 * K * |x| ^ 3 * (|c| ^ 3 + ∫ η, |η| ^ 3 ∂ν) := by
          rw [integral_const_mul, integral_add (integrable_const _) h3, integral_const]
          simp
  · have hpt : (fun η => φ (x + c * x + x * η) - φ x) = fun η =>
        ((A * x * c + B / 2 * x ^ 2 * c ^ 2) + (A * x + B * x ^ 2 * c) * η) +
          B / 2 * x ^ 2 * η ^ 2 + Rf η := by
      funext η
      simp only [hRf]
      ring
    rw [collisionIncrement, ← hc, hpt,
      integral_add (((integrable_const _).fun_add (i1.const_mul _)).fun_add (i2.const_mul _)) iR,
      integral_add ((integrable_const _).fun_add (i1.const_mul _)) (i2.const_mul _),
      integral_add (integrable_const _) (i1.const_mul _), integral_const, integral_const_mul,
      integral_const_mul, hmean]
    have hone : ν.real univ = 1 := by simp
    rw [hone, one_smul]
    ring

/-- **Quasi-invariant limit of one transition.** Let `φ` be differentiable with differentiable
`φ'` and `K`-Lipschitz `φ''`. For every transition size `ε > 0` let `ν_ε` be a probability law
of the noise with `∫ |η|³ dν_ε < ∞`, mean `0` and variance `∫ η² dν_ε = ε σ²`, and assume
`(∫ |η|³ dν_ε) / ε → 0` and `Φε(ε, x / x_L) / ε → Φ_δ(x / x_L)` as `ε → 0⁺`. Then
`⟨φ(x') - φ(x)⟩ / ε → Φ_δ(x / x_L) x φ'(x) + (σ² / 2) x² φ''(x)` as `ε → 0⁺`
(`collisionIncrement`, `fokkerPlanckGenerator`).

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, equation (9) and the limit that follows
it. -/
theorem tendsto_collisionIncrement_div {μ σ xL δ x : ℝ} {Φε : ℝ → ℝ → ℝ}
    {ν : ℝ → Measure ℝ} [∀ ε, IsProbabilityMeasure (ν ε)] {φ : ℝ → ℝ} {K : NNReal}
    (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ))
    (hK : LipschitzWith K (deriv (deriv φ)))
    (h3 : ∀ ε, 0 < ε → Integrable (fun η => |η| ^ 3) (ν ε))
    (hmean : ∀ ε, 0 < ε → ∫ η, η ∂(ν ε) = 0)
    (hvar : ∀ ε, 0 < ε → ∫ η, η ^ 2 ∂(ν ε) = ε * σ ^ 2)
    (hthird : Tendsto (fun ε => (∫ η, |η| ^ 3 ∂(ν ε)) / ε) (𝓝[>] 0) (𝓝 0))
    (hΦ : Tendsto (fun ε => Φε ε (x / xL) / ε) (𝓝[>] 0) (𝓝 (transition μ δ (x / xL)))) :
    Tendsto (fun ε => collisionIncrement (Φε ε) (ν ε) xL φ x / ε) (𝓝[>] 0)
      (𝓝 (fokkerPlanckGenerator μ σ xL δ φ x)) := by
  set A := deriv φ x
  set B := deriv (deriv φ) x
  set Φ := transition μ δ (x / xL)
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  -- The remainder bound tends to zero.
  have hrem : Tendsto (fun ε => 4 * K * |x| ^ 3 *
      (ε ^ 2 * |Φε ε (x / xL) / ε| ^ 3 + (∫ η, |η| ^ 3 ∂(ν ε)) / ε)) (𝓝[>] 0) (𝓝 0) := by
    have := ((hε.pow 2).mul (hΦ.abs.pow 3)).add hthird
    simpa using this.const_mul (4 * K * |x| ^ 3)
  have hmain : Tendsto (fun ε => A * x * (Φε ε (x / xL) / ε) +
      B / 2 * x ^ 2 * (ε * (Φε ε (x / xL) / ε) ^ 2 + σ ^ 2)) (𝓝[>] 0)
      (𝓝 (A * x * Φ + B / 2 * x ^ 2 * (0 * Φ ^ 2 + σ ^ 2))) :=
    (hΦ.const_mul _).add (((hε.mul (hΦ.pow 2)).add tendsto_const_nhds).const_mul _)
  have hgoal : fokkerPlanckGenerator μ σ xL δ φ x =
      A * x * Φ + B / 2 * x ^ 2 * (0 * Φ ^ 2 + σ ^ 2) + 0 := by
    simp only [fokkerPlanckGenerator]
    ring
  rw [hgoal]
  -- Write each quotient as the main part plus a remainder that the bound controls.
  have hdecomp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ R, |R| ≤ 4 * K * |x| ^ 3 *
      (ε ^ 2 * |Φε ε (x / xL) / ε| ^ 3 + (∫ η, |η| ^ 3 ∂(ν ε)) / ε) ∧
      collisionIncrement (Φε ε) (ν ε) xL φ x / ε = A * x * (Φε ε (x / xL) / ε) +
        B / 2 * x ^ 2 * (ε * (Φε ε (x / xL) / ε) ^ 2 + σ ^ 2) + R := by
    filter_upwards [self_mem_nhdsWithin] with ε hε0
    have hε0 : 0 < ε := hε0
    obtain ⟨R, hR, hEq⟩ := collisionIncrement_eq (Φε := Φε ε) (ν := ν ε) (xL := xL) hφ hφ' hK
      (h3 ε hε0) (hmean ε hε0) x
    refine ⟨R / ε, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hε0, div_le_iff₀ hε0]
      calc |R| ≤ 4 * K * |x| ^ 3 * (|Φε ε (x / xL)| ^ 3 + ∫ η, |η| ^ 3 ∂(ν ε)) := hR
        _ = 4 * K * |x| ^ 3 *
            (ε ^ 2 * |Φε ε (x / xL) / ε| ^ 3 + (∫ η, |η| ^ 3 ∂(ν ε)) / ε) * ε := by
          rw [abs_div, abs_of_pos hε0]
          field_simp
    · rw [hEq, hvar ε hε0]
      field_simp
      ring
  have hR : Tendsto (fun ε => collisionIncrement (Φε ε) (ν ε) xL φ x / ε -
      (A * x * (Φε ε (x / xL) / ε) + B / 2 * x ^ 2 * (ε * (Φε ε (x / xL) / ε) ^ 2 + σ ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hrem
    filter_upwards [hdecomp] with ε hεR
    obtain ⟨R, hRb, hReq⟩ := hεR
    rw [hReq, Real.norm_eq_abs, add_sub_cancel_left]
    exact hRb
  exact (hmain.add hR).congr' (Eventually.of_forall fun ε => by ring)

/-- **Quasi-invariant limit of the kinetic equation.** Let `φ` be differentiable with
differentiable `φ'`, `|φ'| ≤ M₁`, `|φ''| ≤ M₂` and `K`-Lipschitz `φ''`. For every transition
size `ε > 0` let `ν_ε` be a probability law of the noise with `∫ |η|³ dν_ε < ∞`, mean `0` and
variance `ε σ²`, assume `(∫ |η|³ dν_ε) / ε → 0` as `ε → 0⁺`, and let the transition
functions `Φε(ε, ·)` be measurable with `|Φε(ε, x / x_L)| ≤ ε g(x)` for `x > 0` and
`Φε(ε, x / x_L) / ε → Φ_δ(x / x_L)` for every `x > 0`. Let `f` be measurable, `f ≥ 0` on
`(0, ∞)`, with `(x g(x) + x² g(x)² + x³ g(x)³ + x² + x³) f(x)` integrable on `(0, ∞)`. Then, in the
time scale `τ = ε t`, the right-hand side of the weak kinetic equation converges to that of the weak
Fokker–Planck equation: `(1 / ε) ∫_{(0, ∞)} ⟨φ(x') - φ(x)⟩ f(x) dx → ∫_{(0, ∞)} (L φ)(x) f(x) dx` as
`ε → 0⁺`, where `(L φ)(x) = Φ_δ(x / x_L) x φ'(x) + (σ² / 2) x² φ''(x)`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, equations (8) to (11). -/
theorem tendsto_integral_collisionIncrement_div {μ σ xL δ M₁ M₂ : ℝ} {Φε : ℝ → ℝ → ℝ}
    {ν : ℝ → Measure ℝ} [∀ ε, IsProbabilityMeasure (ν ε)] {φ f g : ℝ → ℝ} {K : NNReal}
    (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ))
    (hK : LipschitzWith K (deriv (deriv φ))) (hM₁ : ∀ x, |deriv φ x| ≤ M₁)
    (hM₂ : ∀ x, |deriv (deriv φ) x| ≤ M₂)
    (h3 : ∀ ε, 0 < ε → Integrable (fun η => |η| ^ 3) (ν ε))
    (hmean : ∀ ε, 0 < ε → ∫ η, η ∂(ν ε) = 0)
    (hvar : ∀ ε, 0 < ε → ∫ η, η ^ 2 ∂(ν ε) = ε * σ ^ 2)
    (hthird : Tendsto (fun ε => (∫ η, |η| ^ 3 ∂(ν ε)) / ε) (𝓝[>] 0) (𝓝 0))
    (hΦ : ∀ x, 0 < x →
      Tendsto (fun ε => Φε ε (x / xL) / ε) (𝓝[>] 0) (𝓝 (transition μ δ (x / xL))))
    (hΦm : ∀ ε, 0 < ε → Measurable (Φε ε))
    (hΦb : ∀ ε, 0 < ε → ∀ x, 0 < x → |Φε ε (x / xL)| ≤ ε * g x)
    (hfm : Measurable f) (hf0 : ∀ x, 0 < x → 0 ≤ f x)
    (hi : IntegrableOn
      (fun x => (x * g x + x ^ 2 * g x ^ 2 + x ^ 3 * g x ^ 3 + x ^ 2 + x ^ 3) * f x) (Ioi 0)) :
    Tendsto (fun ε => ∫ x in Ioi 0, collisionIncrement (Φε ε) (ν ε) xL φ x / ε * f x)
      (𝓝[>] 0) (𝓝 (∫ x in Ioi 0, fokkerPlanckGenerator μ σ xL δ φ x * f x)) := by
  set C := M₁ + M₂ * (1 + σ ^ 2) + 4 * K with hC
  have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  have hM₂0 : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have hg0 : ∀ x, 0 < x → 0 ≤ g x := fun x hx => by
    have := (abs_nonneg _).trans (hΦb 1 one_pos x hx)
    linarith
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => C * ((x * g x + x ^ 2 * g x ^ 2 + x ^ 3 * g x ^ 3 + x ^ 2 + x ^ 3) * f x))
    ?_ ?_ (hi.const_mul C) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    have hm := hΦm ε hε
    have hc := hφ.continuous.measurable
    have hS : StronglyMeasurable (fun x => collisionIncrement (Φε ε) (ν ε) xL φ x) :=
      StronglyMeasurable.integral_prod_right (ν := ν ε)
        (f := fun x η => φ (x + Φε ε (x / xL) * x + x * η) - φ x)
        (Measurable.sub (hc.comp (by fun_prop)) (hc.comp measurable_fst)).stronglyMeasurable
    exact ((hS.measurable.div_const ε).mul hfm).aestronglyMeasurable
  · have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ η, |η| ^ 3 ∂(ν ε)) / ε ≤ 1 :=
      hthird.eventually (Iic_mem_nhds one_pos)
    have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 :=
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)) (Iic_mem_nhds one_pos)
    filter_upwards [self_mem_nhdsWithin, hev1, hev2] with ε hε h1 h2
    have hε : 0 < ε := hε
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx : 0 < x := hx
    obtain ⟨R, hR, hEq⟩ := collisionIncrement_eq (Φε := Φε ε) (ν := ν ε) (xL := xL) hφ hφ' hK
      (h3 ε hε) (hmean ε hε) x
    set c := Φε ε (x / xL) with hc
    have hcb : |c| ≤ ε * g x := hΦb ε hε x hx
    have hgx := hg0 x hx
    have hfx := hf0 x hx
    have hxa : |x| = x := abs_of_pos hx
    rw [hEq, hvar ε hε, Real.norm_eq_abs, abs_mul, abs_of_nonneg hfx]
    have hc3 : |c| ^ 3 ≤ ε * g x ^ 3 := by
      calc |c| ^ 3 ≤ (ε * g x) ^ 3 := by gcongr
        _ = ε ^ 3 * g x ^ 3 := by ring
        _ ≤ ε * g x ^ 3 := by
          gcongr
          calc ε ^ 3 = ε * ε ^ 2 := by ring
            _ ≤ ε * 1 := by gcongr; nlinarith
            _ = ε := mul_one ε
    have hc2 : c ^ 2 ≤ ε * g x ^ 2 := by
      rw [← sq_abs]
      calc |c| ^ 2 ≤ (ε * g x) ^ 2 := by gcongr
        _ = ε * (ε * g x ^ 2) := by ring
        _ ≤ ε * (1 * g x ^ 2) := by gcongr
        _ = ε * g x ^ 2 := by ring
    have hR' : |R| ≤ ε * (4 * K * x ^ 3 * (g x ^ 3 + 1)) := by
      have h3' : (∫ η, |η| ^ 3 ∂(ν ε)) ≤ ε := by rwa [div_le_iff₀ hε, one_mul] at h1
      calc |R| ≤ 4 * K * |x| ^ 3 * (|c| ^ 3 + ∫ η, |η| ^ 3 ∂(ν ε)) := hR
        _ ≤ 4 * K * x ^ 3 * (ε * g x ^ 3 + ε) := by rw [hxa]; gcongr
        _ = ε * (4 * K * x ^ 3 * (g x ^ 3 + 1)) := by ring
    have hmain : |deriv φ x * x * c + deriv (deriv φ) x / 2 * x ^ 2 * (c ^ 2 + ε * σ ^ 2) + R| ≤
        ε * (M₁ * (x * g x) + M₂ / 2 * (x ^ 2 * (g x ^ 2 + σ ^ 2)) +
          4 * K * (x ^ 3 * (g x ^ 3 + 1))) := by
      have e1 : |deriv φ x * x * c| ≤ ε * (M₁ * (x * g x)) := by
        rw [abs_mul, abs_mul, hxa]
        calc |deriv φ x| * x * |c| ≤ M₁ * x * (ε * g x) := by gcongr; exact hM₁ x
          _ = ε * (M₁ * (x * g x)) := by ring
      have e2 : |deriv (deriv φ) x / 2 * x ^ 2 * (c ^ 2 + ε * σ ^ 2)| ≤
          ε * (M₂ / 2 * (x ^ 2 * (g x ^ 2 + σ ^ 2))) := by
        rw [abs_mul, abs_mul, abs_div, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ c ^ 2 + ε * σ ^ 2)]
        calc |deriv (deriv φ) x| / 2 * x ^ 2 * (c ^ 2 + ε * σ ^ 2)
            ≤ M₂ / 2 * x ^ 2 * (ε * g x ^ 2 + ε * σ ^ 2) := by gcongr; exact hM₂ x
          _ = ε * (M₂ / 2 * (x ^ 2 * (g x ^ 2 + σ ^ 2))) := by ring
      calc _ ≤ |deriv φ x * x * c| + |deriv (deriv φ) x / 2 * x ^ 2 * (c ^ 2 + ε * σ ^ 2)| +
            |R| := abs_add_three _ _ _
        _ ≤ _ := by linarith
    rw [abs_div, abs_of_pos hε]
    have hK0 : (0 : ℝ) ≤ K := K.2
    calc |deriv φ x * x * c + deriv (deriv φ) x / 2 * x ^ 2 * (c ^ 2 + ε * σ ^ 2) + R| / ε * f x
        ≤ (M₁ * (x * g x) + M₂ / 2 * (x ^ 2 * (g x ^ 2 + σ ^ 2)) +
          4 * K * (x ^ 3 * (g x ^ 3 + 1))) * f x := by
          gcongr
          rw [div_le_iff₀ hε]
          linarith
      _ ≤ (C * (x * g x + x ^ 2 * g x ^ 2 + x ^ 3 * g x ^ 3 + x ^ 2 + x ^ 3)) * f x := by
          refine mul_le_mul_of_nonneg_right ?_ hfx
          have hxg : 0 ≤ x * g x := mul_nonneg hx.le hgx
          have hx2 : 0 ≤ x ^ 2 * g x ^ 2 := by positivity
          have hx3 : 0 ≤ x ^ 3 * g x ^ 3 := by positivity
          have hx2' : 0 ≤ x ^ 2 := by positivity
          have hx3' : 0 ≤ x ^ 3 := by positivity
          have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
          have hB : 0 ≤ x * g x + x ^ 2 * g x ^ 2 + x ^ 3 * g x ^ 3 + x ^ 2 + x ^ 3 := by
            positivity
          rw [hC]
          nlinarith [mul_nonneg hM₁0 hx2, mul_nonneg hM₁0 hx3, mul_nonneg hM₁0 hx2',
            mul_nonneg hM₁0 hx3', mul_nonneg hM₂0 hxg, mul_nonneg hM₂0 hx3,
            mul_nonneg hM₂0 hx3', mul_nonneg hM₂0 hx2, mul_nonneg hM₂0 hx2',
            mul_nonneg hK0 hxg, mul_nonneg hK0 hx2, mul_nonneg hK0 hx2',
            mul_nonneg (mul_nonneg hM₂0 hσ2) hxg, mul_nonneg (mul_nonneg hM₂0 hσ2) hx2,
            mul_nonneg (mul_nonneg hM₂0 hσ2) hx3, mul_nonneg (mul_nonneg hM₂0 hσ2) hx3',
            mul_nonneg (mul_nonneg hM₂0 hσ2) hx2']
      _ = C * ((x * g x + x ^ 2 * g x ^ 2 + x ^ 3 * g x ^ 3 + x ^ 2 + x ^ 3) * f x) := by ring
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    exact (tendsto_collisionIncrement_div hφ hφ' hK h3 hmean hvar hthird
      (hΦ x hx)).mul_const (f x)

/-! ### Stability of the stochastic Galerkin system -/

/-- **Energy of the stochastic Galerkin coefficients.** For coefficients
`f̂_k(τ, x)`, `k = 0, …, M`, the squared `L²` norm
`‖f̂(τ)‖² = ∑_{k = 0}^M ∫_{(0, ∞)} f̂_k(τ, x)² dx`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 5.1, the norm before Theorem 5.1. -/
def galerkinEnergy {M : ℕ} (f : Fin (M + 1) → ℝ → ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∑ k, ∫ x in Ioi 0, f k τ x ^ 2

/-- **L² stability of the stochastic Galerkin system.** Let `f̂_k(τ, x)`, `k = 0, …, M`, solve
`∂_τ f̂_k = ∂_x [∑_h A_kh(x) f̂_h + D(x) ∂_x f̂_k]` for `τ, x > 0`, where `A_kh = A_hk`,
`|∂_x A_kh| ≤ C_A` and `D ≥ 0` on `(0, ∞)`. Assume this regularity: `f̂_k(τ, ·)` and the flux
`∑_h A_kh f̂_h + D ∂_x f̂_k` are differentiable on `(0, ∞)`; the energy `‖f̂(τ)‖²`
(`galerkinEnergy`) is continuous at `τ = 0` from the right and has derivative
`∑_k ∫_{(0, ∞)} 2 f̂_k ∂_τ f̂_k dx` for `τ > 0`; `f̂_k²`, `f̂_k ∂_τ f̂_k`,
`∂_x f̂_k A_kh f̂_h` and `D (∂_x f̂_k)²` are integrable on `(0, ∞)`; and `f̂_k` times the flux and
`A_kh f̂_k f̂_h` tend to `0` as `x → 0⁺` and as `x → ∞`. Then
`‖f̂(τ)‖² ≤ e^((M + 1) C_A τ) ‖f̂(0)‖²` for every `τ ≥ 0`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 5.1, equations (29) and (30) and Theorem 5.1.
-/
theorem galerkinEnergy_le {M : ℕ} {CA : ℝ} {A A' : Fin (M + 1) → Fin (M + 1) → ℝ → ℝ}
    {D : ℝ → ℝ} {f fx G' : Fin (M + 1) → ℝ → ℝ → ℝ}
    (hsymm : ∀ k h x, A k h x = A h k x)
    (hA' : ∀ k h x, 0 < x → HasDerivAt (A k h) (A' k h x) x)
    (hCA : ∀ k h x, 0 < x → |A' k h x| ≤ CA)
    (hD : ∀ x, 0 < x → 0 ≤ D x)
    (hfx : ∀ k τ x, 0 < τ → 0 < x → HasDerivAt (f k τ) (fx k τ x) x)
    (hG' : ∀ k τ x, 0 < τ → 0 < x →
      HasDerivAt (fun y => ∑ h, A k h y * f h τ y + D y * fx k τ y) (G' k τ x) x)
    (hsys : ∀ k τ x, 0 < τ → 0 < x → HasDerivAt (fun s => f k s x) (G' k τ x) τ)
    (hE : ∀ τ, 0 < τ → HasDerivAt (galerkinEnergy f)
      (∑ k, ∫ x in Ioi 0, 2 * f k τ x * deriv (fun s => f k s x) τ) τ)
    (hE0 : ContinuousWithinAt (galerkinEnergy f) (Ici 0) 0)
    (hf2 : ∀ k τ, 0 < τ → IntegrableOn (fun x => f k τ x ^ 2) (Ioi 0))
    (hfG' : ∀ k τ, 0 < τ → IntegrableOn (fun x => f k τ x * G' k τ x) (Ioi 0))
    (hfxA : ∀ k h τ, 0 < τ →
      IntegrableOn (fun x => fx k τ x * (A k h x * f h τ x)) (Ioi 0))
    (hfxD : ∀ k τ, 0 < τ → IntegrableOn (fun x => fx k τ x * (D x * fx k τ x)) (Ioi 0))
    (hb0 : ∀ k τ, 0 < τ → Tendsto
      (fun x => f k τ x * (∑ h, A k h x * f h τ x + D x * fx k τ x)) (𝓝[>] 0) (𝓝 0))
    (hbinf : ∀ k τ, 0 < τ → Tendsto
      (fun x => f k τ x * (∑ h, A k h x * f h τ x + D x * fx k τ x)) atTop (𝓝 0))
    (hc0 : ∀ k h τ, 0 < τ → Tendsto (fun x => A k h x * f k τ x * f h τ x) (𝓝[>] 0) (𝓝 0))
    (hcinf : ∀ k h τ, 0 < τ → Tendsto (fun x => A k h x * f k τ x * f h τ x) atTop (𝓝 0))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    galerkinEnergy f τ ≤ exp ((M + 1) * CA * τ) * galerkinEnergy f 0 := by
  have hCA0 : 0 ≤ CA := (abs_nonneg _).trans (hCA 0 0 1 one_pos)
  have hder : ∀ t, 0 < t → (∑ k, ∫ x in Ioi 0, 2 * f k t x * deriv (fun s => f k s x) t) ≤
      (M + 1) * CA * galerkinEnergy f t := by
    intro t ht
    have hmf : ∀ k, AEStronglyMeasurable (f k t) (volume.restrict (Ioi 0)) := fun k =>
      ContinuousOn.aestronglyMeasurable
        (fun x hx => (hfx k t x ht hx).continuousAt.continuousWithinAt) measurableSet_Ioi
    have hmA' : ∀ k h, AEStronglyMeasurable (A' k h) (volume.restrict (Ioi 0)) := fun k h =>
      (measurable_deriv (A k h)).aestronglyMeasurable.congr
        ((ae_restrict_iff' measurableSet_Ioi).mpr
          (Eventually.of_forall fun x hx => (hA' k h x hx).deriv))
    have hiA' : ∀ k h, IntegrableOn (fun x => A' k h x * f k t x * f h t x) (Ioi 0) := by
      intro k h
      refine Integrable.mono' (((hf2 k t ht).fun_add (hf2 h t ht)).const_mul CA)
        (((hmA' k h).mul (hmf k)).mul (hmf h)) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h2 : |f k t x| * |f h t x| ≤ f k t x ^ 2 + f h t x ^ 2 := by
        nlinarith [sq_nonneg (|f k t x| - |f h t x|), sq_abs (f k t x), sq_abs (f h t x),
          abs_nonneg (f k t x), abs_nonneg (f h t x)]
      calc |A' k h x| * |f k t x| * |f h t x| = |A' k h x| * (|f k t x| * |f h t x|) := by ring
        _ ≤ CA * (f k t x ^ 2 + f h t x ^ 2) := by
          gcongr
          · exact hCA k h x hx
    have hsplitfun : ∀ k, (fun x => fx k t x * (∑ h, A k h x * f h t x + D x * fx k t x)) =
        fun x => (∑ h, fx k t x * (A k h x * f h t x)) + fx k t x * (D x * fx k t x) := by
      intro k; funext x; rw [mul_add, Finset.mul_sum]
    have hfxG : ∀ k, IntegrableOn
        (fun x => fx k t x * (∑ h, A k h x * f h t x + D x * fx k t x)) (Ioi 0) := by
      intro k
      rw [hsplitfun k]
      exact (integrable_finsetSum _ fun h _ => hfxA k h t ht).fun_add (hfxD k t ht)
    -- Integration by parts in the transport and diffusion term.
    have hibp1 : ∀ k, ∫ x in Ioi 0, f k t x * G' k t x =
        -∫ x in Ioi 0, fx k t x * (∑ h, A k h x * f h t x + D x * fx k t x) := by
      intro k
      have h := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0) (u := f k t)
        (v := fun y => ∑ h, A k h y * f h t y + D y * fx k t y) (u' := fx k t) (v' := G' k t)
        (fun x hx => hfx k t x ht hx) (fun x hx => hG' k t x ht hx)
        (by rw [Pi.mul_def]; exact hfG' k t ht) (by rw [Pi.mul_def]; exact hfxG k)
        (by rw [Pi.mul_def]; exact hb0 k t ht) (by rw [Pi.mul_def]; exact hbinf k t ht)
      rw [h]
      ring
    have hsplit : ∀ k, ∫ x in Ioi 0, fx k t x * (∑ h, A k h x * f h t x + D x * fx k t x) =
        ∑ h, (∫ x in Ioi 0, fx k t x * (A k h x * f h t x)) +
          ∫ x in Ioi 0, fx k t x * (D x * fx k t x) := by
      intro k
      rw [hsplitfun k, integral_add (integrable_finsetSum _ fun h _ => hfxA k h t ht)
        (hfxD k t ht), integral_finsetSum _ fun h _ => hfxA k h t ht]
    -- Integration by parts in the symmetric transport term.
    have hibp2 : ∀ k h, (∫ x in Ioi 0, fx h t x * (A h k x * f k t x)) +
        ∫ x in Ioi 0, fx k t x * (A k h x * f h t x) =
          -∫ x in Ioi 0, A' k h x * f k t x * f h t x := by
      intro k h
      have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y => A k h y * f k t y)
          (A' k h x * f k t x + A k h x * fx k t x) x :=
        fun x hx => (hA' k h x hx).mul (hfx k t x ht hx)
      have i1 : IntegrableOn (fun x => A k h x * f k t x * fx h t x) (Ioi 0) := by
        refine (hfxA h k t ht).congr_fun (fun x _ => ?_) measurableSet_Ioi
        simp only
        rw [hsymm h k x]
        ring
      have i2 : IntegrableOn (fun x => (A' k h x * f k t x + A k h x * fx k t x) * f h t x)
          (Ioi 0) :=
        ((hiA' k h).fun_add (hfxA k h t ht)).congr_fun (fun x _ => by simp only; ring)
          measurableSet_Ioi
      have hI := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0)
        (u := fun y => A k h y * f k t y) (v := f h t)
        (u' := fun x => A' k h x * f k t x + A k h x * fx k t x) (v' := fx h t) hu
        (fun x hx => hfx h t x ht hx) (by rw [Pi.mul_def]; exact i1)
        (by rw [Pi.mul_def]; exact i2) (by rw [Pi.mul_def]; exact hc0 k h t ht)
        (by rw [Pi.mul_def]; exact hcinf k h t ht)
      have e1 : ∫ x in Ioi 0, fx h t x * (A h k x * f k t x) =
          ∫ x in Ioi 0, A k h x * f k t x * fx h t x :=
        setIntegral_congr_fun measurableSet_Ioi (fun x _ => by
          rw [hsymm h k x]; ring)
      have e2 : ∫ x in Ioi 0, (A' k h x * f k t x + A k h x * fx k t x) * f h t x =
          (∫ x in Ioi 0, A' k h x * f k t x * f h t x) +
            ∫ x in Ioi 0, fx k t x * (A k h x * f h t x) := by
        rw [← integral_add (hiA' k h) (hfxA k h t ht)]
        exact setIntegral_congr_fun measurableSet_Ioi (fun x _ => by ring)
      rw [e1, hI, e2]
      ring
    set T : Fin (M + 1) → Fin (M + 1) → ℝ := fun k h =>
      ∫ x in Ioi 0, fx k t x * (A k h x * f h t x) with hT
    set I : Fin (M + 1) → Fin (M + 1) → ℝ := fun k h =>
      ∫ x in Ioi 0, A' k h x * f k t x * f h t x with hI
    have hS : 2 * ∑ k, ∑ h, T k h = -∑ k, ∑ h, I k h := by
      have hsum : ∑ k, ∑ h, (T h k + T k h) = ∑ k, ∑ h, -I k h :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => hibp2 k h
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
      rw [Finset.sum_comm (f := fun k h => T h k)] at hsum
      linarith
    have hDnn : ∀ k, 0 ≤ ∫ x in Ioi 0, fx k t x * (D x * fx k t x) := fun k =>
      setIntegral_nonneg measurableSet_Ioi fun x hx => by
        have := hD x hx
        have : fx k t x * (D x * fx k t x) = D x * fx k t x ^ 2 := by ring
        rw [this]; positivity
    have hderE : (∑ k, ∫ x in Ioi 0, 2 * f k t x * deriv (fun s => f k s x) t) =
        ∑ k, 2 * ∫ x in Ioi 0, f k t x * G' k t x := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [(hsys k t x ht hx).deriv]
      ring
    have hCS : ∑ k, ∑ h, I k h ≤ (M + 1) * CA * galerkinEnergy f t := by
      have hl : ∑ k, ∑ h, I k h =
          ∫ x in Ioi 0, ∑ k, ∑ h, A' k h x * f k t x * f h t x := by
        rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun h _ => hiA' k h]
        exact Finset.sum_congr rfl fun k _ => (integral_finsetSum _ fun h _ => hiA' k h).symm
      have hr : (M + 1) * CA * galerkinEnergy f t =
          ∫ x in Ioi 0, (M + 1) * CA * ∑ k, f k t x ^ 2 := by
        rw [galerkinEnergy, integral_const_mul, integral_finsetSum _ fun k _ => hf2 k t ht]
      rw [hl, hr]
      refine setIntegral_mono_on
        (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun h _ => hiA' k h)
        ((integrable_finsetSum _ fun k _ => hf2 k t ht).const_mul _) measurableSet_Ioi
        fun x hx => ?_
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (M + 1))))
        (f := fun k => |f k t x|)
      simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcs
      push_cast at hcs
      calc ∑ k, ∑ h, A' k h x * f k t x * f h t x
          ≤ ∑ k, ∑ h, CA * (|f k t x| * |f h t x|) :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun h _ => by
              calc A' k h x * f k t x * f h t x ≤ |A' k h x * f k t x * f h t x| :=
                    le_abs_self _
                _ = |A' k h x| * (|f k t x| * |f h t x|) := by rw [abs_mul, abs_mul]; ring
                _ ≤ CA * (|f k t x| * |f h t x|) := by gcongr; exact hCA k h x hx
        _ = CA * (∑ k, |f k t x|) ^ 2 := by
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            simp_rw [Finset.mul_sum]
        _ ≤ CA * ((M + 1) * ∑ k, f k t x ^ 2) := by gcongr
        _ = (M + 1) * CA * ∑ k, f k t x ^ 2 := by ring
    rw [hderE]
    have hmainEq : ∑ k, 2 * ∫ x in Ioi 0, f k t x * G' k t x =
        -(2 * ∑ k, ∑ h, T k h) - 2 * ∑ k, ∫ x in Ioi 0, fx k t x * (D x * fx k t x) := by
      simp only [hibp1, hsplit, Finset.mul_sum, hT]
      simp only [mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib,
        Finset.mul_sum]
      ring
    have hDs := Finset.sum_nonneg fun k (_ : k ∈ (Finset.univ : Finset (Fin (M + 1)))) => hDnn k
    rw [hmainEq]
    linarith
  -- Gronwall's inequality.
  set c : ℝ := (M + 1) * CA with hc
  set g : ℝ → ℝ := fun s => exp (-(c * s)) * galerkinEnergy f s with hg
  have hEc : ContinuousOn (galerkinEnergy f) (Ici 0) := fun s hs => by
    rcases (show (0 : ℝ) ≤ s from hs).eq_or_lt with h | h
    · subst h; exact hE0
    · exact (hE s h).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul hEc
  have hgd : ∀ s, 0 < s → HasDerivAt g (exp (-(c * s)) * (-c) * galerkinEnergy f s +
      exp (-(c * s)) * ∑ k, ∫ x in Ioi 0, 2 * f k s x * deriv (fun r => f k r x) s) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => exp (-(c * s))) (exp (-(c * s)) * (-c)) s := by
      have := ((hasDerivAt_id' s).const_mul c).neg.exp
      simpa using this
    exact h1.mul (hE s hs)
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hgc ?_ ?_
    · rw [interior_Ici]
      exact fun s hs => (hgd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      rw [(hgd s hs).deriv]
      have := hder s hs
      have hpos := exp_pos (-(c * s))
      nlinarith
  have hle := hanti (Set.mem_Ici.mpr le_rfl) hτ hτ
  simp only [hg, mul_zero, neg_zero, exp_zero, one_mul] at hle
  have hpos := exp_pos (c * τ)
  calc galerkinEnergy f τ = exp (c * τ) * (exp (-(c * τ)) * galerkinEnergy f τ) := by
        rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    _ ≤ exp (c * τ) * galerkinEnergy f 0 := by gcongr

end

end Domains.Biology.CancerGenomics.KineticTumourGrowth
