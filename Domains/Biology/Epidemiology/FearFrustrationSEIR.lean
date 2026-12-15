/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.PlanarStability
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.RectangularInvariant
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import MathlibExt.Analysis.ODE.LocalExponentialStability
import MathlibExt.Analysis.ODE.PlanarCompetitive
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fear and frustration in the early-epidemic SEIR reduction

The fast-perception, early-outbreak reduction of the SEIR model with fear of infection and
frustration with social distancing of Johnston and Pell is the planar system `x' = F(x)` on
`x = (E, I)` with `F(E, I) = (β (1 − h(E)) I − κE, κE − γI)` and Hill fraction
`h(E) = (κE)^q / (M^q + (1 + ω)(κE)^q)`. This file proves its three regimes
(`fear_frustration_seir_regimes`): below the basic threshold `β < γ` the disease-free equilibrium is
the only nonnegative equilibrium and is locally exponentially stable; in the endemic regime
`0 < β − γ`, `ω(β − γ) < γ` the disease-free equilibrium is unstable and the endemic equilibrium is
locally exponentially stable, with a stable-node linearization and eventually monotone compartments
along nearby solutions; above the frustration threshold `γ < ω(β − γ)` every solution in the
quadrant with an infected seed has both compartments tending to infinity.

## Main results

* `field`, `endemicState`, `jacobian`: the reduced vector field, the endemic equilibrium formula and
  the matrix of the derivative of the field.
* `fear_frustration_seir_regimes`: the three regimes.

## Implementation notes

States are vectors `x : Fin 2 → ℝ` with the sup norm, and `Q` is the closed nonnegative quadrant.

* **Global solutions.** The field is `C¹` near `Q` (the real power `(κE)^q` is `C¹` for `q ≥ 1`) and
  grows at most linearly on `Q`. A maximal solution of `x' = F(x⁺)`, with `x⁺` the nonnegative part
  of `x`, stays in `Q` because each coordinate's rate is nonnegative where the coordinate is not
  positive, and it exists for all `t ≥ 0` by Grönwall's inequality. Segments in `Q` agree with these
  solutions by Grönwall's uniqueness on compact convex subsets of `Q`.
* **Stability.** At the disease-free and endemic equilibria the Jacobian has negative trace and
  positive determinant, so it is Hurwitz, and Lyapunov's indirect method
  (`exists_solution_and_decay_of_contDiffAt`) gives the exponential estimate.
* **Instability.** Near the origin, `E + (1 + d) I` grows exponentially along solutions in `Q` when
  `γ < β`, for a small `d > 0`.
* **Monotonicity.** The field is cooperative on a neighborhood of `Q` (`∂F₀/∂I = β (1 − h) ≥ 0`,
  `∂F₁/∂E = κ > 0`), so after the sign flip of `I` it is competitive, and Hirsch's theorem
  (`eventually_monotone_of_competitive`) makes each compartment eventually monotone.
* **Growth.** Above the frustration threshold `β (1 − h) ≥ βω/(1 + ω) > γ` on `Q`, so
  `E + (1 + d) I` grows exponentially and the two compartments are not both bounded. By eventual
  monotonicity each one tends to infinity or is bounded; if one tended to infinity while the other
  stayed bounded, the rate of the bounded one would eventually be at least `1`, so it would grow
  at least linearly and pass its bound.

## References

* M. D. Johnston and B. Pell, "A Dynamical Framework for Modeling Fear of Infection and Frustration
  with Social Distancing in COVID-19 Spread", arXiv:2008.06023, Sections 2 and 3.1, Appendix A,
  Theorem A.1.
* H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.3, Theorem 4.7.
* M. W. Hirsch, *Systems of differential equations that are competitive or cooperative II:
  convergence almost everywhere*, SIAM J. Math. Anal. 16 (1985), 423–439, Theorem 2.7.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.FearFrustrationSEIRWanted

open Filter Set Topology

/-- The fast-perception, early-outbreak vector field on `x = (E, I)`:
`(β (1 − (κE)^q / (M^q + (1 + ω)(κE)^q)) I − κE, κE − γI)`, with transmission rate `β`, incubation
rate `κ`, recovery rate `γ`, threshold `M`, Hill exponent `q` and maximal frustration `ω`; `(κE)^q`
is the real power, which for `κE < 0` equals `|κE|^q cos(qπ)`, and a quotient with zero denominator
is read as `0`. -/
def field (β κ γ M q ω : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![β * (1 - (κ * x 0) ^ q / (M ^ q + (1 + ω) * (κ * x 0) ^ q)) * x 1 - κ * x 0,
    κ * x 0 - γ * x 1]

/-- The endemic equilibrium formula `(M/κ · Θ^(1/q), M/γ · Θ^(1/q))` with
`Θ = (β − γ)/(γ − ω(β − γ))`, interpreted as an endemic state only when `0 < β − γ` and
`ω(β − γ) < γ`; outside that regime the quotient is read as `0` when its denominator vanishes, and a
real power of a negative `Θ` is `|Θ|^(1/q) cos(π/q)`. -/
def endemicState (β κ γ M q ω : ℝ) : Fin 2 → ℝ :=
  let Θ := (β - γ) / (γ - ω * (β - γ))
  ![M / κ * Θ ^ (1 / q), M / γ * Θ ^ (1 / q)]

/-- Matrix of the Fréchet derivative of the reduced vector field. -/
def jacobian (β κ γ M q ω : ℝ) (e : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => fderiv ℝ (field β κ γ M q ω) e (fun k => if k = j then 1 else 0) i

/-! ### The Hill fraction and the equilibria -/

/-- The Hill fraction `(κE)^q / (M^q + (1 + ω)(κE)^q)`. -/
private def hill (κ M q ω E : ℝ) : ℝ := (κ * E) ^ q / (M ^ q + (1 + ω) * (κ * E) ^ q)

private lemma field_apply_zero (β κ γ M q ω : ℝ) (x : Fin 2 → ℝ) :
    field β κ γ M q ω x 0 = β * (1 - hill κ M q ω (x 0)) * x 1 - κ * x 0 := by
  simp [field, hill]

private lemma field_apply_one (β κ γ M q ω : ℝ) (x : Fin 2 → ℝ) :
    field β κ γ M q ω x 1 = κ * x 0 - γ * x 1 := by
  simp [field]

private lemma field_zero (β κ γ M q ω : ℝ) (hq : q ≠ 0) : field β κ γ M q ω 0 = 0 := by
  ext i
  fin_cases i <;> simp [field, Real.zero_rpow hq]

private lemma hill_zero (κ M q ω : ℝ) (hq : q ≠ 0) : hill κ M q ω 0 = 0 := by
  simp [hill, Real.zero_rpow hq]

/-- Bounds on the Hill fraction for `E ≥ 0`: it lies in `[0, 1/(1 + ω))`. -/
private lemma hill_bounds {κ M q ω E : ℝ} (hκ : 0 < κ) (hM : 0 < M) (hω : 0 ≤ ω) (hE : 0 ≤ E) :
    0 ≤ hill κ M q ω E ∧ (1 + ω) * hill κ M q ω E < 1 := by
  have hu : 0 ≤ (κ * E) ^ q := Real.rpow_nonneg (by positivity) q
  have hMq : 0 < M ^ q := Real.rpow_pos_of_pos hM q
  have hD : 0 < M ^ q + (1 + ω) * (κ * E) ^ q := by positivity
  refine ⟨div_nonneg hu hD.le, ?_⟩
  unfold hill
  rw [mul_div_assoc', div_lt_one hD]
  linarith

/-- The equilibrium condition `β (1 - h) = γ` for a positive power `u = (κE)^q`. -/
private lemma eq_iff_of_pos {β γ M q ω u : ℝ} (hM : 0 < M ^ q) (hu : 0 < u) (hω : 0 ≤ ω) :
    β * (1 - u / (M ^ q + (1 + ω) * u)) = γ ↔ (β - γ) * M ^ q = u * (γ - ω * (β - γ)) := by
  have hD : 0 < M ^ q + (1 + ω) * u := by positivity
  rw [one_sub_div hD.ne', mul_div_assoc', div_eq_iff hD.ne']
  constructor <;> intro h <;> linear_combination h

/-- A nonzero nonnegative equilibrium has `0 < E`, `κE = γI` and `β (1 - h(E)) = γ`. -/
private lemma pos_of_equilibrium {β κ γ M q ω : ℝ} {a : Fin 2 → ℝ} (hκ : 0 < κ) (hγ : 0 < γ)
    (ha1 : 0 ≤ a 1) (hF : field β κ γ M q ω a = 0) (hne : a ≠ 0) :
    0 < a 0 ∧ 0 < a 1 ∧ κ * a 0 = γ * a 1 ∧ β * (1 - hill κ M q ω (a 0)) = γ := by
  have h1 : κ * a 0 - γ * a 1 = 0 := by
    have := congrFun hF 1; rwa [field_apply_one] at this
  have h0 : β * (1 - hill κ M q ω (a 0)) * a 1 - κ * a 0 = 0 := by
    have := congrFun hF 0; rwa [field_apply_zero] at this
  have hI : 0 < a 1 := by
    rcases ha1.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hne
      have : a 0 = 0 := by
        have : κ * a 0 = 0 := by rw [← h] at h1; linarith
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' hκ.ne'
        · exact h'
      ext i; fin_cases i <;> simp [this, ← h]
  refine ⟨?_, hI, by linarith, ?_⟩
  · have : κ * a 0 = γ * a 1 := by linarith
    have : 0 < κ * a 0 := by rw [this]; positivity
    exact pos_of_mul_pos_right this hκ.le
  · have h2 : (β * (1 - hill κ M q ω (a 0)) - γ) * a 1 = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · exact absurd h hI.ne'

/-- The endemic formula in the endemic regime: a positive equilibrium with `(κ e₀)^q = M^q Θ`. -/
private lemma endemic_spec {β κ γ M q ω : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hM : 0 < M) (hq : 1 ≤ q)
    (hω : 0 ≤ ω) (h1 : 0 < β - γ) (h2 : ω * (β - γ) < γ) :
    0 < endemicState β κ γ M q ω 0 ∧ 0 < endemicState β κ γ M q ω 1 ∧
      κ * endemicState β κ γ M q ω 0 = γ * endemicState β κ γ M q ω 1 ∧
      (κ * endemicState β κ γ M q ω 0) ^ q = M ^ q * ((β - γ) / (γ - ω * (β - γ))) ∧
      field β κ γ M q ω (endemicState β κ γ M q ω) = 0 := by
  set Θ := (β - γ) / (γ - ω * (β - γ)) with hΘdef
  have hΘ : 0 < Θ := div_pos h1 (by linarith)
  have hT : 0 < Θ ^ (1 / q) := Real.rpow_pos_of_pos hΘ _
  have he0 : endemicState β κ γ M q ω 0 = M / κ * Θ ^ (1 / q) := by simp [endemicState, hΘdef]
  have he1 : endemicState β κ γ M q ω 1 = M / γ * Θ ^ (1 / q) := by simp [endemicState, hΘdef]
  have hκe : κ * endemicState β κ γ M q ω 0 = M * Θ ^ (1 / q) := by
    rw [he0]; field_simp
  have hγe : γ * endemicState β κ γ M q ω 1 = M * Θ ^ (1 / q) := by
    rw [he1]; field_simp
  have hq0 : q ≠ 0 := by linarith
  have hu : (κ * endemicState β κ γ M q ω 0) ^ q = M ^ q * Θ := by
    rw [hκe, Real.mul_rpow hM.le hT.le, one_div, Real.rpow_inv_rpow hΘ.le hq0]
  have hMq : 0 < M ^ q := Real.rpow_pos_of_pos hM q
  refine ⟨by rw [he0]; positivity, by rw [he1]; positivity, by rw [hκe, hγe], hu, ?_⟩
  have hβ : β * (1 - hill κ M q ω (endemicState β κ γ M q ω 0)) = γ := by
    unfold hill
    rw [eq_iff_of_pos hMq (by rw [hu]; positivity) hω, hu, hΘdef, mul_assoc,
      div_mul_cancel₀ _ (by linarith : γ - ω * (β - γ) ≠ 0)]
    ring
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.zero_apply]
    rw [field_apply_zero, hβ, hκe, hγe]; ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.zero_apply]
    rw [field_apply_one, hκe, hγe]; ring

/-- In the endemic regime, a nonzero nonnegative equilibrium is the endemic formula. -/
private lemma eq_endemic {β κ γ M q ω : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hM : 0 < M) (hq : 1 ≤ q)
    (hω : 0 ≤ ω) (h1 : 0 < β - γ) (h2 : ω * (β - γ) < γ) {a : Fin 2 → ℝ} (ha1 : 0 ≤ a 1)
    (hF : field β κ γ M q ω a = 0) (hne : a ≠ 0) : a = endemicState β κ γ M q ω := by
  obtain ⟨ha0, ha1', hrel, hβ⟩ := pos_of_equilibrium hκ hγ ha1 hF hne
  obtain ⟨-, -, hrel', hu', -⟩ := endemic_spec hκ hγ hM hq hω h1 h2
  have hq0 : q ≠ 0 := by linarith
  have hMq : 0 < M ^ q := Real.rpow_pos_of_pos hM q
  have hupos : 0 < (κ * a 0) ^ q := Real.rpow_pos_of_pos (by positivity) q
  have hden : 0 < γ - ω * (β - γ) := by linarith
  unfold hill at hβ
  rw [eq_iff_of_pos hMq hupos hω] at hβ
  have hu : (κ * a 0) ^ q = (κ * endemicState β κ γ M q ω 0) ^ q := by
    rw [hu', mul_div_assoc', eq_div_iff hden.ne']
    linear_combination -hβ
  have hκa : κ * a 0 = κ * endemicState β κ γ M q ω 0 := by
    have h0 : 0 ≤ κ * a 0 := by positivity
    obtain ⟨he0, -, -, -, -⟩ := endemic_spec hκ hγ hM hq hω h1 h2
    have h0' : 0 ≤ κ * endemicState β κ γ M q ω 0 := by positivity
    rw [← Real.rpow_rpow_inv h0 hq0, hu, Real.rpow_rpow_inv h0' hq0]
  have hE : a 0 = endemicState β κ γ M q ω 0 := mul_left_cancel₀ hκ.ne' hκa
  have hI : a 1 = endemicState β κ γ M q ω 1 := by
    apply mul_left_cancel₀ hγ.ne'
    rw [← hrel, ← hrel', hE]
  ext i
  fin_cases i
  · exact hE
  · exact hI

/-- The endemic formula is a positive equilibrium exactly in the endemic regime. -/
private lemma endemic_iff {β κ γ M q ω : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hM : 0 < M) (hq : 1 ≤ q)
    (hω : 0 ≤ ω) :
    (0 < endemicState β κ γ M q ω 0 ∧ 0 < endemicState β κ γ M q ω 1 ∧
      field β κ γ M q ω (endemicState β κ γ M q ω) = 0) ↔
      0 < β - γ ∧ ω * (β - γ) < γ := by
  constructor
  · rintro ⟨h0, h1, hF⟩
    have hne : endemicState β κ γ M q ω ≠ 0 := fun h => by
      have := congrFun h 0; simp at this; linarith
    obtain ⟨-, -, -, hβ⟩ := pos_of_equilibrium hκ hγ h1.le hF hne
    have hMq : 0 < M ^ q := Real.rpow_pos_of_pos hM q
    have hupos : 0 < (κ * endemicState β κ γ M q ω 0) ^ q := Real.rpow_pos_of_pos (by positivity) q
    unfold hill at hβ
    rw [eq_iff_of_pos hMq hupos hω] at hβ
    by_cases hΔ : β - γ ≤ 0
    · have : 0 < γ - ω * (β - γ) := by nlinarith
      nlinarith
    · push Not at hΔ
      refine ⟨hΔ, ?_⟩
      by_contra hc
      push Not at hc
      nlinarith
  · rintro ⟨h1, h2⟩
    obtain ⟨he0, he1, -, -, hF⟩ := endemic_spec hκ hγ hM hq hω h1 h2
    exact ⟨he0, he1, hF⟩

/-- Below the endemic regime the only nonnegative equilibrium is the origin. -/
private lemma eq_zero_of_lt {β κ γ M q ω : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hM : 0 < M)
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hlt : β < γ) {a : Fin 2 → ℝ} (ha1 : 0 ≤ a 1)
    (hF : field β κ γ M q ω a = 0) : a = 0 := by
  by_contra hne
  obtain ⟨ha0, -, -, hb⟩ := pos_of_equilibrium hκ hγ ha1 hF hne
  obtain ⟨hh, -⟩ := hill_bounds (q := q) hκ hM hω ha0.le
  nlinarith

/-- Above the frustration threshold the only nonnegative equilibrium is the origin. -/
private lemma eq_zero_of_gt {β κ γ M q ω : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hM : 0 < M)
    (hω : 0 ≤ ω) (hgt : γ < ω * (β - γ)) {a : Fin 2 → ℝ} (ha1 : 0 ≤ a 1)
    (hF : field β κ γ M q ω a = 0) : a = 0 := by
  by_contra hne
  obtain ⟨ha0, -, -, hb⟩ := pos_of_equilibrium hκ hγ ha1 hF hne
  obtain ⟨-, hh⟩ := hill_bounds (q := q) hκ hM hω ha0.le
  have hβ : 0 < β := by nlinarith
  nlinarith

/-! ### Derivatives -/

/-- The denominator `M^q + (1 + ω)(κE)^q` of the Hill fraction. -/
private def den (κ M q ω E : ℝ) : ℝ := M ^ q + (1 + ω) * (κ * E) ^ q

/-- The derivative of the Hill fraction. -/
private def hillDeriv (κ M q ω E : ℝ) : ℝ :=
  (κ * 1 * q * (κ * E) ^ (q - 1) * den κ M q ω E -
    (κ * E) ^ q * ((1 + ω) * (κ * 1 * q * (κ * E) ^ (q - 1)))) / den κ M q ω E ^ 2

private lemma hasDerivAt_pow {κ q : ℝ} (hq : 1 ≤ q) (E : ℝ) :
    HasDerivAt (fun y => (κ * y) ^ q) (κ * 1 * q * (κ * E) ^ (q - 1)) E :=
  ((hasDerivAt_id' E).const_mul κ).rpow_const (Or.inr hq)

private lemma hasDerivAt_hill {κ M q ω E : ℝ} (hq : 1 ≤ q) (hD : den κ M q ω E ≠ 0) :
    HasDerivAt (hill κ M q ω) (hillDeriv κ M q ω E) E := by
  have hu := hasDerivAt_pow (κ := κ) hq E
  have hDd : HasDerivAt (den κ M q ω) ((1 + ω) * (κ * 1 * q * (κ * E) ^ (q - 1))) E := by
    have hfun : den κ M q ω = fun y => M ^ q + (1 + ω) * (κ * y) ^ q := rfl
    rw [hfun]
    exact (hu.const_mul (1 + ω)).const_add (M ^ q)
  exact hu.div hDd hD

/-- The Jacobian matrix of the field at `x`. -/
private def jac (β κ γ M q ω : ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(β * hillDeriv κ M q ω (x 0)) * x 1 - κ, β * (1 - hill κ M q ω (x 0)); κ, -γ]

private lemma hasFDerivAt_field {β κ γ M q ω : ℝ} (hq : 1 ≤ q) {x : Fin 2 → ℝ}
    (hD : den κ M q ω (x 0) ≠ 0) :
    HasFDerivAt (field β κ γ M q ω)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jac β κ γ M q ω x))) x := by
  rw [hasFDerivAt_pi']
  intro i
  have hp0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x
  have hp1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x
  fin_cases i
  · have hg : HasDerivAt (fun E => β * (1 - hill κ M q ω E)) (β * -hillDeriv κ M q ω (x 0))
        (x 0) := ((hasDerivAt_hill hq hD).const_sub 1).const_mul β
    have h := ((hg.comp_hasFDerivAt x hp0).mul hp1).sub (hp0.const_mul κ)
    have hfun : (fun y : Fin 2 → ℝ => field β κ γ M q ω y 0) =
        fun y => β * (1 - hill κ M q ω (y 0)) * y 1 - κ * y 0 := by
      funext y; exact field_apply_zero β κ γ M q ω y
    simp only [Fin.zero_eta, Fin.isValue]
    rw [hfun]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [jac, dotProduct, Fin.sum_univ_two]
    ring
  · have h := (hp0.const_mul κ).sub (hp1.const_mul γ)
    have hfun : (fun y : Fin 2 → ℝ => field β κ γ M q ω y 1) = fun y => κ * y 0 - γ * y 1 := by
      funext y; exact field_apply_one β κ γ M q ω y
    simp only [Fin.mk_one, Fin.isValue]
    rw [hfun]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [jac, dotProduct, Fin.sum_univ_two]
    ring

private lemma contDiffAt_field {β κ γ M q ω : ℝ} (hq : 1 ≤ q) {x : Fin 2 → ℝ}
    (hD : den κ M q ω (x 0) ≠ 0) : ContDiffAt ℝ 1 (field β κ γ M q ω) x := by
  have hpow : ContDiff ℝ 1 (fun y : Fin 2 → ℝ => (κ * y 0) ^ q) :=
    (Real.contDiff_rpow_const_of_le (n := 1) (by exact_mod_cast hq)).comp
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2)))
  have hden : ContDiff ℝ 1 (fun y : Fin 2 → ℝ => den κ M q ω (y 0)) := by
    unfold den; exact contDiff_const.add (contDiff_const.mul hpow)
  have hhill : ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ => hill κ M q ω (y 0)) x := by
    unfold hill
    exact hpow.contDiffAt.div hden.contDiffAt hD
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · have hfun : (fun y : Fin 2 → ℝ => field β κ γ M q ω y 0) =
        fun y => β * (1 - hill κ M q ω (y 0)) * y 1 - κ * y 0 := by
      funext y; exact field_apply_zero β κ γ M q ω y
    simp only [Fin.zero_eta, Fin.isValue]
    rw [hfun]
    exact ((contDiffAt_const.mul (contDiffAt_const.sub hhill)).mul
      (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (1 : Fin 2)).contDiffAt).sub
      (contDiffAt_const.mul (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2)).contDiffAt)
  · have hfun : (fun y : Fin 2 → ℝ => field β κ γ M q ω y 1) = fun y => κ * y 0 - γ * y 1 := by
      funext y; exact field_apply_one β κ γ M q ω y
    simp only [Fin.mk_one, Fin.isValue]
    rw [hfun]
    exact (contDiffAt_const.mul (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2)).contDiffAt).sub
      (contDiffAt_const.mul (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (1 : Fin 2)).contDiffAt)

private lemma den_pos {κ M q ω E : ℝ} (hκ : 0 < κ) (hM : 0 < M) (hω : 0 ≤ ω) (hE : 0 ≤ E) :
    0 < den κ M q ω E := by
  have hu : 0 ≤ (κ * E) ^ q := Real.rpow_nonneg (by positivity) q
  have hMq : 0 < M ^ q := Real.rpow_pos_of_pos hM q
  unfold den; positivity

/-! ### Global solutions in the nonnegative quadrant -/

/-- The nonnegative part `x⁺` of a state, coordinatewise. -/
private def nonnegPart (x : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => max (x i) 0

private lemma norm_nonnegPart_sub_le (x y : Fin 2 → ℝ) :
    ‖nonnegPart x - nonnegPart y‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact (abs_max_sub_max_le_abs _ _ _).trans (by
    have := norm_le_pi_norm (x - y) i
    rwa [Pi.sub_apply, Real.norm_eq_abs] at this)

private lemma norm_nonnegPart_le (x : Fin 2 → ℝ) : ‖nonnegPart x‖ ≤ ‖x‖ := by
  have h := norm_nonnegPart_sub_le x 0
  have h0 : nonnegPart 0 = 0 := by ext i; simp [nonnegPart]
  simpa [h0] using h

private lemma nonnegPart_nonneg (x : Fin 2 → ℝ) (i : Fin 2) : 0 ≤ nonnegPart x i :=
  le_max_right _ _

private lemma nonnegPart_eq {x : Fin 2 → ℝ} (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1) : nonnegPart x = x := by
  ext i; fin_cases i
  · exact max_eq_left h0
  · exact max_eq_left h1

/-- Linear growth of the field on the nonnegative quadrant. -/
private lemma norm_field_le {β κ γ M q ω : ℝ} (hβ : 0 ≤ β) (hκ : 0 < κ) (hγ : 0 < γ)
    (hM : 0 < M) (hω : 0 ≤ ω) {y : Fin 2 → ℝ} (h0 : 0 ≤ y 0) (h1 : 0 ≤ y 1) :
    ‖field β κ γ M q ω y‖ ≤ (β + κ + γ) * ‖y‖ := by
  obtain ⟨hh0, hh1⟩ := hill_bounds (q := q) hκ hM hω h0
  have hy0 : y 0 ≤ ‖y‖ := (le_abs_self _).trans (by
    have := norm_le_pi_norm y 0; rwa [Real.norm_eq_abs] at this)
  have hy1 : y 1 ≤ ‖y‖ := (le_abs_self _).trans (by
    have := norm_le_pi_norm y 1; rwa [Real.norm_eq_abs] at this)
  have hh : hill κ M q ω (y 0) ≤ 1 := by nlinarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [field_apply_zero]
    have hA : 0 ≤ β * (1 - hill κ M q ω (y 0)) := mul_nonneg hβ (by linarith)
    have hB : β * (1 - hill κ M q ω (y 0)) ≤ β := by nlinarith
    constructor <;> nlinarith
  · simp only [Fin.mk_one, Fin.isValue]
    rw [field_apply_one]
    constructor <;> nlinarith

/-- A global solution in the nonnegative quadrant from every nonnegative initial state. -/
private lemma exists_global {β κ γ M q ω : ℝ} (hβ : 0 ≤ β) (hκ : 0 < κ) (hγ : 0 < γ)
    (hM : 0 < M) (hq : 1 ≤ q) (hω : 0 ≤ ω) {x₀ : Fin 2 → ℝ} (h0 : 0 ≤ x₀ 0) (h1 : 0 ≤ x₀ 1) :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧ ∀ t, 0 ≤ t →
      HasDerivAt x (field β κ γ M q ω (x t)) t ∧ 0 ≤ x t 0 ∧ 0 ≤ x t 1 := by
  set F := field β κ γ M q ω with hF
  set G : (Fin 2 → ℝ) → Fin 2 → ℝ := fun z => F (nonnegPart z) with hG
  have hCD : ∀ z : Fin 2 → ℝ, ContDiffAt ℝ 1 F (nonnegPart z) := fun z =>
    contDiffAt_field hq (den_pos hκ hM hω (nonnegPart_nonneg z 0)).ne'
  have hGc : Continuous G := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    have hp : Continuous nonnegPart :=
      continuous_pi fun i => (continuous_apply i).max continuous_const
    exact (hCD z).continuousAt.comp hp.continuousAt
  have hGlip : ∀ p ∈ (Set.univ : Set (ℝ × (Fin 2 → ℝ))), ∃ C : NNReal, ∃ s ∈ 𝓝 p,
      ∀ t : ℝ, ∀ x y : Fin 2 → ℝ, (t, x) ∈ s ∩ Set.univ → (t, y) ∈ s ∩ Set.univ →
        dist ((fun q : ℝ × (Fin 2 → ℝ) => G q.2) (t, x))
          ((fun q : ℝ × (Fin 2 → ℝ) => G q.2) (t, y)) ≤ C * dist x y := by
    rintro ⟨t₀, z⟩ -
    obtain ⟨K, W, hW, hlip⟩ := (hCD z).exists_lipschitzOnWith
    have hp : Continuous nonnegPart :=
      continuous_pi fun i => (continuous_apply i).max continuous_const
    refine ⟨K, Set.univ ×ˢ (nonnegPart ⁻¹' W),
      prod_mem_nhds univ_mem (hp.continuousAt.preimage_mem_nhds hW), fun t x y hx hy => ?_⟩
    have hxW : nonnegPart x ∈ W := hx.1.2
    have hyW : nonnegPart y ∈ W := hy.1.2
    calc dist (G x) (G y) ≤ K * dist (nonnegPart x) (nonnegPart y) :=
          hlip.dist_le_mul _ hxW _ hyW
      _ ≤ K * dist x y := by
        rw [dist_eq_norm, dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (norm_nonnegPart_sub_le x y) K.2
  obtain ⟨I, x, hx0, hIo, h0I, hIconn, hsol, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact
      Set.univ (fun q => G q.2) 0 x₀ isOpen_univ (mem_univ _)
      (hGc.comp continuous_snd).continuousOn hGlip
  have hder : ∀ t ∈ I, HasDerivAt x (G (x t)) t := fun t ht => (hsol t ht).2
  -- nonnegativity on `I ∩ [0, ∞)`
  have hnn : ∀ t ∈ I, 0 ≤ t → 0 ≤ x t 0 ∧ 0 ≤ x t 1 := by
    intro t ht ht0
    have hsub : Icc 0 t ⊆ I := hIconn 0 h0I t ht
    have hd : ∀ i : Fin 2, ∀ s ∈ Icc 0 t, HasDerivAt (fun r => x r i) (G (x s) i) s :=
      fun i s hs => hasDerivAt_pi.1 (hder s (hsub hs)) i
    refine ⟨MathlibExt.Analysis.ODE.nonneg_of_derivative_nonneg_below_zero (hd 0)
      (by rw [hx0]; exact h0) (fun s _ hs => ?_) t (right_mem_Icc.2 ht0),
      MathlibExt.Analysis.ODE.nonneg_of_derivative_nonneg_below_zero (hd 1)
      (by rw [hx0]; exact h1) (fun s _ hs => ?_) t (right_mem_Icc.2 ht0)⟩
    · have hp0 : nonnegPart (x s) 0 = 0 := max_eq_right hs
      simp only [hG, hF]
      rw [field_apply_zero, hp0, hill_zero κ M q ω (by linarith)]
      have := nonnegPart_nonneg (x s) 1
      nlinarith
    · have hp1 : nonnegPart (x s) 1 = 0 := max_eq_right hs
      simp only [hG, hF]
      rw [field_apply_one, hp1]
      have := nonnegPart_nonneg (x s) 0
      nlinarith
  -- `I` contains `[0, ∞)`
  have hL : ∀ z : Fin 2 → ℝ, ‖G z‖ ≤ (β + κ + γ) * ‖z‖ := fun z =>
    (norm_field_le hβ hκ hγ hM hω (nonnegPart_nonneg z 0) (nonnegPart_nonneg z 1)).trans
      (mul_le_mul_of_nonneg_left (norm_nonnegPart_le z) (by positivity))
  have hglob : ∀ t, 0 ≤ t → t ∈ I := by
    intro b hb
    by_contra hbI
    have hlt : ∀ t ∈ I, t < b := by
      intro t ht
      by_contra hle
      push Not at hle
      exact hbI (hIconn 0 h0I t ht ⟨hb, hle⟩)
    set R := ‖x₀‖ * Real.exp ((β + κ + γ) * b) with hR
    have hbound : ∀ t ∈ I, 0 ≤ t → ‖x t‖ ≤ R := by
      intro t ht ht0
      have hsub : Icc 0 t ⊆ I := hIconn 0 h0I t ht
      have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := x)
        (f' := fun s => G (x s)) (δ := ‖x₀‖) (K := β + κ + γ) (ε := 0) (a := 0) (b := t)
        (fun s hs => (hder s (hsub hs)).continuousAt.continuousWithinAt)
        (fun s hs => (hder s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt)
        (by rw [hx0]) (fun s hs => by simpa using hL (x s)) t (right_mem_Icc.2 ht0)
      rw [gronwallBound_ε0, sub_zero] at hg
      refine hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
      have := hlt t ht
      have : 0 ≤ β + κ + γ := by positivity
      nlinarith
    obtain ⟨⟨c, hcI, hc⟩, -⟩ := hexit (Icc 0 b ×ˢ Metric.closedBall 0 R)
      (isCompact_Icc.prod (isCompact_closedBall _ _)) (subset_univ _)
    have hmI : max c 0 ∈ I := by
      rcases le_total c 0 with h | h
      · rw [max_eq_right h]; exact h0I
      · rw [max_eq_left h]; exact hcI
    apply hc (max c 0) hmI (le_max_left _ _)
    refine ⟨⟨le_max_right _ _, (hlt _ hmI).le⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbound _ hmI (le_max_right _ _)
  refine ⟨x, hx0, fun t ht => ?_⟩
  obtain ⟨hn0, hn1⟩ := hnn t (hglob t ht) ht
  refine ⟨?_, hn0, hn1⟩
  have := hder t (hglob t ht)
  rwa [show G (x t) = F (x t) by simp only [hG, nonnegPart_eq hn0 hn1]] at this

/-- Uniqueness: a solution segment in the quadrant agrees with a global solution in the quadrant
from the same initial state. -/
private lemma eqOn_of_segment {β κ γ M q ω : ℝ} (hκ : 0 < κ) (hM : 0 < M) (hq : 1 ≤ q)
    (hω : 0 ≤ ω) {T : ℝ} {x y : ℝ → Fin 2 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => field β κ γ M q ω) (Icc 0 T))
    (hxQ : ∀ t ∈ Icc 0 T, 0 ≤ x t 0 ∧ 0 ≤ x t 1)
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (field β κ γ M q ω (y t)) t)
    (hyQ : ∀ t, 0 ≤ t → 0 ≤ y t 0 ∧ 0 ≤ y t 1) (h0 : x 0 = y 0) :
    ∀ t ∈ Icc 0 T, x t = y t := by
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  have hyc : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht.1).continuousAt.continuousWithinAt
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hyc
  set S : Set (Fin 2 → ℝ) := {z | 0 ≤ z 0 ∧ 0 ≤ z 1} ∩ Metric.closedBall 0 (max Rx Ry) with hS
  have hconv : Convex ℝ S := by
    refine Convex.inter ?_ (convex_closedBall _ _)
    intro a ha b hb s t hs ht _
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
    constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
  have hclosed : IsClosed {z : Fin 2 → ℝ | 0 ≤ z 0 ∧ 0 ≤ z 1} :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_le continuous_const (continuous_apply 1))
  have hcomp : IsCompact S := (isCompact_closedBall _ _).inter_left hclosed
  have hcd : ContDiffOn ℝ 1 (field β κ γ M q ω) S := fun z hz =>
    (contDiffAt_field hq (den_pos hκ hM hω hz.1.1).ne').contDiffWithinAt
  obtain ⟨K, hK⟩ := hcd.exists_lipschitzOnWith one_ne_zero hconv hcomp
  have hmemx : ∀ t ∈ Icc 0 T, x t ∈ S := fun t ht =>
    ⟨hxQ t ht, by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hRx t ht).trans (le_max_left _ _)⟩
  have hmemy : ∀ t ∈ Icc 0 T, y t ∈ S := fun t ht =>
    ⟨hyQ t ht.1, by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hRy t ht).trans (le_max_right _ _)⟩
  intro t ht
  have hd := dist_le_of_trajectories_ODE_of_mem (v := fun _ => field β κ γ M q ω)
    (s := fun _ => S) (K := K) (δ := 0) (fun _ _ => hK) hxc
    (fun s hs => (hx s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc hs.1 le_rfl)))
    (fun s hs => hmemx s (Ico_subset_Icc_self hs)) hyc
    (fun s hs => (hy s hs.1).hasDerivWithinAt)
    (fun s hs => hmemy s (Ico_subset_Icc_self hs)) (by rw [h0, dist_self]) t ht
  rw [zero_mul] at hd
  exact dist_le_zero.1 hd

/-- Local exponential stability, with solutions in the quadrant, at a nonnegative equilibrium with
a Hurwitz Jacobian. -/
private lemma stable_of {β κ γ M q ω : ℝ} (hβ : 0 ≤ β) (hκ : 0 < κ) (hγ : 0 < γ) (hM : 0 < M)
    (hq : 1 ≤ q) (hω : 0 ≤ ω) {a : Fin 2 → ℝ} (ha0 : 0 ≤ a 0) (hFa : field β κ γ M q ω a = 0)
    {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : HasFDerivAt (field β κ γ M q ω) (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) a)
    (hH : J.IsHurwitz) :
    ∃ r C α : ℝ, 0 < r ∧ 0 < C ∧ 0 < α ∧
      (∀ x₀ ∈ {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1}, ‖x₀ - a‖ < r →
        ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧
          (IsIntegralCurveOn x (fun _ => field β κ γ M q ω) (Ici 0) ∧
            MapsTo x (Ici 0) {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1})) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin 2 → ℝ,
        (IsIntegralCurveOn x (fun _ => field β κ γ M q ω) (Icc 0 T) ∧
          MapsTo x (Icc 0 T) {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1}) → ‖x 0 - a‖ < r →
        ∀ t ∈ Icc 0 T, ‖x t - a‖ ≤ C * Real.exp (-(α * t)) * ‖x 0 - a‖) := by
  obtain ⟨δ, C, α, hδ, hC, hα, hdec⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt hFa hJ hH
      (contDiffAt_field hq (den_pos hκ hM hω ha0).ne')
  refine ⟨δ, C, α, hδ, hC, hα, fun x₀ hx₀ _ => ?_, fun T hT x hx hx0 t ht => ?_⟩
  · obtain ⟨y, hy0, hy⟩ := exists_global hβ hκ hγ hM hq hω hx₀.1 hx₀.2
    exact ⟨y, hy0, fun t ht => (hy t ht).1.hasDerivWithinAt,
      fun t ht => ⟨(hy t ht).2.1, (hy t ht).2.2⟩⟩
  · have hx00 : x 0 ∈ {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1} := hx.2 (left_mem_Icc.2 hT)
    obtain ⟨y, hy0, hy⟩ := exists_global hβ hκ hγ hM hq hω hx00.1 hx00.2
    have heq := eqOn_of_segment hκ hM hq hω hx.1 (fun s hs => hx.2 hs)
      (fun s hs => (hy s hs).1) (fun s hs => ⟨(hy s hs).2.1, (hy s hs).2.2⟩) hy0.symm t ht
    rw [heq]
    have := (hdec (x 0) hx0).2 y (fun s hs => (hy s hs).1) hy0 t ht.1
    exact this

/-- Instability of the origin above the basic threshold `γ < β`, witnessed by solution segments in
the quadrant. -/
private lemma unstable_of {β κ γ M q ω : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hM : 0 < M)
    (hq : 1 ≤ q) (hω : 0 ≤ ω) (hgt : γ < β) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
      ∃ T : ℝ, 0 < T ∧ ∃ x : ℝ → Fin 2 → ℝ,
        (IsIntegralCurveOn x (fun _ => field β κ γ M q ω) (Icc 0 T) ∧
          MapsTo x (Icc 0 T) {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1}) ∧ ‖x 0‖ < δ ∧ ε ≤ ‖x T‖ := by
  have hβ : 0 < β := hγ.trans hgt
  set d := (β - γ) / (4 * γ) with hd
  have hd0 : 0 < d := div_pos (by linarith) (by positivity)
  set η := (β - γ) / (4 * β) with hη
  have hη0 : 0 < η := div_pos (by linarith) (by positivity)
  set c := min (κ * d) ((β - γ) / (2 * (1 + d))) with hc
  have hc0 : 0 < c := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  -- the Hill fraction is small near `E = 0`
  have hD0 : den κ M q ω 0 ≠ 0 := (den_pos hκ hM hω le_rfl).ne'
  obtain ⟨ρ, hρ, hhill⟩ := Metric.continuousAt_iff.1 (hasDerivAt_hill hq hD0).continuousAt η hη0
  have hgrow : ∀ y : Fin 2 → ℝ, 0 ≤ y 0 → 0 ≤ y 1 → ‖y‖ < ρ →
      c * (y 0 + (1 + d) * y 1) ≤ field β κ γ M q ω y 0 + (1 + d) * field β κ γ M q ω y 1 := by
    intro y h0 h1 hy
    have hy0 : |y 0| < ρ := by
      have := norm_le_pi_norm y 0; rw [Real.norm_eq_abs] at this; linarith
    have hh : hill κ M q ω (y 0) < η := by
      have := hhill (x := y 0) (by rwa [Real.dist_eq, sub_zero])
      rw [Real.dist_eq, hill_zero κ M q ω (by linarith), sub_zero] at this
      exact (le_abs_self _).trans_lt this
    rw [field_apply_zero, field_apply_one]
    have hc1 : c ≤ κ * d := min_le_left _ _
    have hc2 : c * (1 + d) ≤ (β - γ) / 2 := by
      have := min_le_right (κ * d) ((β - γ) / (2 * (1 + d)))
      rw [← hc] at this
      calc c * (1 + d) ≤ (β - γ) / (2 * (1 + d)) * (1 + d) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = (β - γ) / 2 := by field_simp
    have hβη : β * η = (β - γ) / 4 := by rw [hη]; field_simp
    have hγd : γ * d = (β - γ) / 4 := by rw [hd]; field_simp
    have key : c * (1 + d) * y 1 ≤ (β * (1 - hill κ M q ω (y 0)) - (1 + d) * γ) * y 1 := by
      apply mul_le_mul_of_nonneg_right _ h1
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hc1 h0]
  refine ⟨ρ, hρ, fun δ hδ => ?_⟩
  set s := min δ ρ / 2 with hs
  have hs0 : 0 < s := by positivity
  have hsδ : s < δ := by rw [hs]; linarith [min_le_left δ ρ, lt_min hδ hρ]
  have hsρ : s < ρ := by rw [hs]; linarith [min_le_right δ ρ, lt_min hδ hρ]
  obtain ⟨y, hy0, hy⟩ := exists_global hβ.le hκ hγ hM hq hω (x₀ := fun _ => s) hs0.le hs0.le
  have hnorm0 : ‖y 0‖ = s := by
    rw [hy0, pi_norm_const, Real.norm_eq_abs, abs_of_pos hs0]
  -- the solution leaves the ball of radius `ρ`
  have hesc : ∃ T, 0 ≤ T ∧ ρ ≤ ‖y T‖ := by
    by_contra hno
    push Not at hno
    set u : ℝ → ℝ := fun t => y t 0 + (1 + d) * y t 1 with hu
    have hud : ∀ t, 0 ≤ t → HasDerivAt u (field β κ γ M q ω (y t) 0 +
        (1 + d) * field β κ γ M q ω (y t) 1) t := fun t ht =>
      (hasDerivAt_pi.1 (hy t ht).1 0).add ((hasDerivAt_pi.1 (hy t ht).1 1).const_mul (1 + d))
    have hu0 : 0 < u 0 := by simp only [hu, hy0]; positivity
    have hlow : ∀ t, 0 ≤ t → u 0 * Real.exp (c * t) ≤ u t := fun t ht =>
      MathlibExt.Analysis.ODE.mul_exp_le_of_hasDerivAt hud hu0
        (fun t ht _ => hgrow (y t) (hy t ht).2.1 (hy t ht).2.2 (hno t ht)) ht
    have hupper : ∀ t, 0 ≤ t → u t ≤ (2 + d) * ρ := by
      intro t ht
      have h0 : y t 0 ≤ ‖y t‖ := (le_abs_self _).trans (by
        have := norm_le_pi_norm (y t) 0; rwa [Real.norm_eq_abs] at this)
      have h1 : y t 1 ≤ ‖y t‖ := (le_abs_self _).trans (by
        have := norm_le_pi_norm (y t) 1; rwa [Real.norm_eq_abs] at this)
      have := hno t ht
      simp only [hu]
      nlinarith
    have hlimE := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc0)
    obtain ⟨t, ht⟩ := (hlimE.eventually_gt_atTop ((2 + d) * ρ / u 0 + 1)).exists_forall_of_atTop
    have h1 := ht (max t 0) (le_max_left _ _)
    have h2 := hlow (max t 0) (le_max_right _ _)
    have h3 := hupper (max t 0) (le_max_right _ _)
    simp only [Function.comp_apply, id] at h1
    have : (2 + d) * ρ / u 0 * u 0 = (2 + d) * ρ := div_mul_cancel₀ _ hu0.ne'
    nlinarith
  obtain ⟨T, hT, hTρ⟩ := hesc
  have hT0 : 0 < T := by
    rcases hT.lt_or_eq with h | h
    · exact h
    · rw [← h, hnorm0] at hTρ; linarith
  exact ⟨T, hT0, y, ⟨fun t ht => (hy t ht.1).1.hasDerivWithinAt,
    fun t ht => ⟨(hy t ht.1).2.1, (hy t ht.1).2.2⟩⟩, by rw [hnorm0]; exact hsδ, hTρ⟩

/-- A solution on `[0, ∞)` in the quadrant agrees there with a global solution that has two-sided
derivatives. -/
private lemma eq_global {β κ γ M q ω : ℝ} (hβ : 0 ≤ β) (hκ : 0 < κ) (hγ : 0 < γ) (hM : 0 < M)
    (hq : 1 ≤ q) (hω : 0 ≤ ω) {x : ℝ → Fin 2 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => field β κ γ M q ω) (Ici 0))
    (hxQ : MapsTo x (Ici 0) {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1}) :
    ∃ y : ℝ → Fin 2 → ℝ, (∀ t, 0 ≤ t → HasDerivAt y (field β κ γ M q ω (y t)) t ∧
      0 ≤ y t 0 ∧ 0 ≤ y t 1) ∧ ∀ t, 0 ≤ t → x t = y t := by
  have hx0 : x 0 ∈ {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1} := hxQ (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  obtain ⟨y, hy0, hy⟩ := exists_global hβ hκ hγ hM hq hω hx0.1 hx0.2
  refine ⟨y, hy, fun t ht => ?_⟩
  exact eqOn_of_segment hκ hM hq hω (fun s hs => (hx s hs.1).mono Icc_subset_Ici_self)
    (fun s hs => hxQ hs.1) (fun s hs => (hy s hs).1) (fun s hs => ⟨(hy s hs).2.1, (hy s hs).2.2⟩)
    hy0.symm t ⟨ht, le_rfl⟩

/-- The sign flip `(z₀, z₁) ↦ (z₀, -z₁)`. -/
private def flipI : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' !![1, 0; 0, -1])

private lemma flipI_apply (z : Fin 2 → ℝ) : flipI z = ![z 0, -z 1] := by
  ext i; fin_cases i <;> simp [flipI, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma flipI_flip (z : Fin 2 → ℝ) : flipI (flipI z) = z := by
  ext i; fin_cases i <;> simp [flipI_apply]

/-- Eventual monotonicity of each compartment along a solution in the quadrant: the field is
cooperative there, and the sign flip of the second coordinate makes it competitive. -/
private lemma eventually_monotone {β κ γ M q ω : ℝ} (hβ : 0 ≤ β) (hκ : 0 < κ) (hM : 0 < M)
    (hq : 1 ≤ q) (hω : 0 ≤ ω) {y : ℝ → Fin 2 → ℝ}
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (field β κ γ M q ω (y t)) t)
    (hyQ : ∀ t, 0 ≤ t → 0 ≤ y t 0) :
    ∃ t₀, 0 ≤ t₀ ∧ ∀ i : Fin 2,
      MonotoneOn (fun t => y t i) (Ici t₀) ∨ AntitoneOn (fun t => y t i) (Ici t₀) := by
  set F := field β κ γ M q ω with hF
  set U : Set (Fin 2 → ℝ) :=
    {z | 0 < den κ M q ω (z 0) ∧ 0 < M ^ q + ω * (κ * z 0) ^ q} with hU
  have hpow : Continuous (fun z : Fin 2 → ℝ => (κ * z 0) ^ q) :=
    (continuous_const.mul (continuous_apply (0 : Fin 2))).rpow_const fun _ => Or.inr (by linarith)
  have hd : Continuous (fun z : Fin 2 → ℝ => den κ M q ω (z 0)) :=
    continuous_const.add (continuous_const.mul hpow)
  have hw : Continuous (fun z : Fin 2 → ℝ => M ^ q + ω * (κ * z 0) ^ q) :=
    continuous_const.add (continuous_const.mul hpow)
  have hUo : IsOpen U := (isOpen_lt continuous_const hd).inter (isOpen_lt continuous_const hw)
  have hMq : 0 < M ^ q := Real.rpow_pos_of_pos hM q
  have hyU : ∀ t, 0 ≤ t → y t ∈ U := by
    intro t ht
    have hu : 0 ≤ (κ * y t 0) ^ q := Real.rpow_nonneg (by have := hyQ t ht; positivity) q
    exact ⟨den_pos hκ hM hω (hyQ t ht), by positivity⟩
  set G : (Fin 2 → ℝ) → Fin 2 → ℝ := fun z => flipI (F (flipI z)) with hG
  set V := flipI ⁻¹' U with hV
  have hVo : IsOpen V := hUo.preimage flipI.continuous
  have hJ : ∀ z ∈ V, HasFDerivAt G (flipI.comp ((LinearMap.toContinuousLinearMap
      (Matrix.toLin' (jac β κ γ M q ω (flipI z)))).comp flipI)) z := fun z hz =>
    flipI.hasFDerivAt.comp z ((hasFDerivAt_field hq hz.1.ne').comp z flipI.hasFDerivAt)
  have hGc : ContDiffOn ℝ 1 G V := fun z hz =>
    (flipI.contDiff.contDiffAt.comp z ((contDiffAt_field hq hz.1.ne').comp z
      flipI.contDiff.contDiffAt)).contDiffWithinAt
  have hcomp : ∀ z ∈ V, fderiv ℝ G z (Pi.single 1 1) 0 ≤ 0 ∧
      fderiv ℝ G z (Pi.single 0 1) 1 ≤ 0 := by
    intro z hz
    rw [(hJ z hz).fderiv]
    have hz0 : flipI z 0 = z 0 := by simp [flipI_apply]
    have h1 : 0 ≤ 1 - hill κ M q ω (z 0) := by
      have hD := hz.1
      have hω' := hz.2
      rw [hz0] at hD hω'
      unfold hill
      unfold den at hD
      rw [sub_nonneg, div_le_one hD]
      linarith
    simpa [flipI_apply, jac] using And.intro (mul_nonneg hβ h1) hκ.le
  have hz : ∀ t, 0 ≤ t → HasDerivAt (fun s => flipI (y s)) (G (flipI (y t))) t := by
    intro t ht
    have := flipI.hasFDerivAt.comp_hasDerivAt t (hy t ht)
    rw [show G (flipI (y t)) = flipI (F (y t)) by simp only [hG, flipI_flip]]
    exact this
  obtain ⟨t₀, ht₀, hmon⟩ :=
    MathlibExt.Analysis.ODE.PlanarCompetitive.eventually_monotone_of_competitive hVo hGc hcomp hz
      (fun t ht => by simp only [hV, mem_preimage, flipI_flip]; exact hyU t ht)
  have e1 : ∀ t, flipI (y t) 1 = -y t 1 := fun t => by simp [flipI_apply]
  have h0 : MonotoneOn (fun t => y t 0) (Ici t₀) ∨ AntitoneOn (fun t => y t 0) (Ici t₀) := by
    simpa [flipI_apply] using hmon 0
  have h1 : MonotoneOn (fun t => y t 1) (Ici t₀) ∨ AntitoneOn (fun t => y t 1) (Ici t₀) := by
    rcases hmon 1 with h | h
    · right
      intro a ha b hb hab
      have := h ha hb hab
      simp only [e1] at this
      change y b 1 ≤ y a 1
      linarith
    · left
      intro a ha b hb hab
      have := h ha hb hab
      simp only [e1] at this
      change y a 1 ≤ y b 1
      linarith
  refine ⟨t₀, ht₀, fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1

/-- A function with derivative at least `1` on `[T, ∞)` and `f T ≥ 0` satisfies `t - T ≤ f t`. -/
private lemma sub_le_of_one_le_deriv {f f' : ℝ → ℝ} {T : ℝ}
    (hf : ∀ t, T ≤ t → HasDerivAt f (f' t) t) (h1 : ∀ t, T ≤ t → 1 ≤ f' t) (h0 : 0 ≤ f T) :
    ∀ t, T ≤ t → t - T ≤ f t := by
  have hg : ∀ t, T ≤ t → HasDerivAt (fun s => f s - s) (f' t - 1) t := fun t ht =>
    (hf t ht).sub (hasDerivAt_id' t)
  have hmono : MonotoneOn (fun t => f t - t) (Ici T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht
      exact (hg t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hg t (le_of_lt ht)).deriv]
      linarith [h1 t (le_of_lt ht)]
  intro t ht
  have := hmono (le_refl T : T ∈ Ici T) ht ht
  simp only at this
  linarith

/-- A function monotone or antitone on `[t₀, ∞)` tends to `∞` or is bounded above there. -/
private lemma tendsto_or_bdd {f : ℝ → ℝ} {t₀ : ℝ}
    (h : MonotoneOn f (Ici t₀) ∨ AntitoneOn f (Ici t₀)) :
    Tendsto f atTop atTop ∨ ∃ B, ∀ t, t₀ ≤ t → f t ≤ B := by
  rcases h with h | h
  · by_cases hb : ∃ B, ∀ t, t₀ ≤ t → f t ≤ B
    · exact Or.inr hb
    · left
      push Not at hb
      refine tendsto_atTop_atTop.2 fun B => ?_
      obtain ⟨t, ht, hB⟩ := hb B
      exact ⟨t, fun s hs => hB.le.trans (h ht (ht.trans hs) hs)⟩
  · exact Or.inr ⟨f t₀, fun t ht => h (le_refl t₀ : t₀ ∈ Ici t₀) ht ht⟩

/-- Above the frustration threshold, every solution in the quadrant with an infected seed has both
compartments tending to infinity. -/
private lemma diverge {β κ γ M q ω : ℝ} (hβ : 0 ≤ β) (hκ : 0 < κ) (hγ : 0 < γ) (hM : 0 < M)
    (hq : 1 ≤ q) (hω : 0 ≤ ω) (hgt : γ < ω * (β - γ)) {y : ℝ → Fin 2 → ℝ}
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (field β κ γ M q ω (y t)) t ∧ 0 ≤ y t 0 ∧ 0 ≤ y t 1)
    (hpos : 0 < y 0 0 + y 0 1) : ∀ i : Fin 2, Tendsto (fun t => y t i) atTop atTop := by
  set b := β * ω / (1 + ω) with hb
  have hbγ : γ < b := by rw [hb, lt_div_iff₀ (by linarith)]; linarith
  have hlow : ∀ z : Fin 2 → ℝ, 0 ≤ z 0 → b ≤ β * (1 - hill κ M q ω (z 0)) := by
    intro z hz
    obtain ⟨-, hh⟩ := hill_bounds (q := q) hκ hM hω hz
    rw [hb, div_le_iff₀ (by linarith)]
    nlinarith
  set d := (b - γ) / (4 * γ) with hd
  have hd0 : 0 < d := div_pos (by linarith) (by positivity)
  set c := min (κ * d) ((b - γ) / (2 * (1 + d))) with hc
  have hc0 : 0 < c := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hgrow : ∀ z : Fin 2 → ℝ, 0 ≤ z 0 → 0 ≤ z 1 →
      c * (z 0 + (1 + d) * z 1) ≤ field β κ γ M q ω z 0 + (1 + d) * field β κ γ M q ω z 1 := by
    intro z h0 h1
    have hl := hlow z h0
    rw [field_apply_zero, field_apply_one]
    have hc1 : c ≤ κ * d := min_le_left _ _
    have hc2 : c * (1 + d) ≤ (b - γ) / 2 := by
      have := min_le_right (κ * d) ((b - γ) / (2 * (1 + d)))
      rw [← hc] at this
      calc c * (1 + d) ≤ (b - γ) / (2 * (1 + d)) * (1 + d) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = (b - γ) / 2 := by field_simp
    have hγd : γ * d = (b - γ) / 4 := by rw [hd]; field_simp
    have key : c * (1 + d) * z 1 ≤ (β * (1 - hill κ M q ω (z 0)) - (1 + d) * γ) * z 1 := by
      apply mul_le_mul_of_nonneg_right _ h1
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hc1 h0]
  set u : ℝ → ℝ := fun t => y t 0 + (1 + d) * y t 1 with hu
  have hud : ∀ t, 0 ≤ t → HasDerivAt u (field β κ γ M q ω (y t) 0 +
      (1 + d) * field β κ γ M q ω (y t) 1) t := fun t ht =>
    (hasDerivAt_pi.1 (hy t ht).1 0).add ((hasDerivAt_pi.1 (hy t ht).1 1).const_mul (1 + d))
  have hu0 : 0 < u 0 := by
    simp only [hu]
    have := (hy 0 le_rfl).2.2
    nlinarith
  have hexp : ∀ t, 0 ≤ t → u 0 * Real.exp (c * t) ≤ u t := fun t ht =>
    MathlibExt.Analysis.ODE.mul_exp_le_of_hasDerivAt hud hu0
      (fun t ht _ => hgrow (y t) (hy t ht).2.1 (hy t ht).2.2) ht
  obtain ⟨t₀, ht₀, hmon⟩ := eventually_monotone hβ hκ hM hq hω (fun t ht => (hy t ht).1)
    (fun t ht => (hy t ht).2.1)
  have hb0 : 0 < b := hγ.trans hbγ
  -- one compartment tending to infinity while the other stays bounded is impossible, both ways
  have hA : ∀ B, (∀ t, t₀ ≤ t → y t 0 ≤ B) → ¬ Tendsto (fun t => y t 1) atTop atTop := by
    intro B hB hI
    obtain ⟨T, hT⟩ := (tendsto_atTop.1 hI ((κ * B + 1) / b)).exists_forall_of_atTop
    set T₁ := max T t₀
    have hd1 : ∀ t, T₁ ≤ t → 1 ≤ field β κ γ M q ω (y t) 0 := by
      intro t ht
      have ht0 : 0 ≤ t := ht₀.trans ((le_max_right _ _).trans ht)
      have h1 := hT t ((le_max_left _ _).trans ht)
      have h2 := hB t ((le_max_right _ _).trans ht)
      have h3 := hlow (y t) (hy t ht0).2.1
      rw [div_le_iff₀ hb0] at h1
      rw [field_apply_zero]
      nlinarith [(hy t ht0).2.2]
    have hlin := sub_le_of_one_le_deriv (f := fun t => y t 0)
      (fun t ht => hasDerivAt_pi.1 (hy t (ht₀.trans ((le_max_right _ _).trans ht))).1 0) hd1
      (hy T₁ (ht₀.trans (le_max_right _ _))).2.1
    have := hlin (T₁ + |B| + 1) (by linarith [abs_nonneg B])
    have := hB (T₁ + |B| + 1) (by linarith [abs_nonneg B, le_max_right T t₀])
    linarith [le_abs_self B]
  have hB' : ∀ B, (∀ t, t₀ ≤ t → y t 1 ≤ B) → ¬ Tendsto (fun t => y t 0) atTop atTop := by
    intro B hB hE
    obtain ⟨T, hT⟩ := (tendsto_atTop.1 hE ((γ * B + 1) / κ)).exists_forall_of_atTop
    set T₁ := max T t₀
    have hd1 : ∀ t, T₁ ≤ t → 1 ≤ field β κ γ M q ω (y t) 1 := by
      intro t ht
      have h1 := hT t ((le_max_left _ _).trans ht)
      have h2 := hB t ((le_max_right _ _).trans ht)
      rw [div_le_iff₀ hκ] at h1
      rw [field_apply_one]
      nlinarith
    have hlin := sub_le_of_one_le_deriv (f := fun t => y t 1)
      (fun t ht => hasDerivAt_pi.1 (hy t (ht₀.trans ((le_max_right _ _).trans ht))).1 1) hd1
      (hy T₁ (ht₀.trans (le_max_right _ _))).2.2
    have := hlin (T₁ + |B| + 1) (by linarith [abs_nonneg B])
    have := hB (T₁ + |B| + 1) (by linarith [abs_nonneg B, le_max_right T t₀])
    linarith [le_abs_self B]
  have hC : ∀ B₀ B₁, (∀ t, t₀ ≤ t → y t 0 ≤ B₀) → (∀ t, t₀ ≤ t → y t 1 ≤ B₁) → False := by
    intro B₀ B₁ h0 h1
    have hlim : Tendsto (fun t => u 0 * Real.exp (c * t)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc0)).const_mul_atTop hu0
    obtain ⟨T, hT⟩ := (tendsto_atTop.1 hlim (B₀ + (1 + d) * B₁ + 1)).exists_forall_of_atTop
    set t := max T t₀
    have ht0 : 0 ≤ t := ht₀.trans (le_max_right _ _)
    have e1 := hT t (le_max_left _ _)
    have e2 := hexp t ht0
    have e3 := h0 t (le_max_right _ _)
    have e4 := h1 t (le_max_right _ _)
    simp only [hu] at e2
    nlinarith
  rcases tendsto_or_bdd (hmon 0) with hE | ⟨B₀, hB₀⟩ <;>
    rcases tendsto_or_bdd (hmon 1) with hI | ⟨B₁, hB₁⟩
  · intro i; fin_cases i
    · exact hE
    · exact hI
  · exact absurd hE (hB' B₁ hB₁)
  · exact absurd hI (hA B₀ hB₀)
  · exact (hC B₀ B₁ hB₀ hB₁).elim

/-- The derivative matrix `jacobian` is `jac` where the denominator does not vanish. -/
private lemma jacobian_eq {β κ γ M q ω : ℝ} (hq : 1 ≤ q) {e : Fin 2 → ℝ}
    (hD : den κ M q ω (e 0) ≠ 0) : jacobian β κ γ M q ω e = jac β κ γ M q ω e := by
  ext i j
  simp only [jacobian]
  rw [(hasFDerivAt_field hq hD).fderiv]
  fin_cases i <;> fin_cases j <;> simp [jac, Matrix.mulVec, dotProduct]

/-- The derivative of the Hill fraction is positive at a positive argument. -/
private lemma hillDeriv_pos {κ M q ω E : ℝ} (hκ : 0 < κ) (hM : 0 < M) (hq : 1 ≤ q) (hω : 0 ≤ ω)
    (hE : 0 < E) : 0 < hillDeriv κ M q ω E := by
  have hD := den_pos (q := q) hκ hM hω hE.le
  have hMq : 0 < M ^ q := Real.rpow_pos_of_pos hM q
  have hu' : 0 < κ * 1 * q * (κ * E) ^ (q - 1) := by
    have := Real.rpow_pos_of_pos (mul_pos hκ hE) (q - 1)
    have hq0 : 0 < q := by linarith
    positivity
  have hnum : κ * 1 * q * (κ * E) ^ (q - 1) * den κ M q ω E -
      (κ * E) ^ q * ((1 + ω) * (κ * 1 * q * (κ * E) ^ (q - 1))) =
      κ * 1 * q * (κ * E) ^ (q - 1) * M ^ q := by
    unfold den; ring
  unfold hillDeriv
  rw [hnum]
  positivity

/-- **Fear and frustration in the early-epidemic SEIR reduction.** For nonnegative transmission,
positive incubation and recovery rates, threshold `M > 0`, real Hill exponent `q ≥ 1`, and
frustration `ω ∈ [0, 1]`, the disease-free equilibrium is the only nonnegative equilibrium and
is locally asymptotically stable when `β < γ`.
If `0 < β - γ` and `ω * (β - γ) < γ`, there is a positive
endemic equilibrium with the displayed formula; it is the only nonzero nonnegative equilibrium,
the disease-free equilibrium is unstable, and the endemic equilibrium is locally asymptotically
stable with a stable-node linearization and eventual monotonicity of each compartment along
nearby trajectories. If `γ < ω * (β - γ)`, the origin is the only nonnegative equilibrium and
is unstable, and both compartments tend to infinity for nonnegative initial states with
`E + I > 0`.

Local stability includes existence of nearby global biological solutions and an exponential
estimate for every biological finite-time solution segment. Instability is witnessed by finite
segments in the nonnegative quadrant. The growth clause includes global solution existence;
the infected-seed restriction excludes the constant disease-free solution. Derivatives at
interval endpoints are taken within the interval. The product inequalities represent the
thresholds without division by `ω`, so zero frustration is included. The endemic formula is
characterized as a positive equilibrium, rather than assigned biological meaning when its
real-power argument is negative. No stability claim is made at either threshold equality.

Source: Matthew D. Johnston and Bruce Pell, "A Dynamical Framework for Modeling Fear of
Infection and Frustration with Social Distancing in COVID-19 Spread", arXiv:2008.06023,
Sections 2 and 3.1, Appendix A, reduced direct system and Theorem A.1,
https://doi.org/10.48550/arXiv.2008.06023. -/
theorem fear_frustration_seir_regimes (β κ γ M q ω : ℝ)
    (hβ : 0 ≤ β) (hκ : 0 < κ) (hγ : 0 < γ) (hM : 0 < M)
    (hq : 1 ≤ q) (hω : ω ∈ Icc (0 : ℝ) 1) :
    let F := field β κ γ M q ω
    let Q : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
    let e := endemicState β κ γ M q ω
    let solutionOn := fun (x : ℝ → Fin 2 → ℝ) (D : Set ℝ) =>
      IsIntegralCurveOn x (fun _ => F) D ∧ MapsTo x D Q
    let stable := fun (a : Fin 2 → ℝ) =>
      ∃ r C α : ℝ, 0 < r ∧ 0 < C ∧ 0 < α ∧
        (∀ x₀ ∈ Q, ‖x₀ - a‖ < r →
          ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧ solutionOn x (Ici 0)) ∧
        (∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin 2 → ℝ,
          solutionOn x (Icc 0 T) → ‖x 0 - a‖ < r →
          ∀ t ∈ Icc 0 T, ‖x t - a‖ ≤ C * Real.exp (-(α * t)) * ‖x 0 - a‖)
    let unstable :=
      ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
        ∃ T : ℝ, 0 < T ∧ ∃ x : ℝ → Fin 2 → ℝ,
          solutionOn x (Icc 0 T) ∧ ‖x 0‖ < δ ∧ ε ≤ ‖x T‖
    F 0 = 0 ∧
    ((0 < e 0 ∧ 0 < e 1 ∧ F e = 0) ↔ 0 < β - γ ∧ ω * (β - γ) < γ) ∧
    (β < γ →
      (∀ a ∈ Q, F a = 0 → a = 0) ∧ stable 0) ∧
    (0 < β - γ → ω * (β - γ) < γ →
      unstable ∧ stable e ∧
      (∀ a ∈ Q, F a = 0 → a = 0 ∨ a = e) ∧
      DifferentiableAt ℝ F e ∧
      MathlibExt.Biology.Dynamics.PlanarStability.linearType
        (jacobian β κ γ M q ω e).trace (jacobian β κ γ M q ω e).det =
          MathlibExt.Biology.Dynamics.PlanarStability.LinearType.stableNode ∧
      ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ → Fin 2 → ℝ,
        solutionOn x (Ici 0) → ‖x 0 - e‖ < r →
        Tendsto x atTop (𝓝 e) ∧
        ∃ T : ℝ, 0 ≤ T ∧ ∀ i : Fin 2,
          MonotoneOn (fun t => x t i) (Ici T) ∨ AntitoneOn (fun t => x t i) (Ici T)) ∧
    (γ < ω * (β - γ) →
      (∀ a ∈ Q, F a = 0 → a = 0) ∧ unstable ∧
      (∀ x₀ ∈ Q, 0 < x₀ 0 + x₀ 1 →
        ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧ solutionOn x (Ici 0)) ∧
      (∀ x : ℝ → Fin 2 → ℝ, solutionOn x (Ici 0) → 0 < x 0 0 + x 0 1 →
        ∀ i : Fin 2, Tendsto (fun t => x t i) atTop atTop)) := by
  intro F Q e solutionOn stable unstable
  have hω0 : 0 ≤ ω := hω.1
  have hq0 : q ≠ 0 := by linarith
  have hD0 : den κ M q ω ((0 : Fin 2 → ℝ) 0) ≠ 0 := (den_pos hκ hM hω0 le_rfl).ne'
  refine ⟨field_zero β κ γ M q ω hq0, endemic_iff hκ hγ hM hq hω0, fun hlt => ⟨?_, ?_⟩,
    fun h1 h2 => ?_, fun hgt => ?_⟩
  · intro a ha hFa
    exact eq_zero_of_lt hκ hγ hM hω0 hβ hlt ha.2 hFa
  · -- stability of the disease-free equilibrium
    have hH : (jac β κ γ M q ω 0).IsHurwitz := by
      rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos,
        Matrix.trace_fin_two, Matrix.det_fin_two]
      simp only [jac, Pi.zero_apply, hill_zero κ M q ω hq0, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      constructor <;> nlinarith
    exact stable_of hβ hκ hγ hM hq hω0 le_rfl (field_zero β κ γ M q ω hq0)
      (hasFDerivAt_field hq hD0) hH
  · -- the endemic regime
    obtain ⟨he0, he1, hrel, -, hFe⟩ := endemic_spec hκ hγ hM hq hω0 h1 h2
    have hDe : den κ M q ω (e 0) ≠ 0 := (den_pos hκ hM hω0 he0.le).ne'
    have hβpos : 0 < β := by linarith
    have hb : β * (1 - hill κ M q ω (e 0)) = γ := by
      have h0 : field β κ γ M q ω e 0 = 0 := by rw [hFe]; rfl
      rw [field_apply_zero] at h0
      have : (β * (1 - hill κ M q ω (e 0)) - γ) * e 1 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h he1.ne'
    have hp : 0 < β * hillDeriv κ M q ω (e 0) * e 1 :=
      mul_pos (mul_pos hβpos (hillDeriv_pos hκ hM hq hω0 he0)) he1
    have j00 : jac β κ γ M q ω e 0 0 = -(β * hillDeriv κ M q ω (e 0)) * e 1 - κ := by simp [jac]
    have j01 : jac β κ γ M q ω e 0 1 = γ := by simp [jac, hb]
    have j10 : jac β κ γ M q ω e 1 0 = κ := by simp [jac]
    have j11 : jac β κ γ M q ω e 1 1 = -γ := by simp [jac]
    have htr : (jac β κ γ M q ω e).trace =
        -(β * hillDeriv κ M q ω (e 0)) * e 1 - κ - γ := by
      rw [Matrix.trace_fin_two, j00, j11]; ring
    have hdet : (jac β κ γ M q ω e).det = γ * (β * hillDeriv κ M q ω (e 0) * e 1) := by
      rw [Matrix.det_fin_two, j00, j01, j10, j11]; ring
    have hH : (jac β κ γ M q ω e).IsHurwitz := by
      rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos, htr,
        hdet]
      constructor <;> nlinarith
    obtain ⟨r, C, α, hr, hC, hα, hex, hdec⟩ :=
      stable_of hβ hκ hγ hM hq hω0 he0.le hFe (hasFDerivAt_field hq hDe) hH
    refine ⟨unstable_of hκ hγ hM hq hω0 (by linarith), ⟨r, C, α, hr, hC, hα, hex, hdec⟩,
      fun a ha hFa => ?_, (hasFDerivAt_field hq hDe).differentiableAt, ?_,
      ⟨r, hr, fun x hx hx0 => ⟨?_, ?_⟩⟩⟩
    · by_cases h : a = 0
      · exact Or.inl h
      · exact Or.inr (eq_endemic hκ hγ hM hq hω0 h1 h2 ha.2 hFa h)
    · rw [jacobian_eq hq hDe,
        MathlibExt.Biology.Dynamics.PlanarStability.linearType_eq_stableNode_iff, htr, hdet]
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      nlinarith [sq_nonneg (β * hillDeriv κ M q ω (e 0) * e 1 - γ)]
    · -- convergence from the exponential estimate
      have hbound : ∀ t, 0 ≤ t → ‖x t - e‖ ≤ C * Real.exp (-(α * t)) * ‖x 0 - e‖ :=
        fun t ht => hdec t ht x ⟨fun s hs => (hx.1 s hs.1).mono Icc_subset_Ici_self,
          fun s hs => hx.2 hs.1⟩ hx0 t ⟨ht, le_rfl⟩
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun t => C * Real.exp (-(α * t)) * ‖x 0 - e‖) atTop (𝓝 0) := by
        have h := (Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα)))
        simpa using (h.const_mul C).mul_const ‖x 0 - e‖
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
      filter_upwards [eventually_ge_atTop 0] with t ht using hbound t ht
    · -- eventual monotonicity
      obtain ⟨y, hy, hxy⟩ := eq_global hβ hκ hγ hM hq hω0 hx.1 hx.2
      obtain ⟨t₀, ht₀, hmon⟩ := eventually_monotone hβ hκ hM hq hω0 (fun t ht => (hy t ht).1)
        (fun t ht => (hy t ht).2.1)
      refine ⟨t₀, ht₀, fun i => ?_⟩
      have heq : EqOn (fun t => y t i) (fun t => x t i) (Ici t₀) := fun t ht => by
        simp only [hxy t (ht₀.trans ht)]
      rcases hmon i with h | h
      · exact Or.inl (h.congr heq)
      · exact Or.inr (h.congr heq)
  · -- the frustration regime
    have hΔ : 0 < β - γ := by
      by_contra hc
      push Not at hc
      nlinarith
    have hγβ : γ < β := by linarith
    refine ⟨fun a ha hFa => eq_zero_of_gt hκ hγ hM hω0 hgt ha.2 hFa,
      unstable_of hκ hγ hM hq hω0 hγβ, fun x₀ hx₀ _ => ?_, fun x hx hpos i => ?_⟩
    · obtain ⟨y, hy0, hy⟩ := exists_global hβ hκ hγ hM hq hω0 hx₀.1 hx₀.2
      exact ⟨y, hy0, fun t ht => (hy t ht).1.hasDerivWithinAt,
        fun t ht => ⟨(hy t ht).2.1, (hy t ht).2.2⟩⟩
    · obtain ⟨y, hy, hxy⟩ := eq_global hβ hκ hγ hM hq hω0 hx.1 hx.2
      have hpos' : 0 < y 0 0 + y 0 1 := by rwa [← hxy 0 le_rfl]
      refine (diverge hβ hκ hγ hM hq hω0 hgt hy hpos' i).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [hxy t ht]

end WantedExt.Biology.FearFrustrationSEIRWanted
