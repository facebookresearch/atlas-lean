/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.DelayedLogistic
public import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
public import MathlibExt.Analysis.Convex.AntitoneJensen
public import MathlibExt.Analysis.ODE.ShiftedExponentialDelayRoots
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import MathlibExt.Probability.Survival.CoxHazard
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Restriction feedback on infections and hospital occupancy

Galante, Ravazzi, Garetto and Leonardi model an epidemic in a population stratified into types
`i` with population fractions `fᵢ`, activity levels (contact rates) `rᵢ` and fragility. A
restriction factor `ρ(t) ≥ 1` divides transmission. While the susceptibles stay at
`Sᵢ ≈ N fᵢ`, the infected compartments obey

  `Iᵢ' = (σ / ρ) Ĩ rᵢ N fᵢ / ∑ⱼ rⱼ N fⱼ - γ Iᵢ`,  `Ĩ = ∑ᵢ rᵢ Iᵢ`,

and the activity-weighted infected count `Ĩ` obeys `Ĩ' = γ (R₀ / ρ - 1) Ĩ` with
`R₀ = (σ / γ) E[r²] / E[r]` (source Eq. (6)).

## Main definitions

* `meanActivity`, `secondActivityMoment`, `basicReproductionNumber`, `weightedInfected`:
  `E[r]`, `E[r²]`, `R₀` and `Ĩ`.
* `IsEdgeSolution`: Carathéodory solutions of `Ĩ' = γ (R₀ / ρ - 1) Ĩ` on `[0, T]`, for
  restriction paths `ρ` that need only be measurable.
* `constantReproduction`: the constant effective reproduction number
  `1 + log (Ĩ⋆ / Ĩ(0)) / (γ T)` reaching the target `Ĩ⋆` at time `T`.
* `delayedRestriction`, `IsDelayedFeedbackSolution`, `feedbackEquilibrium`, `feedbackField`:
  restriction set by the new-infection rate observed `d` time units earlier,
  `ρ(t) = max {1, λ_U(t - d) / λ_C}` with `λ_U = σ Ĩ`, its positive equilibrium and the
  right-hand side of the delayed equation.
* `expDelayTransform`, `shiftedExpDelayTransform`: Laplace transforms of the exponential and
  shifted exponential feedback-delay densities.
* `hospitalRestriction`, `infectionField`, `hospitalField`, `icuField`,
  `IsHospitalEquilibrium`, `IsHospitalSolution`: restriction set by hospital and ICU occupancy,
  and the equilibria and solutions of the stratified model under it.

## Main results

* `hasDerivAt_weightedInfected`: for `γ ≠ 0`, `N ≠ 0` and `E[r] ≠ 0`, if every `Iᵢ` has the
  derivative of the infection equation with `Sᵢ = N fᵢ`, then `Ĩ' = γ (R₀ / ρ - 1) Ĩ` (Eq. (6)).
* `IsEdgeSolution.eq_mul_exp`: for a measurable `ρ ≥ 1` on `[0, T]` and an edge solution with
  `Ĩ(0) ≠ 0`, `Ĩ(t) = Ĩ(0) exp (γ ∫₀ᵗ (R₀ / ρ - 1))` on `[0, T]`.
* `mul_cost_le_integral` (Proposition 1): for `γ, R₀, T > 0`, a cost `C` convex and monotone on
  `[1, ∞)`, a measurable `ρ ≥ 1` on `[0, T]` with `C ∘ ρ` interval integrable, and an edge
  solution with `Ĩ(0) > 0`, `T C(R₀ / R̄) ≤ ∫₀ᵀ C(ρ)` with
  `R̄ = constantReproduction γ T Ĩ(0) Ĩ(T) ∈ (0, R₀]`. `isEdgeSolution_constantRestriction` and
  `constantRestriction_terminal` (for `Ĩ₀, Ĩ⋆ > 0`, `γ T ≠ 0`, `R₀ ≠ 0`) show that the constant
  restriction `R₀ / R̄` reaches the same level `Ĩ⋆`.
* `mul_cost_le_integral_of_le_initial` (Corollary 1): under the same hypotheses with `R₀ ≥ 1` in
  place of `R₀ > 0` and with `Ĩ(T) ≤ Ĩ(0)`, the cost is at least `T C(R₀)`, the cost of
  `ρ ≡ R₀`, which keeps `Ĩ` constant (`isEdgeSolution_basicReproductionNumber`, `R₀ ≠ 0`).
* `const_isDelayedFeedbackSolution_iff`: for `γ ≠ 0`, `R₀ > 1`, `σ, λ_C > 0` and `c > 0`, the
  constant `c` solves the delayed feedback equation iff `c = Ĩ⋆ = R₀ λ_C / σ`.
* `hasDerivAt_feedbackField_current`, `hasDerivAt_feedbackField_delayed`: for `R₀ > 1` and
  `σ, λ_C > 0`, the linearization at `Ĩ⋆` is `η'(t) = -γ η(t - d)` (Eq. (9)).
* `IsDelayedFeedbackSolution.isWrightSolution_log`: for `R₀, σ, λ_C > 0`, `d ≥ 0` and a solution
  with `σ Ĩ ≥ λ_C` on `[-d, ∞)`, `log (Ĩ⋆ / Ĩ)` solves Wright's equation.
* `delayedFeedback_locallyStable_of_mul_lt`: for `γ > 0`, `R₀ > 1`, `σ, λ_C > 0`, `d > 0` and
  `γ d < √5 - 1`, the equilibrium `Ĩ⋆` is locally asymptotically stable.
* `charFun_roots_of_mul_lt`, `charFun_roots_of_lt_mul`, `charFun_roots_of_mul_eq`: for
  `γ > 0`, the roots of `z + γ e^{-z d} = 0` lie in the open left half-plane when `d ≥ 0` and
  `γ d < π / 2`, include one with positive real part when `γ d > π / 2`, and lie in the closed
  left half-plane and include `± i γ` when `γ d = π / 2` (Theorem 1, characteristic equation).
* `expDelayTransform_eq`, `shiftedExpDelayTransform_eq`: for `Re z > -δ`, the transforms are
  `δ / (δ + z)` and `δ e^{-z d} / (δ + z)`.
* `re_neg_of_expDelay_root`, `re_neg_of_shiftedExpDelay_root`,
  `shiftedExpDelay_root_criticalDelay`: for `γ, δ > 0`, every root of `z + γ 𝔉_d(z) = 0` with
  `Re z > -δ` has negative real part for the exponential kernel and for the shifted kernel with
  `0 ≤ d < d⋆`, and `± i ω⋆` are roots for the shifted kernel with `d = d⋆` (Corollaries 2
  and 3, characteristic equation).
* `IsHospitalEquilibrium.restriction_eq`, `IsHospitalEquilibrium.hospitalTotal_eq`,
  `IsHospitalEquilibrium.icuTotal_eq` (Proposition 3): at an equilibrium with `Ĩ ≠ 0`, for
  `γ, φ, τ ≠ 0`, `E[r], E[r²] ≠ 0` and a nonzero restriction value, the restriction is `R₀`,
  `Iᵢ = Ĩ rᵢ fᵢ / E[r²]`, and the totals are given by Eq. (13).
* `weightedInfected_eq_min`: for `a, b > 0`, strictly monotone `ρ_H`, `ρ_T` on `[0, H_max]`,
  `[0, T_max]` with preimages `h_H`, `h_T` of `R₀` there, and `a Ĩ`, `b Ĩ` in those intervals
  with `max (ρ_H (a Ĩ)) (ρ_T (b Ĩ)) = R₀`, `Ĩ = min (h_H / a) (h_T / b)`.
* `hospitalCharPoly_roots`, `icuCharPoly_roots_iff`, `icuCharPoly_root_of_eq`: for `φ, K > 0`,
  the roots of `z (z + φ) + K` have negative real part; for `φ, τ, K > 0`, those of
  `z (z + φ) (z + τ) + K` do iff `K < (φ + τ) φ τ`; for `φ, τ ≥ 0` and `K = (φ + τ) φ τ`,
  `i √(φ τ)` is a root (Theorem 3, characteristic polynomials).

## Scope

The stability statements of Theorems 1–3 for the nonlinear controlled systems are stated in
`WantedExt.Biology.Epidemiology.InfectionRateFeedbackWanted`; this file proves the
characteristic-equation statements they rest on and, for `γ d < √5 - 1`, the stability half of
Theorem 1. Theorem 2 for a general delay density and the instability half of Corollary 3 are not
formalized here.

## References

* F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a controlled
  pandemic: the COVID-19 case", arXiv:2207.03280; published in IEEE Transactions on Network
  Science and Engineering 11 (2024) 2314–2331, doi:10.1109/TNSE.2023.3343807.
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Domains.Biology.Epidemiology.InfectionRateFeedback

variable {ι : Type*} [Fintype ι]

/-! ### The activity-structured population -/

/-- **Mean activity.** `E[r] = ∑ᵢ fᵢ rᵢ` for type fractions `f` and activity levels `r`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-A,
Proposition 1. -/
def meanActivity (f r : ι → ℝ) : ℝ := ∑ i, f i * r i

/-- **Second activity moment.** `E[r²] = ∑ᵢ fᵢ rᵢ ^ 2`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-A, Proposition 1. -/
def secondActivityMoment (f r : ι → ℝ) : ℝ := ∑ i, f i * r i ^ 2

/-- **Basic reproduction number of the activity-structured model.**
`R₀ = (σ / γ) (E[r²] / E[r])` for transmission rate `σ` and recovery rate `γ`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV, Eq. (6),
and Section IV-A, Proposition 1. -/
noncomputable def basicReproductionNumber (σ γ : ℝ) (f r : ι → ℝ) : ℝ :=
  σ / γ * (secondActivityMoment f r / meanActivity f r)

/-- **Activity-weighted infected count.** `Ĩ = ∑ᵢ rᵢ Iᵢ`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section II, Eq. (1), and
Section IV-A, Proposition 1. -/
def weightedInfected (r I : ι → ℝ) : ℝ := ∑ i, r i * I i

/-- **Edge equation.** Let `γ ≠ 0`, `N ≠ 0` and `E[r] ≠ 0`. If at time `t` every infected
compartment has derivative `Iᵢ' = (σ / ρ) Ĩ rᵢ N fᵢ / ∑ⱼ rⱼ N fⱼ - γ Iᵢ` (the infection equation
with susceptibles `Sᵢ = N fᵢ`), then `Ĩ' = γ (R₀ / ρ - 1) Ĩ` at `t`, with
`R₀ = basicReproductionNumber σ γ f r`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section II, Eq. (1), and Section IV,
Eq. (6). -/
theorem hasDerivAt_weightedInfected {σ γ N ρ t : ℝ} {f r : ι → ℝ} {I : ℝ → ι → ℝ}
    (hγ : γ ≠ 0) (hN : N ≠ 0) (hm : meanActivity f r ≠ 0)
    (hI : ∀ i, HasDerivAt (fun s => I s i)
      (σ / ρ * weightedInfected r (I t) * (r i * (N * f i)) / (∑ j, r j * (N * f j)) -
        γ * I t i) t) :
    HasDerivAt (fun s => weightedInfected r (I s))
      (γ * (basicReproductionNumber σ γ f r / ρ - 1) * weightedInfected r (I t)) t := by
  have h : HasDerivAt (fun s => weightedInfected r (I s)) _ t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hI i).const_mul (r i)
  have hS : ∑ j, r j * (N * f j) = N * meanActivity f r := by
    rw [meanActivity, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  convert h using 1
  set A := σ / ρ * weightedInfected r (I t)
  have hsum : ∑ i, r i * (A * (r i * (N * f i)) / (∑ j, r j * (N * f j)) - γ * I t i) =
      A * N / (N * meanActivity f r) * secondActivityMoment f r -
        γ * weightedInfected r (I t) := by
    rw [hS, secondActivityMoment, weightedInfected, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, basicReproductionNumber]
  simp only [A]
  field_simp

/-! ### Cost-optimal constant reproduction number -/

/-- **Carathéodory solution of the edge equation.** On `[0, T]`, `t ↦ γ (R₀ / ρ t - 1) Ĩ t` is
interval integrable and `Ĩ t = Ĩ 0 + ∫₀ᵗ γ (R₀ / ρ s - 1) Ĩ s ds` for every `t ∈ [0, T]`. The
restriction path `ρ` need not be continuous.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV, Eq. (6). -/
structure IsEdgeSolution (γ R0 : ℝ) (ρ I : ℝ → ℝ) (T : ℝ) : Prop where
  intervalIntegrable : IntervalIntegrable (fun s => γ * (R0 / ρ s - 1) * I s) volume 0 T
  eq_add_integral : ∀ t ∈ Icc 0 T, I t = I 0 + ∫ s in 0..t, γ * (R0 / ρ s - 1) * I s

/-- **Optimal constant effective reproduction number.**
`constantReproduction γ T I₀ I⋆ = 1 + log (I⋆ / I₀) / (γ T)`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-A,
Proposition 1, Eq. (7). -/
noncomputable def constantReproduction (γ T I0 Istar : ℝ) : ℝ :=
  1 + log (Istar / I0) / (γ * T)

/-- The growth rate `γ (R₀ / ρ - 1)` is interval integrable on `[0, T]` for a measurable
restriction path with `ρ ≥ 1` on `[0, T]`. -/
private theorem intervalIntegrable_rate {γ R0 T : ℝ} {ρ : ℝ → ℝ} (hT : 0 ≤ T)
    (hρm : Measurable ρ) (hρ : ∀ t ∈ Icc 0 T, 1 ≤ ρ t) :
    IntervalIntegrable (fun s => γ * (R0 / ρ s - 1)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  refine Measure.integrableOn_of_bounded (M := |γ| * (|R0| + 1)) (by simp)
    (measurable_const.mul ((measurable_const.div hρm).sub measurable_const)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_))
  have h1 := hρ s ⟨hs.1.le, hs.2⟩
  rw [Real.norm_eq_abs, abs_mul]
  gcongr
  calc |R0 / ρ s - 1| ≤ |R0 / ρ s| + |1| := abs_sub _ _
    _ ≤ |R0| + 1 := by
      rw [abs_div, abs_one, abs_of_pos (show 0 < ρ s by linarith)]
      gcongr
      exact div_le_self (abs_nonneg R0) h1

/-- **Explicit solution of the edge equation.** Let `ρ` be measurable with `ρ ≥ 1` on
`[0, T]`, and let `Ĩ` solve the edge equation on `[0, T]` with `Ĩ(0) ≠ 0`. Then
`Ĩ(t) = Ĩ(0) exp (γ ∫₀ᵗ (R₀ / ρ - 1))` for every `t ∈ [0, T]`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-A, proof of
Proposition 1. -/
theorem IsEdgeSolution.eq_mul_exp {γ R0 T : ℝ} {ρ I : ℝ → ℝ} (hI : IsEdgeSolution γ R0 ρ I T)
    (hρm : Measurable ρ) (hρ : ∀ t ∈ Icc 0 T, 1 ≤ ρ t) (hI0 : I 0 ≠ 0) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    I t = I 0 * exp (∫ s in 0..t, γ * (R0 / ρ s - 1)) := by
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc le_rfl ht.2
  have ha : IntervalIntegrable (fun s => γ * (R0 / ρ s - 1)) volume 0 t :=
    (intervalIntegrable_rate (ht.1.trans ht.2) hρm hρ).mono_set hsub
  have hay : IntervalIntegrable (fun s => γ * (R0 / ρ s - 1) * (I s / I 0)) volume 0 t := by
    have := (hI.intervalIntegrable.mono_set hsub).div_const (I 0)
    simpa only [mul_div_assoc] using this
  have hy : ∀ s ∈ Icc 0 t, I s / I 0 = 1 + ∫ u in 0..s, γ * (R0 / ρ u - 1) * (I u / I 0) := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    rw [hI.eq_add_integral s hsT]
    have : ∫ u in 0..s, γ * (R0 / ρ u - 1) * (I u / I 0) =
        (∫ u in 0..s, γ * (R0 / ρ u - 1) * I u) / I 0 := by
      rw [← intervalIntegral.integral_div]
      exact intervalIntegral.integral_congr fun u _ => by simp only [mul_div_assoc]
    rw [this]
    field_simp
  have := ProbabilityTheory.eq_exp_integral_of_eq_one_add_integral ht.1 ha hay hy
  field_simp at this
  linarith [this]

/-- Auxiliary: `x ↦ C (R₀ / x)` is convex and antitone on `(0, R₀]` when `C` is convex and
monotone on `[1, ∞)`. -/
private theorem convexOn_comp_div {C : ℝ → ℝ} {R0 : ℝ} (hR0 : 0 < R0)
    (hC : ConvexOn ℝ (Ici 1) C) (hCm : MonotoneOn C (Ici 1)) :
    ConvexOn ℝ (Ioc 0 R0) (fun x => C (R0 / x)) ∧ AntitoneOn (fun x => C (R0 / x)) (Ioc 0 R0) := by
  have hge : ∀ x ∈ Ioc 0 R0, (1 : ℝ) ≤ R0 / x := fun x hx =>
    (one_le_div hx.1).2 hx.2
  refine ⟨⟨convex_Ioc 0 R0, fun x hx y hy a b ha hb hab => ?_⟩, fun x hx y hy hxy => ?_⟩
  · have hinv := (convexOn_zpow (-1)).2 (x := x) (y := y) hx.1 hy.1 ha hb hab
    simp only [zpow_neg, zpow_one, smul_eq_mul] at hinv
    have hm : a * x + b * y ∈ Ioc 0 R0 := (convex_Ioc 0 R0) hx hy ha hb hab
    have h1 : R0 / (a * x + b * y) ≤ a * (R0 / x) + b * (R0 / y) := by
      have := mul_le_mul_of_nonneg_left hinv hR0.le
      simpa only [div_eq_mul_inv, mul_add, mul_left_comm] using this
    have hmem : a * (R0 / x) + b * (R0 / y) ∈ Ici (1 : ℝ) :=
      (convex_Ici (1 : ℝ)) (hge x hx) (hge y hy) ha hb hab
    calc C (R0 / (a • x + b • y)) = C (R0 / (a * x + b * y)) := by simp only [smul_eq_mul]
      _ ≤ C (a * (R0 / x) + b * (R0 / y)) := hCm (hge _ hm) hmem h1
      _ ≤ a • C (R0 / x) + b • C (R0 / y) := by
        simpa only [smul_eq_mul] using hC.2 (hge x hx) (hge y hy) ha hb hab
  · exact hCm (hge y hy) (hge x hx) (div_le_div_of_nonneg_left hR0.le hx.1 hxy)

/-- **Cost lower bound under a terminal target (Proposition 1).** Let `γ, R₀, T > 0`, let the
economic cost `C` be convex and monotone on `[1, ∞)`, let the restriction path `ρ` be
measurable with `ρ ≥ 1` on `[0, T]` and `C ∘ ρ` interval integrable on `[0, T]`, and let `Ĩ`
solve the edge equation on `[0, T]` with `Ĩ(0) > 0`. Then the total cost satisfies
`T C(R₀ / R̄) ≤ ∫₀ᵀ C(ρ(t)) dt` with `R̄ = constantReproduction γ T Ĩ(0) Ĩ(T)`, and
`0 < R̄ ≤ R₀`, so `R₀ / R̄ ≥ 1` is an admissible constant restriction.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-A, Proposition 1 and its
proof, Eq. (7). -/
theorem mul_cost_le_integral {γ R0 T : ℝ} {C ρ I : ℝ → ℝ} (hγ : 0 < γ) (hR0 : 0 < R0)
    (hT : 0 < T) (hC : ConvexOn ℝ (Ici 1) C) (hCm : MonotoneOn C (Ici 1)) (hρm : Measurable ρ)
    (hρ : ∀ t ∈ Icc 0 T, 1 ≤ ρ t) (hCi : IntervalIntegrable (fun t => C (ρ t)) volume 0 T)
    (hI : IsEdgeSolution γ R0 ρ I T) (hI0 : 0 < I 0) :
    0 < constantReproduction γ T (I 0) (I T) ∧ constantReproduction γ T (I 0) (I T) ≤ R0 ∧
      T * C (R0 / constantReproduction γ T (I 0) (I T)) ≤ ∫ t in 0..T, C (ρ t) := by
  set Rr : ℝ → ℝ := fun t => R0 / ρ t with hRr
  have hRmem : ∀ t ∈ Icc 0 T, Rr t ∈ Ioc 0 R0 := fun t ht => by
    have h1 := hρ t ht
    exact ⟨div_pos hR0 (by linarith), div_le_self hR0.le h1⟩
  have hRi : IntervalIntegrable Rr volume 0 T := by
    have h := (intervalIntegrable_rate (γ := 1) (R0 := R0) hT.le hρm hρ).add
      (intervalIntegrable_const (c := (1 : ℝ)))
    refine h.congr fun t _ => ?_
    simp [hRr]
  -- the time average of `Rr` is `R̄`
  have hexp := hI.eq_mul_exp hρm hρ hI0.ne' ⟨hT.le, le_rfl⟩
  have hint : ∫ s in 0..T, γ * (R0 / ρ s - 1) = γ * ((∫ s in 0..T, Rr s) - T) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hRi
      intervalIntegrable_const]
    simp [hRr]
  have hq : I T / I 0 = exp (γ * ((∫ s in 0..T, Rr s) - T)) := by
    rw [hexp, hint]
    field_simp
  have havg : (∫ s in 0..T, Rr s) / T = constantReproduction γ T (I 0) (I T) := by
    rw [constantReproduction, hq, log_exp]
    field_simp
    ring
  have hpos : 0 < ∫ s in 0..T, Rr s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hRi
      (fun t ht => (hRmem t ⟨ht.1.le, ht.2.le⟩).1) hT
  have hle : ∫ s in 0..T, Rr s ≤ T * R0 := by
    have := intervalIntegral.integral_mono_on hT.le hRi intervalIntegrable_const
      (fun t ht => (hRmem t ht).2)
    simpa [mul_comm] using this
  obtain ⟨hcv, hanti⟩ := convexOn_comp_div hR0 hC hCm
  have hfi : IntervalIntegrable (fun t => C (R0 / Rr t)) volume 0 T := by
    refine hCi.congr fun t ht => ?_
    rw [uIoc_of_le hT.le] at ht
    have h1 := hρ t ⟨ht.1.le, ht.2⟩
    simp only [hRr]
    rw [div_div_cancel₀ hR0.ne']
  have hJ := MetaMathlibExt.ConvexAntitone.mul_le_intervalIntegral_comp_of_convexOn_antitoneOn_Ioc
    hT hcv hanti hRmem hRi hfi
  rw [havg] at hJ
  refine ⟨by rw [← havg]; positivity, by rw [← havg, div_le_iff₀ hT]; linarith, ?_⟩
  refine hJ.trans (le_of_eq (intervalIntegral.integral_congr fun t ht => ?_))
  rw [uIcc_of_le hT.le] at ht
  have h1 := hρ t ht
  simp only [hRr]
  rw [div_div_cancel₀ hR0.ne']

/-- **The constant restriction gives an explicit solution.** For every constant restriction
`ρ ≡ c`, every horizon `T` and every initial value `Ĩ₀`, the path
`t ↦ Ĩ₀ exp (γ (R₀ / c - 1) t)` solves the edge equation on `[0, T]`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-A, Proposition 1. -/
theorem isEdgeSolution_constantRestriction {γ R0 T c I0 : ℝ} :
    IsEdgeSolution γ R0 (fun _ => c) (fun t => I0 * exp (γ * (R0 / c - 1) * t)) T := by
  have hd : ∀ x, HasDerivAt (fun t => I0 * exp (γ * (R0 / c - 1) * t))
      (γ * (R0 / c - 1) * (I0 * exp (γ * (R0 / c - 1) * x))) x := by
    intro x
    have := ((hasDerivAt_id' x).const_mul (γ * (R0 / c - 1))).exp.const_mul I0
    convert this using 1
    ring
  have hcont : Continuous fun t => γ * (R0 / c - 1) * (I0 * exp (γ * (R0 / c - 1) * t)) := by
    fun_prop
  refine ⟨hcont.intervalIntegrable 0 T, fun t _ => ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hcont.intervalIntegrable 0 t)]
  simp

/-- **Terminal value of the constant restriction.** Let `Ĩ₀, Ĩ⋆ > 0`, `γ T ≠ 0` and `R₀ ≠ 0`, and
let `R̄ = constantReproduction γ T Ĩ₀ Ĩ⋆`. With the constant restriction `c = R₀ / R̄`, the
effective reproduction number is `R₀ / c = R̄` and
`Ĩ₀ exp (γ (R₀ / c - 1) T) = Ĩ⋆`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-A, Proposition 1 and
Eq. (7). -/
theorem constantRestriction_terminal {γ R0 T I0 Istar : ℝ} (hI0 : 0 < I0) (hIs : 0 < Istar)
    (hγT : γ * T ≠ 0) (hR0 : R0 ≠ 0) :
    R0 / (R0 / constantReproduction γ T I0 Istar) = constantReproduction γ T I0 Istar ∧
      I0 * exp (γ * (R0 / (R0 / constantReproduction γ T I0 Istar) - 1) * T) = Istar := by
  have h1 : R0 / (R0 / constantReproduction γ T I0 Istar) = constantReproduction γ T I0 Istar :=
    div_div_cancel₀ hR0
  refine ⟨h1, ?_⟩
  rw [h1, constantReproduction]
  have : γ * (1 + log (Istar / I0) / (γ * T) - 1) * T = log (Istar / I0) := by
    rw [show γ * (1 + log (Istar / I0) / (γ * T) - 1) * T =
      (γ * T) * (log (Istar / I0) / (γ * T)) by ring, mul_div_cancel₀ _ hγT]
  rw [this, exp_log (div_pos hIs hI0)]
  field_simp

/-- **Keeping the effective reproduction number at one (Corollary 1).** Let `γ > 0`, `R₀ ≥ 1`,
`T > 0`, let `C` be convex and monotone on `[1, ∞)`, let `ρ` be measurable with `ρ ≥ 1` on
`[0, T]` and `C ∘ ρ` interval integrable on `[0, T]`, and let `Ĩ` solve the edge equation on
`[0, T]` with `Ĩ(0) > 0` and `Ĩ(T) ≤ Ĩ(0)`. Then the total cost is at least `T C(R₀)`, the
cost of the constant restriction `ρ ≡ R₀` (effective reproduction number `1`).

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-A, Corollary 1. -/
theorem mul_cost_le_integral_of_le_initial {γ R0 T : ℝ} {C ρ I : ℝ → ℝ} (hγ : 0 < γ)
    (hR0 : 1 ≤ R0) (hT : 0 < T) (hC : ConvexOn ℝ (Ici 1) C) (hCm : MonotoneOn C (Ici 1))
    (hρm : Measurable ρ) (hρ : ∀ t ∈ Icc 0 T, 1 ≤ ρ t)
    (hCi : IntervalIntegrable (fun t => C (ρ t)) volume 0 T) (hI : IsEdgeSolution γ R0 ρ I T)
    (hI0 : 0 < I 0) (hIT : I T ≤ I 0) :
    T * C R0 ≤ ∫ t in 0..T, C (ρ t) := by
  obtain ⟨hpos, -, hbound⟩ :=
    mul_cost_le_integral hγ (by linarith) hT hC hCm hρm hρ hCi hI hI0
  have hR1 : constantReproduction γ T (I 0) (I T) ≤ 1 := by
    rw [constantReproduction]
    have hITpos : 0 < I T := by
      rw [hI.eq_mul_exp hρm hρ hI0.ne' ⟨hT.le, le_rfl⟩]
      positivity
    have : log (I T / I 0) ≤ 0 :=
      log_nonpos (div_nonneg hITpos.le hI0.le) ((div_le_one hI0).2 hIT)
    have : log (I T / I 0) / (γ * T) ≤ 0 := div_nonpos_of_nonpos_of_nonneg this (by positivity)
    linarith
  have hge : R0 ≤ R0 / constantReproduction γ T (I 0) (I T) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have := hCm (show R0 ∈ Ici (1 : ℝ) from hR0) (show R0 / _ ∈ Ici (1 : ℝ) from hR0.trans hge) hge
  nlinarith

/-- **The unit-reproduction restriction keeps the level constant.** With the constant
restriction `ρ ≡ R₀` (`R₀ ≠ 0`), the constant path `Ĩ ≡ Ĩ₀` solves the edge equation on
`[0, T]` for every `T`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-A, Corollary 1 and its
proof. -/
theorem isEdgeSolution_basicReproductionNumber {γ R0 T I0 : ℝ} (hR0 : R0 ≠ 0) :
    IsEdgeSolution γ R0 (fun _ => R0) (fun _ => I0) T := by
  refine ⟨?_, fun t _ => ?_⟩
  · simp [div_self hR0]
  · simp [div_self hR0]

/-! ### Delayed feedback on new infections -/

/-- **Restriction from the delayed new-infection rate.**
`delayedRestriction σ λ_C v = max 1 (σ v / λ_C)`, the restriction `max {1, λ_U / λ_C}` for the
target rate `λ_C` and the unrestricted new-infection rate `λ_U = σ v`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section II
(definition of `λ_U`) and Section IV-B, Theorem 1. -/
noncomputable def delayedRestriction (σ lamC v : ℝ) : ℝ := max 1 (σ * v / lamC)

/-- **Solution of the delayed feedback equation.** `Ĩ` solves
`Ĩ'(t) = γ (R₀ / ρ(t) - 1) Ĩ(t)` with `ρ(t) = delayedRestriction σ λ_C (Ĩ(t - d))` and history
`φ` on `[-d, 0]`: `Ĩ = φ` on `[-d, 0]`, `Ĩ` is continuous on `[-d, ∞)`, and at every `t ≥ 0`
the right derivative of `Ĩ` is `γ (R₀ / delayedRestriction σ λ_C (Ĩ(t - d)) - 1) Ĩ(t)`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV, Eq. (6),
and Section IV-B, Theorem 1. -/
structure IsDelayedFeedbackSolution (γ R0 σ lamC d : ℝ) (φ I : ℝ → ℝ) : Prop where
  eqOn_history : EqOn I φ (Icc (-d) 0)
  continuousOn : ContinuousOn I (Ici (-d))
  hasDerivWithinAt : ∀ t, 0 ≤ t →
    HasDerivWithinAt I (γ * (R0 / delayedRestriction σ lamC (I (t - d)) - 1) * I t) (Ici t) t

/-- **Equilibrium of the delayed feedback.** `Ĩ⋆ = R₀ λ_C / σ`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, proof of
Theorem 1. -/
noncomputable def feedbackEquilibrium (R0 σ lamC : ℝ) : ℝ := R0 * lamC / σ

/-- **Equilibrium in terms of the activity moments.** If `R₀ = basicReproductionNumber σ γ f r`
and `σ ≠ 0`, then `Ĩ⋆ = (λ_C / γ) E[r²] / E[r]`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, proof of Theorem 1. -/
theorem feedbackEquilibrium_basicReproductionNumber {σ γ lamC : ℝ} {f r : ι → ℝ}
    (hσ : σ ≠ 0) :
    feedbackEquilibrium (basicReproductionNumber σ γ f r) σ lamC =
      lamC / γ * (secondActivityMoment f r / meanActivity f r) := by
  rw [feedbackEquilibrium, basicReproductionNumber]
  field_simp

/-- **Constant solutions of the delayed feedback.** Let `γ ≠ 0`, `R₀ > 1`, `σ, λ_C > 0` and
`c > 0`. The constant function `c` (with constant history `c`) solves the delayed feedback
equation iff `c = Ĩ⋆ = R₀ λ_C / σ`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, proof of Theorem 1,
Eq. (8). -/
theorem const_isDelayedFeedbackSolution_iff {γ R0 σ lamC d c : ℝ} (hγ : γ ≠ 0) (hR0 : 1 < R0)
    (hσ : 0 < σ) (hlam : 0 < lamC) (hc : 0 < c) :
    IsDelayedFeedbackSolution γ R0 σ lamC d (fun _ => c) (fun _ => c) ↔
      c = feedbackEquilibrium R0 σ lamC := by
  constructor
  · intro h
    have h0 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (h.hasDerivWithinAt 0 le_rfl)
      (hasDerivWithinAt_const 0 _ c)
    have h1 : R0 / delayedRestriction σ lamC c - 1 = 0 := by
      rcases mul_eq_zero.1 h0 with h2 | h2
      · exact (mul_eq_zero.1 h2).resolve_left hγ
      · exact absurd h2 hc.ne'
    have hpos : 0 < delayedRestriction σ lamC c := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h2 : delayedRestriction σ lamC c = R0 := by
      field_simp at h1; linarith
    have h3 : σ * c / lamC = R0 := by
      rw [delayedRestriction] at h2
      rcases le_total 1 (σ * c / lamC) with h4 | h4
      · rwa [max_eq_right h4] at h2
      · rw [max_eq_left h4] at h2; linarith
    rw [feedbackEquilibrium, ← h3]
    field_simp
  · intro h
    refine ⟨fun _ _ => rfl, continuousOn_const, fun t _ => ?_⟩
    have h2 : delayedRestriction σ lamC c = R0 := by
      rw [delayedRestriction, h, feedbackEquilibrium]
      have : σ * (R0 * lamC / σ) / lamC = R0 := by field_simp
      rw [this, max_eq_right hR0.le]
    convert hasDerivWithinAt_const t (Ici t) c using 1
    rw [h2, div_self (by linarith : R0 ≠ 0)]
    ring

/-- **The delayed feedback field.**
`feedbackField γ R₀ σ λ_C u v = γ (R₀ / max 1 (σ v / λ_C) - 1) u`, the right-hand side of the
delayed feedback equation at current value `u = Ĩ(t)` and delayed value `v = Ĩ(t - d)`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B,
Theorem 1, and Eq. (6). -/
noncomputable def feedbackField (γ R0 σ lamC u v : ℝ) : ℝ :=
  γ * (R0 / delayedRestriction σ lamC v - 1) * u

/-- **Linearization in the current value.** For `R₀ > 1` and `σ, λ_C > 0`, the derivative of
`u ↦ feedbackField γ R₀ σ λ_C u Ĩ⋆` at `u = Ĩ⋆` is `0`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, proof of Theorem 1,
Eq. (9). -/
theorem hasDerivAt_feedbackField_current {γ R0 σ lamC : ℝ} (hR0 : 1 < R0) (hσ : 0 < σ)
    (hlam : 0 < lamC) :
    HasDerivAt (fun u => feedbackField γ R0 σ lamC u (feedbackEquilibrium R0 σ lamC)) 0
      (feedbackEquilibrium R0 σ lamC) := by
  have h2 : delayedRestriction σ lamC (feedbackEquilibrium R0 σ lamC) = R0 := by
    rw [delayedRestriction, feedbackEquilibrium]
    have : σ * (R0 * lamC / σ) / lamC = R0 := by field_simp
    rw [this, max_eq_right hR0.le]
  simp only [feedbackField, h2, div_self (by linarith : R0 ≠ 0), sub_self, mul_zero, zero_mul]
  exact hasDerivAt_const _ _

/-- **Linearization in the delayed value.** For `R₀ > 1` and `σ, λ_C > 0`, the derivative of
`v ↦ feedbackField γ R₀ σ λ_C Ĩ⋆ v` at `v = Ĩ⋆` is `-γ`. Together with
`hasDerivAt_feedbackField_current`, the linearization of the delayed feedback equation at `Ĩ⋆`
is `η'(t) = -γ η(t - d)`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, proof of Theorem 1,
Eq. (9). -/
theorem hasDerivAt_feedbackField_delayed {γ R0 σ lamC : ℝ} (hR0 : 1 < R0) (hσ : 0 < σ)
    (hlam : 0 < lamC) :
    HasDerivAt (fun v => feedbackField γ R0 σ lamC (feedbackEquilibrium R0 σ lamC) v) (-γ)
      (feedbackEquilibrium R0 σ lamC) := by
  set E := feedbackEquilibrium R0 σ lamC with hE
  have hEpos : 0 < E := by rw [hE, feedbackEquilibrium]; positivity
  -- near `E`, the restriction is `σ v / λ_C`
  have hev : ∀ᶠ v in 𝓝 E, feedbackField γ R0 σ lamC E v = γ * (R0 * lamC / (σ * v) - 1) * E := by
    have hlt : lamC / σ < E := by
      rw [hE, feedbackEquilibrium, div_lt_div_iff_of_pos_right hσ]
      nlinarith
    filter_upwards [lt_mem_nhds hlt] with v hv
    have hv0 : 0 < v := lt_trans (by positivity) hv
    have h1 : 1 ≤ σ * v / lamC := by
      rw [one_le_div hlam]
      rw [div_lt_iff₀ hσ] at hv
      linarith
    rw [feedbackField, delayedRestriction, max_eq_right h1]
    congr 2
    field_simp
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hd : HasDerivAt (fun v => γ * (R0 * lamC / (σ * v) - 1) * E)
      (γ * (-(R0 * lamC * σ) / (σ * E) ^ 2) * E) E := by
    have h1 : HasDerivAt (fun v => σ * v) σ E := by
      simpa using (hasDerivAt_id E).const_mul σ
    have h2 := (h1.inv (by positivity)).const_mul (R0 * lamC)
    have h3 := ((h2.sub_const 1).const_mul γ).mul_const E
    convert h3 using 1
    · ext v; simp [div_eq_mul_inv]
    · field_simp
  convert hd using 1
  rw [hE, feedbackEquilibrium]
  field_simp

/-- **Wright's equation beyond the restriction threshold.** Let `R₀ > 0`, `σ > 0`, `λ_C > 0` and
`d ≥ 0`, let `Ĩ` solve the delayed feedback equation, and let `σ Ĩ(s) ≥ λ_C` (so `Ĩ(s) > 0` and the
restriction is `σ Ĩ(s) / λ_C`) for every `s ≥ -d`. Then `y = log (Ĩ⋆ / Ĩ)` solves Wright's
equation `y'(t) = -γ (e^{y(t - d)} - 1)` in the sense of
`MathlibExt.Biology.Dynamics.DelayedLogistic.IsWrightSolution`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, proof of Theorem 1,
Eq. (8). -/
theorem IsDelayedFeedbackSolution.isWrightSolution_log {γ R0 σ lamC d : ℝ} {φ I : ℝ → ℝ}
    (hR0 : 0 < R0) (hσ : 0 < σ) (hlam : 0 < lamC) (hd : 0 ≤ d)
    (hI : IsDelayedFeedbackSolution γ R0 σ lamC d φ I)
    (habove : ∀ s, -d ≤ s → lamC ≤ σ * I s) :
    MathlibExt.Biology.Dynamics.DelayedLogistic.IsWrightSolution γ d
      (fun t => log (feedbackEquilibrium R0 σ lamC / I t)) := by
  have hpos : ∀ s, -d ≤ s → 0 < I s := fun s hs => by
    have := habove s hs
    by_contra h
    push Not at h
    nlinarith
  have hE : 0 < feedbackEquilibrium R0 σ lamC := by rw [feedbackEquilibrium]; positivity
  refine ⟨?_, fun t ht => ?_⟩
  · exact (continuousOn_const.div hI.continuousOn fun s hs => (hpos s hs).ne').log
      fun s hs => (div_pos hE (hpos s hs)).ne'
  · have hIt := hpos t (by linarith)
    have hId := hpos (t - d) (by linarith)
    have h1 : 1 ≤ σ * I (t - d) / lamC := by
      rw [one_le_div hlam]; exact habove (t - d) (by linarith)
    have h := (((hI.hasDerivWithinAt t ht).inv hIt.ne').const_mul
      (feedbackEquilibrium R0 σ lamC)).log (mul_pos hE (inv_pos.2 hIt)).ne'
    simp only [Pi.inv_apply] at h
    have hfun : (fun s => log (feedbackEquilibrium R0 σ lamC / I s)) =
        fun s => log (feedbackEquilibrium R0 σ lamC * (I s)⁻¹) := by
      funext s; rw [div_eq_mul_inv]
    rw [hfun]
    convert h using 1
    rw [delayedRestriction, max_eq_right h1, exp_log (div_pos hE hId), feedbackEquilibrium]
    field_simp

/-- For `d > 0`, two solutions of the delayed feedback equation with the same history agree on
`[-d, ∞)` (method of steps). -/
private theorem IsDelayedFeedbackSolution.eqOn {γ R0 σ lamC d : ℝ} {φ I J : ℝ → ℝ} (hd : 0 < d)
    (hI : IsDelayedFeedbackSolution γ R0 σ lamC d φ I)
    (hJ : IsDelayedFeedbackSolution γ R0 σ lamC d φ J) : EqOn I J (Ici (-d)) := by
  -- the growth coefficient is bounded by `|γ| (|R₀| + 1)`
  have hbound : ∀ v, |γ * (R0 / delayedRestriction σ lamC v - 1)| ≤ |γ| * (|R0| + 1) := by
    intro v
    have h1 : 1 ≤ delayedRestriction σ lamC v := le_max_left _ _
    rw [abs_mul]
    gcongr
    calc |R0 / delayedRestriction σ lamC v - 1|
        ≤ |R0 / delayedRestriction σ lamC v| + |1| := abs_sub _ _
      _ ≤ |R0| + 1 := by
        rw [abs_div, abs_one, abs_of_pos (show 0 < delayedRestriction σ lamC v by linarith)]
        gcongr
        exact div_le_self (abs_nonneg R0) h1
  set Kn : NNReal := ⟨|γ| * (|R0| + 1), by positivity⟩
  have step : ∀ n : ℕ, EqOn I J (Icc (-d) (n * d)) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp only [Nat.cast_zero, zero_mul] at ht
      rw [hI.eqOn_history ht, hJ.eqOn_history ht]
    | succ n ih =>
      intro t ht
      rcases le_total t (n * d) with htn | htn
      · exact ih ⟨ht.1, htn⟩
      have hn0 : (0 : ℝ) ≤ n * d := by positivity
      have hode : EqOn I J (Icc (n * d) ((n + 1 : ℕ) * d)) := by
        refine ODE_solution_unique_of_mem_Icc_right (K := Kn) (s := fun _ => univ)
          (v := fun t y => γ * (R0 / delayedRestriction σ lamC (I (t - d)) - 1) * y)
          (fun t _ => ?_) (hI.continuousOn.mono ?_) (fun t ht => ?_) (fun _ _ => mem_univ _)
          (hJ.continuousOn.mono ?_) (fun t ht => ?_) (fun _ _ => mem_univ _)
          (ih ⟨by linarith, le_rfl⟩)
        · refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y => ?_)
          rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_right (hbound _) (abs_nonneg _)
        · exact fun s hs => (show -d ≤ s by linarith [hs.1])
        · exact hI.hasDerivWithinAt t (by linarith [ht.1])
        · exact fun s hs => (show -d ≤ s by linarith [hs.1])
        · have hJt := hJ.hasDerivWithinAt t (by linarith [ht.1])
          have heq : J (t - d) = I (t - d) := by
            refine (ih ⟨by linarith [ht.1], ?_⟩).symm
            have := ht.2
            push_cast at this
            linarith
          rwa [heq] at hJt
      exact hode ⟨htn, ht.2⟩
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (t / d)
  exact step n ⟨ht, by rwa [div_le_iff₀ hd] at hn⟩

/-- **Local asymptotic stability for short delays.** Let `γ > 0`, `R₀ > 1`, `σ > 0`, `λ_C > 0`,
`d > 0` and `γ d < √5 - 1`. For every `ε > 0` there is `η > 0` such that every solution `Ĩ`
of the delayed feedback equation whose history stays within `η` of `Ĩ⋆ = R₀ λ_C / σ` on
`[-d, 0]` stays within `ε` of `Ĩ⋆` on `[-d, ∞)` and converges to `Ĩ⋆`. Here `1 / Ĩ` solves
Hutchinson's delayed logistic equation with rate `γ` and capacity `1 / Ĩ⋆` beyond the
restriction threshold, and the result follows from
`MathlibExt.Biology.Dynamics.DelayedLogistic.localAsymptoticStability`; the range
`γ d < √5 - 1` is part of the range `γ d < π / 2` of Theorem 1.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Theorem 1 and its
proof, Eq. (8). -/
theorem delayedFeedback_locallyStable_of_mul_lt {γ R0 σ lamC d : ℝ} (hγ : 0 < γ)
    (hR0 : 1 < R0) (hσ : 0 < σ) (hlam : 0 < lamC) (hd : 0 < d) (hγd : γ * d < √5 - 1) :
    ∀ ε > 0, ∃ η > 0, ∀ φ I : ℝ → ℝ, IsDelayedFeedbackSolution γ R0 σ lamC d φ I →
      (∀ s ∈ Icc (-d) 0, |φ s - feedbackEquilibrium R0 σ lamC| ≤ η) →
      (∀ t, -d ≤ t → |I t - feedbackEquilibrium R0 σ lamC| ≤ ε) ∧
        Tendsto I atTop (𝓝 (feedbackEquilibrium R0 σ lamC)) := by
  intro ε hε
  set E := feedbackEquilibrium R0 σ lamC with hEdef
  have hE : 0 < E := by rw [hEdef, feedbackEquilibrium]; positivity
  set K := E⁻¹ with hKdef
  have hK : 0 < K := inv_pos.2 hE
  set ε' := min (K / 2) (min ((R0 - 1) * K) (ε * K ^ 2 / 2)) with hε'def
  have hε' : 0 < ε' := lt_min (by positivity) (lt_min (by nlinarith) (by positivity))
  obtain ⟨δ', hδ', hstab⟩ :=
    MathlibExt.Biology.Dynamics.DelayedLogistic.localAsymptoticStability hγ hK hd hγd ε' hε'
  set η := min (E / 2) (δ' * E ^ 2 / 2) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  refine ⟨η, hη, fun φ I hI hφ => ?_⟩
  have hφpos : ∀ s ∈ Icc (-d) 0, E / 2 ≤ φ s := fun s hs => by
    have := (abs_le.1 ((hφ s hs).trans (min_le_left _ _))).1
    linarith
  have hφc : ContinuousOn φ (Icc (-d) 0) :=
    (hI.continuousOn.mono Icc_subset_Ici_self).congr fun s hs => (hI.eqOn_history hs).symm
  have hψc : ContinuousOn (fun s => (φ s)⁻¹) (Icc (-d) 0) :=
    hφc.inv₀ fun s hs => (lt_of_lt_of_le (by positivity) (hφpos s hs)).ne'
  obtain ⟨x, hx⟩ := MathlibExt.Biology.Dynamics.DelayedLogistic.exists_isSolution
    (r := γ) (K := K) hd hψc
  have hψ : ∀ s ∈ Icc (-d) 0, |(φ s)⁻¹ - K| ≤ δ' := fun s hs => by
    have h2 := hφpos s hs
    have hφ0 : 0 < φ s := lt_of_lt_of_le (by positivity) h2
    rw [hKdef, inv_sub_inv hφ0.ne' hE.ne', abs_div, abs_of_pos (mul_pos hφ0 hE), abs_sub_comm]
    rw [div_le_iff₀ (mul_pos hφ0 hE)]
    have h3 : |φ s - E| ≤ δ' * E ^ 2 / 2 := (hφ s hs).trans (min_le_right _ _)
    have h4 : E ^ 2 / 2 ≤ φ s * E := by nlinarith
    calc |φ s - E| ≤ δ' * E ^ 2 / 2 := h3
      _ = δ' * (E ^ 2 / 2) := by ring
      _ ≤ δ' * (φ s * E) := mul_le_mul_of_nonneg_left h4 hδ'.le
  obtain ⟨hclose, hlim⟩ := hstab (fun s => (φ s)⁻¹) x hx hψ
  have hxlow : ∀ t, -d ≤ t → K / 2 ≤ x t := fun t ht => by
    have := (abs_le.1 ((hclose t ht).trans (min_le_left _ _))).1
    linarith
  have hxpos : ∀ t, -d ≤ t → 0 < x t := fun t ht => lt_of_lt_of_le (by positivity) (hxlow t ht)
  have hxup : ∀ t, -d ≤ t → x t ≤ R0 * K := fun t ht => by
    have := (abs_le.1 ((hclose t ht).trans ((min_le_right _ _).trans (min_le_left _ _)))).2
    nlinarith
  -- `1 / x` solves the delayed feedback equation with history `φ`
  have hJ : IsDelayedFeedbackSolution γ R0 σ lamC d φ (fun t => (x t)⁻¹) := by
    refine ⟨fun s hs => ?_, ?_, fun t ht => ?_⟩
    · simp only [hx.eqOn_history hs, inv_inv]
    · exact hx.continuousOn.inv₀ fun s hs => (hxpos s hs).ne'
    · have hxt := hxpos t (by linarith)
      have hxd := hxpos (t - d) (by linarith)
      have h1 : 1 ≤ σ * (x (t - d))⁻¹ / lamC := by
        rw [one_le_div hlam, ← div_eq_mul_inv, le_div_iff₀ hxd]
        have := hxup (t - d) (by linarith)
        rw [hKdef, hEdef, feedbackEquilibrium] at this
        rw [le_mul_inv_iff₀ (by positivity)] at this
        field_simp at this
        nlinarith
      have h := (hx.hasDerivWithinAt t ht).inv hxt.ne'
      convert h using 1
      rw [delayedRestriction, max_eq_right h1, hKdef, hEdef, feedbackEquilibrium]
      field_simp
      ring
  have heq := hI.eqOn hd hJ
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [heq ht]
    have hxt := hxpos t ht
    have h2 := hxlow t ht
    have h3 : |x t - K| ≤ ε * K ^ 2 / 2 :=
      (hclose t ht).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hEK : E = K⁻¹ := by rw [hKdef, inv_inv]
    rw [hEK, inv_sub_inv hxt.ne' hK.ne', abs_div, abs_of_pos (mul_pos hxt hK), abs_sub_comm,
      div_le_iff₀ (mul_pos hxt hK)]
    have h4 : K ^ 2 / 2 ≤ x t * K := by nlinarith
    calc |x t - K| ≤ ε * K ^ 2 / 2 := h3
      _ = ε * (K ^ 2 / 2) := by ring
      _ ≤ ε * (x t * K) := mul_le_mul_of_nonneg_left h4 hε.le
  · have hl : Tendsto (fun t => (x t)⁻¹) atTop (𝓝 E) := by
      have := hlim.inv₀ hK.ne'
      rwa [hKdef, inv_inv] at this
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop (-d)] with t ht
    exact (heq ht).symm

/-- **Characteristic roots for short constant delays (Theorem 1).** For `γ > 0`, `d ≥ 0` and
`γ d < π / 2`, every root of `z + γ e^{-z d} = 0` (the characteristic equation of
`η'(t) = -γ η(t - d)`) has negative real part.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Theorem 1 and its
proof, Eqs. (9)–(10). -/
theorem charFun_roots_of_mul_lt {γ d : ℝ} (hγ : 0 < γ) (hd : 0 ≤ d) (hγd : γ * d < π / 2)
    {z : ℂ} (hz : MathlibExt.Biology.Dynamics.DelayedLogistic.charFun γ d z = 0) : z.re < 0 := by
  refine MathlibExt.Biology.Dynamics.DelayedLogistic.re_neg_of_charFun_eq_zero hγ hd ?_ hz
  rw [MathlibExt.Biology.Dynamics.DelayedLogistic.criticalDelay, lt_div_iff₀ (by positivity)]
  linarith

/-- **A characteristic root in the right half-plane for long constant delays (Theorem 1).**
For `γ > 0` and `γ d > π / 2`, the equation `z + γ e^{-z d} = 0` has a root with positive real part.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Theorem 1 and its
proof, Eqs. (9)–(10). -/
theorem charFun_roots_of_lt_mul {γ d : ℝ} (hγ : 0 < γ) (hγd : π / 2 < γ * d) :
    ∃ z : ℂ, MathlibExt.Biology.Dynamics.DelayedLogistic.charFun γ d z = 0 ∧ 0 < z.re := by
  obtain ⟨z, hz, hre, -⟩ :=
    MathlibExt.Biology.Dynamics.DelayedLogistic.exists_charFun_eq_zero_re_pos hγ (by
      rw [MathlibExt.Biology.Dynamics.DelayedLogistic.criticalDelay, div_lt_iff₀ (by positivity)]
      linarith)
  exact ⟨z, hz, hre⟩

/-- **Characteristic roots at the critical delay (Theorem 1).** For `γ > 0` and `γ d = π / 2`,
every root of `z + γ e^{-z d} = 0` has nonpositive real part, and `± i γ` are roots.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, proof of Theorem 1
(the solution `b = 0`, `ω = γ` of Eq. (10) at `d = π / (2 γ)`). -/
theorem charFun_roots_of_mul_eq {γ d : ℝ} (hγ : 0 < γ) (hγd : γ * d = π / 2) :
    (∀ z : ℂ, MathlibExt.Biology.Dynamics.DelayedLogistic.charFun γ d z = 0 → z.re ≤ 0) ∧
      MathlibExt.Biology.Dynamics.DelayedLogistic.charFun γ d (Complex.I * γ) = 0 ∧
      MathlibExt.Biology.Dynamics.DelayedLogistic.charFun γ d (-(Complex.I * γ)) = 0 := by
  have hdc : d = MathlibExt.Biology.Dynamics.DelayedLogistic.criticalDelay γ := by
    rw [MathlibExt.Biology.Dynamics.DelayedLogistic.criticalDelay, eq_div_iff (by positivity)]
    linarith
  subst hdc
  refine ⟨fun z hz => ?_,
    MathlibExt.Biology.Dynamics.DelayedLogistic.charFun_criticalDelay_I_mul hγ,
    MathlibExt.Biology.Dynamics.DelayedLogistic.charFun_criticalDelay_neg_I_mul hγ⟩
  exact MathlibExt.Biology.Dynamics.DelayedLogistic.re_nonpos_of_charFun_eq_zero hγ
    (by unfold MathlibExt.Biology.Dynamics.DelayedLogistic.criticalDelay; positivity) le_rfl hz

/-! ### Distributed feedback delay -/

/-- **Laplace transform of the exponential delay density.**
`expDelayTransform δ z = ∫_{τ > 0} δ e^{-δ τ} e^{-z τ} dτ`, the transform `𝔉_d(z)` of
`𝔣_d(τ) = δ e^{-δ τ}` for `τ > 0`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Theorem 2
and Corollary 2. -/
noncomputable def expDelayTransform (δ : ℝ) (z : ℂ) : ℂ :=
  ∫ τ in Ioi (0 : ℝ), (δ : ℂ) * Complex.exp (-(δ * τ)) * Complex.exp (-(z * τ))

/-- **Laplace transform of the shifted exponential delay density.**
`shiftedExpDelayTransform δ d z = ∫_{τ > d} δ e^{-δ (τ - d)} e^{-z τ} dτ`, the transform
`𝔉_d(z)` of `𝔣_d(τ) = δ e^{-δ (τ - d)} 𝟙_{τ ≥ d}` for a shift `d ≥ 0`, written as an integral over
the support `(d, ∞)`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Theorem 2
and Corollary 3. -/
noncomputable def shiftedExpDelayTransform (δ d : ℝ) (z : ℂ) : ℂ :=
  ∫ τ in Ioi d, (δ : ℂ) * Complex.exp (-(δ * (τ - d))) * Complex.exp (-(z * τ))

/-- **Shifted exponential transform in closed form.** For `-δ < Re z`,
`∫_{τ > d} δ e^{-δ (τ - d)} e^{-z τ} dτ = δ e^{-z d} / (δ + z)`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Appendix G, proof of Corollary 3,
Eq. (27). -/
theorem shiftedExpDelayTransform_eq {δ d : ℝ} {z : ℂ} (hz : -δ < z.re) :
    shiftedExpDelayTransform δ d z = δ * Complex.exp (-(z * d)) / (δ + z) := by
  have hne : (δ : ℂ) + z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hre : (-((δ : ℂ) + z)).re < 0 := by simp; linarith
  have hfun : ∀ τ : ℝ, (δ : ℂ) * Complex.exp (-(δ * (τ - d))) * Complex.exp (-(z * τ)) =
      (δ * Complex.exp (δ * d)) * Complex.exp (-((δ : ℂ) + z) * τ) := by
    intro τ
    rw [mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [shiftedExpDelayTransform]
  simp_rw [hfun]
  have he : Complex.exp (δ * d) * Complex.exp (-((δ : ℂ) + z) * d) = Complex.exp (-(z * d)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [integral_const_mul, integral_exp_mul_complex_Ioi hre, neg_div_neg_eq, ← he]
  ring

/-- **Exponential transform in closed form.** For `-δ < Re z`,
`∫_{τ > 0} δ e^{-δ τ} e^{-z τ} dτ = δ / (δ + z)`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Appendix G, proof of Corollary 2,
Eq. (26). -/
theorem expDelayTransform_eq {δ : ℝ} {z : ℂ} (hz : -δ < z.re) :
    expDelayTransform δ z = δ / (δ + z) := by
  have h := shiftedExpDelayTransform_eq (d := 0) hz
  simp only [shiftedExpDelayTransform, Complex.ofReal_zero, sub_zero, mul_zero, neg_zero,
    Complex.exp_zero, mul_one] at h
  exact h

/-- Auxiliary: on `-δ < Re z`, `z + γ 𝔉_d(z) = 0` iff `z ^ 2 + δ z + γ δ e^{-z d} = 0`. -/
private theorem shiftedExp_root_iff {γ δ d : ℝ} {z : ℂ} (hz : -δ < z.re) :
    z + γ * shiftedExpDelayTransform δ d z = 0 ↔
      MetaMathlibExt.ShiftedExponentialDelay.charFun γ δ d z = 0 := by
  have hne : (δ : ℂ) + z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [shiftedExpDelayTransform_eq hz, MetaMathlibExt.ShiftedExponentialDelay.charFun]
  constructor
  · intro h
    have := congrArg (· * ((δ : ℂ) + z)) h
    simp only [zero_mul] at this
    rw [← this]
    field_simp
    ring
  · intro h
    have : z + γ * (δ * Complex.exp (-(z * d)) / (δ + z)) =
        (z ^ 2 + δ * z + γ * δ * Complex.exp (-(z * d))) / (δ + z) := by
      field_simp
      ring
    rw [this, h, zero_div]

/-- **Exponential delay: characteristic roots (Corollary 2).** For `γ, δ > 0`, every root `z`
of `z + γ 𝔉_d(z) = 0` with the exponential kernel, in the half-plane `Re z > -δ` where the
transform converges, has negative real part.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Corollary 2, and
Appendix G, Eq. (26). -/
theorem re_neg_of_expDelay_root {γ δ : ℝ} {z : ℂ} (hγ : 0 < γ) (hδ : 0 < δ) (hz : -δ < z.re)
    (hroot : z + γ * expDelayTransform δ z = 0) : z.re < 0 := by
  have h0 : expDelayTransform δ z = shiftedExpDelayTransform δ 0 z := by
    simp [expDelayTransform, shiftedExpDelayTransform]
  rw [h0, shiftedExp_root_iff hz] at hroot
  exact MetaMathlibExt.ShiftedExponentialDelay.re_neg_of_charFun_zero_eq_zero hγ hδ hroot

/-- **Shifted exponential delay shorter than the critical delay (Corollary 3).** For `γ, δ > 0` and
`0 ≤ d < d⋆ = MetaMathlibExt.ShiftedExponentialDelay.criticalDelay γ δ`, every root `z` of
`z + γ 𝔉_d(z) = 0` with the shifted exponential kernel and `Re z > -δ` has negative real part.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Corollary 3, and
Appendix G, Eqs. (27)–(29). -/
theorem re_neg_of_shiftedExpDelay_root {γ δ d : ℝ} {z : ℂ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hd : 0 ≤ d) (hdc : d < MetaMathlibExt.ShiftedExponentialDelay.criticalDelay γ δ)
    (hz : -δ < z.re) (hroot : z + γ * shiftedExpDelayTransform δ d z = 0) : z.re < 0 :=
  MetaMathlibExt.ShiftedExponentialDelay.re_neg_of_charFun_eq_zero hγ hδ hd hdc
    ((shiftedExp_root_iff hz).1 hroot)

/-- **Shifted exponential delay at the critical delay (Corollary 3).** For `γ, δ > 0`, with
`d = d⋆` and `ω⋆ = MetaMathlibExt.ShiftedExponentialDelay.criticalFrequency γ δ`, both `i ω⋆`
and `-i ω⋆` are roots of `z + γ 𝔉_d(z) = 0` with the shifted exponential kernel.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Appendix G, proof of Corollary 3,
Eq. (29) and the display after it. -/
theorem shiftedExpDelay_root_criticalDelay {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    (let ω := MetaMathlibExt.ShiftedExponentialDelay.criticalFrequency γ δ
     let d := MetaMathlibExt.ShiftedExponentialDelay.criticalDelay γ δ
     Complex.I * ω + γ * shiftedExpDelayTransform δ d (Complex.I * ω) = 0 ∧
       -(Complex.I * ω) + γ * shiftedExpDelayTransform δ d (-(Complex.I * ω)) = 0) := by
  intro ω d
  have h1 : -δ < (Complex.I * (ω : ℂ)).re := by simp; linarith
  have h2 : -δ < (-(Complex.I * (ω : ℂ))).re := by simp; linarith
  exact ⟨(shiftedExp_root_iff h1).2
      (MetaMathlibExt.ShiftedExponentialDelay.charFun_criticalDelay_I_mul hγ hδ),
    (shiftedExp_root_iff h2).2
      (MetaMathlibExt.ShiftedExponentialDelay.charFun_criticalDelay_neg_I_mul hγ hδ)⟩

/-! ### Feedback on hospital and ICU occupancy -/

/-- **Restriction from hospital and ICU occupancy.** `ρ_max` when `H > H_max` or `T > T_max`,
and `max (ρ_H H) (ρ_T T)` otherwise.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section V. -/
noncomputable def hospitalRestriction (ρH ρT : ℝ → ℝ) (Hmax Tmax ρmax H T : ℝ) : ℝ :=
  if Hmax < H ∨ Tmax < T then ρmax else max (ρH H) (ρT T)

/-- **Infection field with susceptibles at `N fᵢ`.**
`infectionField σ γ f r ρ I i = (σ / ρ) Ĩ rᵢ fᵢ / E[r] - γ Iᵢ` with `Ĩ = weightedInfected r I`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section II, Eq. (1),
and Section III (restriction factor `ρ`). -/
noncomputable def infectionField (σ γ : ℝ) (f r : ι → ℝ) (ρ : ℝ) (I : ι → ℝ) (i : ι) : ℝ :=
  σ / ρ * weightedInfected r I * r i * f i / meanActivity f r - γ * I i

/-- **Hospital field.** `hospitalField γ φ p I H i = γ pᵢ^{IH} Iᵢ - φ Hᵢ`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section II, Eq. (1). -/
def hospitalField (γ φ : ℝ) (pIH I H : ι → ℝ) (i : ι) : ℝ := γ * pIH i * I i - φ * H i

/-- **ICU field.** `icuField φ τ p H T i = φ pᵢ^{HT} Hᵢ - τ Tᵢ`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section II, Eq. (1). -/
def icuField (φ τ : ℝ) (pHT H T : ι → ℝ) (i : ι) : ℝ := φ * pHT i * H i - τ * T i

/-- **Equilibrium of the hospital-controlled model.** The states `I, H, T` (per type) make the
infection, hospital and ICU fields vanish at the restriction value `ρ`, which is the
occupancy restriction `hospitalRestriction ρ_H ρ_T H_max T_max ρ_max (∑ Hᵢ) (∑ Tᵢ)`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section V,
Proposition 3. -/
structure IsHospitalEquilibrium (σ γ φ τ : ℝ) (f r pIH pHT : ι → ℝ) (ρH ρT : ℝ → ℝ)
    (Hmax Tmax ρmax : ℝ) (I H T : ι → ℝ) : Prop where
  infection : ∀ i, infectionField σ γ f r
    (hospitalRestriction ρH ρT Hmax Tmax ρmax (∑ j, H j) (∑ j, T j)) I i = 0
  hospital : ∀ i, hospitalField γ φ pIH I H i = 0
  icu : ∀ i, icuField φ τ pHT H T i = 0

/-- **Solution of the hospital-controlled model.** The per-type states `I, H, T : ℝ → ι → ℝ`
have components continuous on `[0, ∞)`, and at every `t ≥ 0` their right derivatives are the
infection, hospital and ICU fields at the restriction value
`hospitalRestriction ρ_H ρ_T H_max T_max ρ_max (∑ Hᵢ(t)) (∑ Tᵢ(t))`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section II, Eq. (1),
and Section V. -/
structure IsHospitalSolution (σ γ φ τ : ℝ) (f r pIH pHT : ι → ℝ) (ρH ρT : ℝ → ℝ)
    (Hmax Tmax ρmax : ℝ) (I H T : ℝ → ι → ℝ) : Prop where
  continuousOn : ∀ i, ContinuousOn (fun s => I s i) (Ici 0) ∧
    ContinuousOn (fun s => H s i) (Ici 0) ∧ ContinuousOn (fun s => T s i) (Ici 0)
  infection : ∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => I s i) (infectionField σ γ f r
    (hospitalRestriction ρH ρT Hmax Tmax ρmax (∑ j, H t j) (∑ j, T t j)) (I t) i) (Ici t) t
  hospital : ∀ t, 0 ≤ t → ∀ i,
    HasDerivWithinAt (fun s => H s i) (hospitalField γ φ pIH (I t) (H t) i) (Ici t) t
  icu : ∀ t, 0 ≤ t → ∀ i,
    HasDerivWithinAt (fun s => T s i) (icuField φ τ pHT (H t) (T t) i) (Ici t) t

namespace IsHospitalEquilibrium

variable {σ γ φ τ Hmax Tmax ρmax : ℝ} {f r pIH pHT : ι → ℝ} {ρH ρT : ℝ → ℝ} {I H T : ι → ℝ}

/-- **The restriction equals `R₀` at a nontrivial equilibrium.** Let `γ ≠ 0`, `E[r] ≠ 0`,
`E[r²] ≠ 0` and let the restriction value `ρ` at the equilibrium be nonzero. If `Ĩ ≠ 0`, then
`ρ = R₀` and `Iᵢ = Ĩ rᵢ fᵢ / E[r²]` for every type `i`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section V, Proposition 3 and its
proof. -/
theorem restriction_eq
    (h : IsHospitalEquilibrium σ γ φ τ f r pIH pHT ρH ρT Hmax Tmax ρmax I H T) (hγ : γ ≠ 0)
    (hm : meanActivity f r ≠ 0) (hm2 : secondActivityMoment f r ≠ 0)
    (hρ : hospitalRestriction ρH ρT Hmax Tmax ρmax (∑ j, H j) (∑ j, T j) ≠ 0)
    (hI : weightedInfected r I ≠ 0) :
    hospitalRestriction ρH ρT Hmax Tmax ρmax (∑ j, H j) (∑ j, T j) =
        basicReproductionNumber σ γ f r ∧
      ∀ i, I i = weightedInfected r I * r i * f i / secondActivityMoment f r := by
  set ρ := hospitalRestriction ρH ρT Hmax Tmax ρmax (∑ j, H j) (∑ j, T j)
  set W := weightedInfected r I
  have hIi : ∀ i, I i = σ / ρ * W * r i * f i / meanActivity f r / γ := fun i => by
    have := h.infection i
    rw [infectionField] at this
    change σ / ρ * W * r i * f i / meanActivity f r - γ * I i = 0 at this
    field_simp at this ⊢
    linarith
  have hW : W = σ / ρ * W * secondActivityMoment f r / meanActivity f r / γ := by
    conv_lhs => rw [show W = ∑ i, r i * I i from rfl]
    simp_rw [hIi]
    rw [secondActivityMoment, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hρR : ρ = basicReproductionNumber σ γ f r := by
    rw [basicReproductionNumber]
    field_simp at hW
    field_simp
    linear_combination hW
  have hσ : σ ≠ 0 := by
    intro h0
    apply hρ
    rw [hρR, basicReproductionNumber, h0]
    simp
  refine ⟨hρR, fun i => ?_⟩
  rw [hIi i, hρR, basicReproductionNumber]
  field_simp

/-- **Hospital occupancy at equilibrium (Eq. (13)).** Let `γ ≠ 0`, `φ ≠ 0`, `E[r] ≠ 0`,
`E[r²] ≠ 0`, let the restriction value at the equilibrium be nonzero, and let `Ĩ ≠ 0`. Then the
total hospital occupancy is
`∑ Hᵢ = (γ / φ) Ĩ E[r p^{IH}] / E[r²]`, where `E[r p^{IH}] = ∑ᵢ fᵢ rᵢ pᵢ^{IH}`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section V, Proposition 3, Eq. (13). -/
theorem hospitalTotal_eq
    (h : IsHospitalEquilibrium σ γ φ τ f r pIH pHT ρH ρT Hmax Tmax ρmax I H T) (hγ : γ ≠ 0)
    (hφ : φ ≠ 0) (hm : meanActivity f r ≠ 0) (hm2 : secondActivityMoment f r ≠ 0)
    (hρ : hospitalRestriction ρH ρT Hmax Tmax ρmax (∑ j, H j) (∑ j, T j) ≠ 0)
    (hI : weightedInfected r I ≠ 0) :
    ∑ i, H i = γ / φ * weightedInfected r I * (∑ i, f i * r i * pIH i) /
      secondActivityMoment f r := by
  obtain ⟨-, hIi⟩ := h.restriction_eq hγ hm hm2 hρ hI
  have hHi : ∀ i, H i = γ / φ * pIH i * I i := fun i => by
    have := h.hospital i
    rw [hospitalField] at this
    field_simp
    linarith
  simp_rw [hHi, hIi]
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **ICU occupancy at equilibrium (Eq. (13)).** Let `γ ≠ 0`, `φ ≠ 0`, `τ ≠ 0`, `E[r] ≠ 0`,
`E[r²] ≠ 0`, let the restriction value at the equilibrium be nonzero, and let `Ĩ ≠ 0`. Then the
total ICU occupancy is
`∑ Tᵢ = (γ / τ) Ĩ E[r p^{IH} p^{HT}] / E[r²]`, where
`E[r p^{IH} p^{HT}] = ∑ᵢ fᵢ rᵢ pᵢ^{IH} pᵢ^{HT}`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section V, Proposition 3, Eq. (13). -/
theorem icuTotal_eq
    (h : IsHospitalEquilibrium σ γ φ τ f r pIH pHT ρH ρT Hmax Tmax ρmax I H T) (hγ : γ ≠ 0)
    (hφ : φ ≠ 0) (hτ : τ ≠ 0) (hm : meanActivity f r ≠ 0) (hm2 : secondActivityMoment f r ≠ 0)
    (hρ : hospitalRestriction ρH ρT Hmax Tmax ρmax (∑ j, H j) (∑ j, T j) ≠ 0)
    (hI : weightedInfected r I ≠ 0) :
    ∑ i, T i = γ / τ * weightedInfected r I * (∑ i, f i * r i * pIH i * pHT i) /
      secondActivityMoment f r := by
  obtain ⟨-, hIi⟩ := h.restriction_eq hγ hm hm2 hρ hI
  have hHi : ∀ i, H i = γ / φ * pIH i * I i := fun i => by
    have := h.hospital i
    rw [hospitalField] at this
    field_simp
    linarith
  have hTi : ∀ i, T i = φ / τ * pHT i * H i := fun i => by
    have := h.icu i
    rw [icuField] at this
    field_simp
    linarith
  simp_rw [hTi, hHi, hIi]
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by field_simp

end IsHospitalEquilibrium

/-- **Equilibrium level as a minimum (Proposition 3).** Let `a, b > 0`, let `ρ_H` be
strictly monotone on `[0, H_max]` and `ρ_T` strictly monotone on `[0, T_max]`, and let
`h_H ∈ [0, H_max]`, `h_T ∈ [0, T_max]` satisfy `ρ_H h_H = R₀ = ρ_T h_T`. If `a Ĩ ∈ [0, H_max]`,
`b Ĩ ∈ [0, T_max]` and `max (ρ_H (a Ĩ)) (ρ_T (b Ĩ)) = R₀`, then `Ĩ = min (h_H / a) (h_T / b)`.
With `a = (γ / φ) E[r p^{IH}] / E[r²]` and `b = (γ / τ) E[r p^{IH} p^{HT}] / E[r²]` (Eq. (13)) this
is `Ĩ⋆ = min (ρ_H⁻¹(R₀) φ E[r²] / (γ E[r p^{IH}]), ρ_T⁻¹(R₀) τ E[r²] / (γ E[r p^{IH} p^{HT}]))`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section V, proof of Proposition 3. -/
theorem weightedInfected_eq_min {ρH ρT : ℝ → ℝ} {Hmax Tmax R0 a b hH hT W : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hρH : StrictMonoOn ρH (Icc 0 Hmax)) (hρT : StrictMonoOn ρT (Icc 0 Tmax))
    (hhH : hH ∈ Icc 0 Hmax) (hhT : hT ∈ Icc 0 Tmax) (hρhH : ρH hH = R0) (hρhT : ρT hT = R0)
    (haW : a * W ∈ Icc 0 Hmax) (hbW : b * W ∈ Icc 0 Tmax)
    (hmax : max (ρH (a * W)) (ρT (b * W)) = R0) :
    W = min (hH / a) (hT / b) := by
  rcases le_total (ρT (b * W)) (ρH (a * W)) with hle | hle
  · rw [max_eq_left hle] at hmax
    have h1 : a * W = hH := hρH.injOn haW hhH (hmax.trans hρhH.symm)
    have h2 : b * W ≤ hT := (hρT.le_iff_le hbW hhT).1 (hle.trans (hmax.trans hρhT.symm).le)
    have e1 : W = hH / a := by rw [← h1]; field_simp
    rw [min_eq_left, e1]
    rw [← e1, le_div_iff₀ hb]
    linarith
  · rw [max_eq_right hle] at hmax
    have h1 : b * W = hT := hρT.injOn hbW hhT (hmax.trans hρhT.symm)
    have h2 : a * W ≤ hH := (hρH.le_iff_le haW hhH).1 (hle.trans (hmax.trans hρhH.symm).le)
    have e1 : W = hT / b := by rw [← h1]; field_simp
    rw [min_eq_right, e1]
    rw [← e1, le_div_iff₀ ha]
    linarith

/-- **Hospital-controlled loop: characteristic roots (Theorem 3).** For `φ > 0` and `K > 0`,
every root of `z (z + φ) + K = 0` has negative real part. At an interior equilibrium with
`ρ_H(H⋆) > ρ_T(T⋆)` the source's linearization has `K = H⋆ ρ_H'(H⋆) φ γ / R₀ > 0`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section V, proof of Theorem 3,
Eq. (14). -/
theorem hospitalCharPoly_roots {φ K : ℝ} (hφ : 0 < φ) (hK : 0 < K) {z : ℂ}
    (hz : z * (z + φ) + K = 0) : z.re < 0 := by
  have h := (Polynomial.isHurwitz_monicQuadratic_iff φ K).2 ⟨hφ, hK⟩
  apply h z
  simp only [map_add, map_mul, Polynomial.aeval_X_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Complex.coe_algebraMap]
  linear_combination hz

/-- **ICU-controlled loop: characteristic roots (Theorem 3).** For `φ, τ, K > 0`, every root of
`z (z + φ) (z + τ) + K = 0` has negative real part iff `K < (φ + τ) φ τ`. With
`K = T⋆ ρ_T'(T⋆) τ φ γ / R₀` this is the condition `φ + τ > T⋆ ρ_T'(T⋆) γ / R₀`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section V, proof of Theorem 3,
Eq. (15). -/
theorem icuCharPoly_roots_iff {φ τ K : ℝ} (hφ : 0 < φ) (hτ : 0 < τ) (hK : 0 < K) :
    (∀ z : ℂ, z * (z + φ) * (z + τ) + K = 0 → z.re < 0) ↔ K < (φ + τ) * (φ * τ) := by
  have h := MetaMathlibExt.routhHurwitzCubic_iff K (φ * τ) (φ + τ)
  have hpoly : ∀ z : ℂ, z * (z + φ) * (z + τ) + K =
      z ^ 3 + ((φ + τ : ℝ) : ℂ) * z ^ 2 + ((φ * τ : ℝ) : ℂ) * z + (K : ℂ) := fun z => by
    push_cast; ring
  simp_rw [hpoly]
  rw [h]
  constructor
  · exact fun h => h.2.2
  · exact fun h' => ⟨by linarith, hK, h'⟩

/-- **ICU-controlled loop on the stability boundary (Theorem 3).** For `φ, τ ≥ 0` and
`K = (φ + τ) φ τ`, the purely imaginary number `i √(φ τ)` is a root of
`z (z + φ) (z + τ) + K = 0`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section V, proof of Theorem 3
(`s = i ω` with `ω = √(τ φ)` when Eq. (15) holds with equality). -/
theorem icuCharPoly_root_of_eq {φ τ : ℝ} (hφ : 0 ≤ φ) (hτ : 0 ≤ τ) :
    let z : ℂ := Complex.I * (√(φ * τ) : ℝ)
    z * (z + φ) * (z + τ) + ((φ + τ) * (φ * τ) : ℝ) = 0 := by
  intro z
  have hs : ((√(φ * τ) : ℝ) : ℂ) ^ 2 = ((φ * τ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, sq_sqrt (mul_nonneg hφ hτ)]
  simp only [z]
  push_cast at hs ⊢
  linear_combination (-(Complex.I * (√(φ * τ) : ℂ)) - (φ + τ)) * hs +
    (Complex.I * (√(φ * τ) : ℂ) ^ 3 + (φ + τ) * (√(φ * τ) : ℂ) ^ 2) * Complex.I_sq

end Domains.Biology.Epidemiology.InfectionRateFeedback
