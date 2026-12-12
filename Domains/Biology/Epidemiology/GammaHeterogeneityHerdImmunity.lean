/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Gamma
public import MathlibExt.Probability.Distributions.GammaMomentMatching
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Probability.Distributions.GammaMoments

/-!
# Herd immunity threshold under gamma-distributed susceptibility or connectivity

Individuals carry a trait `x ≥ 0` with law `q` of mean `1` and variance `ν²`. In the SEIR model
of Montalbán, Corder and Gomes (2022) the susceptibles of trait `x` are infected at rate `λ x`:
`∂ₜ S(x, t) = -λ(t) x S(x, t)`, where the force of infection is `λ = β ∫ I(x) dx` when `x` is a
*susceptibility* and `λ = β ∫ x I(x) dx` when `x` is a *connectivity*. Write `S = ∫ S(x)`,
`S̄ = ∫ x S(x)` and `S̄̄ = ∫ x² S(x)`. The effective reproduction number is `R₀ S̄` with
`R₀ = β / γ` for susceptibility, and `(β / γ) S̄̄` with `R₀ = (1 + ν²) β / γ` for connectivity; the
herd immunity threshold is reached when it equals `1`.

If the epidemic starts with every individual susceptible, `S(x, 0) = q(x)`, then
`S(x, t) = q(x) e^{-x Λ(t)}` with `Λ(t) = ∫₀ᵗ λ`. For the gamma law of shape and rate `1 / ν²`
(`traitLaw ν`), the moments of `e^{-x Λ}` are explicit, and along the epidemic
`S̄ = S^{1 + ν²}` and `S̄̄ = (1 + ν²) S^{1 + 2 ν²}`. So the susceptibility model closes exactly as
`Ṡ = -β I S^{1 + ν²}`, `Ė = β I S^{1 + ν²} - δ E`, `İ = δ E - γ I`, `Ṙ = γ I`, and the
proportion that has left the susceptible class when the threshold is reached is
`1 - R₀^{-1/(1 + ν²)}` for susceptibility and `1 - R₀^{-1/(1 + 2 ν²)}` for connectivity, below
the homogeneous value `1 - 1 / R₀` when `R₀ > 1` and decreasing in `ν`.

## Main definitions

* `traitLaw ν`: the gamma law of shape and rate `1 / ν²`, of mean `1` and variance `ν²`.
* `susceptible ν Λ`, `susceptibleMean ν Λ`, `susceptibleSecondMoment ν Λ`: `∫ e^{-Λ x} dq`,
  `∫ x e^{-Λ x} dq` and `∫ x² e^{-Λ x} dq`.

## Main results

* `susceptible_moments`: the three moments in closed form, and `S̄ = S^{1 + ν²}`,
  `S̄̄ = (1 + ν²) S^{1 + 2 ν²}`.
* `herd_immunity_threshold_gamma`: the trait law, the solution `S(x, t) = q(x) e^{-x Λ(t)}`, the
  moment identities along the epidemic, `Ṡ = -λ S̄`, the two thresholds and their comparison
  with `1 - 1 / R₀` and in `ν`.
* `susceptibility_model_closed`: the closed SEIR system of the susceptibility model.

## Implementation notes

A trait-structured compartment is written as its ratio to `q`: `s x t = S(x, t) / q(x)`, so that
`S(x, t) dx = s x t dq(x)` and `S = ∫ s x t dq`. The source starts from
`S(x, 0) = (1 - ε) q(x)`, `E(x, 0) = ε q(x)` with a small `ε > 0`, and from its Eq. (19) on
writes `S(x, t) = q(x) e^{-x k_t}`, which drops the factor `1 - ε`; `s x 0 = 1` encodes that
Eq. (19) and Appendix A (with `ε > 0` the identity would read `S̄ = (1 - ε)^{-ν²} S^{1 + ν²}`).
The infected compartments are not restricted at time `0`. The force of infection `λ` is a
continuous function on `ℝ`; only its values for `t ≥ 0` are read. Solutions are required for
`t ≥ 0`, with two-sided derivatives.

## References

* A. Montalbán, R. M. Corder and M. G. M. Gomes, *Herd immunity under individual variation and
  reinfection*, Journal of Mathematical Biology 85 (2022), Eqs. (1)–(12) and (19)–(27),
  Sections 1–4 and Appendix A, <https://doi.org/10.1007/s00285-022-01771-x>.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace Domains.Biology.Epidemiology.GammaHeterogeneityHerdImmunity

/-- **Gamma trait law with mean `1` and coefficient of variation `ν`.** The gamma law fitted to
mean `1` and variance `ν²` (`ProbabilityTheory.gammaMeasureOfMoments 1 (ν ^ 2)`), of shape and
rate `1 / ν²`. For `ν > 0` it is a probability law of mean `1` and variance `ν²`
(`herd_immunity_threshold_gamma`).

Source: Montalbán, Corder and Gomes (2022), Section 1, Eq. (5) (the trait law `q` of mean `1` and
coefficient of variation `ν`), and Appendix A (the gamma case). -/
noncomputable def traitLaw (ν : ℝ) : Measure ℝ :=
  gammaMeasureOfMoments 1 (ν ^ 2)

-- `traitLaw ν` is the gamma law of shape and rate `1 / ν²`.
private lemma traitLaw_eq (ν : ℝ) : traitLaw ν = gammaMeasure (ν ^ 2)⁻¹ (ν ^ 2)⁻¹ := by
  simp [traitLaw, gammaMeasureOfMoments]

/-- **Susceptible fraction after a cumulative force of infection `Λ`.** `∫ e^{-Λ x} dq(x)` for
the trait law `q = traitLaw ν`: the total `S = ∫ S(x) dx` of the susceptibles
`S(x) = q(x) e^{-x Λ}`.

Source: Montalbán, Corder and Gomes (2022), Appendix A. -/
noncomputable def susceptible (ν Λ : ℝ) : ℝ :=
  ∫ x, exp (-(Λ * x)) ∂traitLaw ν

/-- **Trait-weighted susceptible fraction.** `∫ x e^{-Λ x} dq(x)` for the trait law
`q = traitLaw ν`: the total `S̄ = ∫ x S(x) dx` of the susceptibles `S(x) = q(x) e^{-x Λ}`.

Source: Montalbán, Corder and Gomes (2022), Appendix A. -/
noncomputable def susceptibleMean (ν Λ : ℝ) : ℝ :=
  ∫ x, x * exp (-(Λ * x)) ∂traitLaw ν

/-- **Second trait moment of the susceptibles.** `∫ x² e^{-Λ x} dq(x)` for the trait law
`q = traitLaw ν`: the total `S̄̄ = ∫ x² S(x) dx` of the susceptibles `S(x) = q(x) e^{-x Λ}`.

Source: Montalbán, Corder and Gomes (2022), Appendix A. -/
noncomputable def susceptibleSecondMoment (ν Λ : ℝ) : ℝ :=
  ∫ x, x ^ 2 * exp (-(Λ * x)) ∂traitLaw ν

-- The `k`-th moment of `e^{-Λ x}` under `traitLaw ν`, written with `a = 1 / ν²` and
-- `u = 1 + ν² Λ`: `a⁽ᵏ⁾ (ν²)ᵏ u^{-(a + k)}`.
private lemma integral_pow_mul_exp {ν Λ : ℝ} (hν : ν ≠ 0) (hu : 0 < 1 + ν ^ 2 * Λ) (k : ℕ) :
    ∫ x, x ^ k * exp (-(Λ * x)) ∂traitLaw ν =
      (ascPochhammer ℝ k).eval (ν ^ 2)⁻¹ * (ν ^ 2) ^ k *
        (1 + ν ^ 2 * Λ) ^ (-((ν ^ 2)⁻¹ + k)) := by
  have hν2 : 0 < ν ^ 2 := by positivity
  have ha : 0 < (ν ^ 2)⁻¹ := inv_pos.2 hν2
  have hab : (ν ^ 2)⁻¹ + Λ = (ν ^ 2)⁻¹ * (1 + ν ^ 2 * Λ) := by
    field_simp
  rw [traitLaw_eq, integral_pow_mul_exp_neg_mul_gammaMeasure ha ha (by rw [hab]; positivity) k, hab,
    mul_rpow ha.le hu.le, rpow_add ha, rpow_natCast, rpow_neg hu.le]
  have h1 : ((ν ^ 2)⁻¹) ^ ((ν ^ 2)⁻¹) ≠ 0 := (rpow_pos_of_pos ha _).ne'
  have h2 : (1 + ν ^ 2 * Λ) ^ ((ν ^ 2)⁻¹ + k) ≠ 0 := (rpow_pos_of_pos hu _).ne'
  rw [inv_pow]
  field_simp

/-- **Moments of the susceptibles under a gamma trait law.** Let `ν ≠ 0` and let `Λ` be a
cumulative force of infection with `1 + ν² Λ > 0` (for instance `Λ ≥ 0`). For the gamma trait law
of mean `1` and coefficient of variation `ν` (`traitLaw ν`), the susceptible fraction
`S = ∫ e^{-Λ x} dq` is `(1 + ν² Λ)^{-1/ν²}`, the trait-weighted fraction `S̄ = ∫ x e^{-Λ x} dq` is
`(1 + ν² Λ)^{-1/ν² - 1} = S^{1 + ν²}`, and `S̄̄ = ∫ x² e^{-Λ x} dq` is
`(1 + ν²) (1 + ν² Λ)^{-1/ν² - 2} = (1 + ν²) S^{1 + 2 ν²}`.

Source: Montalbán, Corder and Gomes (2022), Appendix A, Eqs. (A.1)–(A.2), and Section 4.2,
Eqs. (20)–(21). -/
theorem susceptible_moments {ν Λ : ℝ} (hν : ν ≠ 0) (hu : 0 < 1 + ν ^ 2 * Λ) :
    susceptible ν Λ = (1 + ν ^ 2 * Λ) ^ (-(ν ^ 2)⁻¹) ∧
    susceptibleMean ν Λ = (1 + ν ^ 2 * Λ) ^ (-((ν ^ 2)⁻¹ + 1)) ∧
    susceptibleSecondMoment ν Λ = (1 + ν ^ 2) * (1 + ν ^ 2 * Λ) ^ (-((ν ^ 2)⁻¹ + 2)) ∧
    susceptibleMean ν Λ = susceptible ν Λ ^ (1 + ν ^ 2) ∧
    susceptibleSecondMoment ν Λ = (1 + ν ^ 2) * susceptible ν Λ ^ (1 + 2 * ν ^ 2) := by
  have hν2 : ν ^ 2 ≠ 0 := pow_ne_zero 2 hν
  have hS : susceptible ν Λ = (1 + ν ^ 2 * Λ) ^ (-(ν ^ 2)⁻¹) := by
    have h := integral_pow_mul_exp hν hu 0
    simp only [pow_zero, one_mul, ascPochhammer_zero, Polynomial.eval_one, Nat.cast_zero,
      add_zero, mul_one] at h
    exact h
  have hS1 : susceptibleMean ν Λ = (1 + ν ^ 2 * Λ) ^ (-((ν ^ 2)⁻¹ + 1)) := by
    have h := integral_pow_mul_exp hν hu 1
    simp only [pow_one, ascPochhammer_one, Polynomial.eval_X, Nat.cast_one] at h
    rw [susceptibleMean, h, inv_mul_cancel₀ hν2, one_mul]
  have hS2 : susceptibleSecondMoment ν Λ =
      (1 + ν ^ 2) * (1 + ν ^ 2 * Λ) ^ (-((ν ^ 2)⁻¹ + 2)) := by
    have h := integral_pow_mul_exp hν hu 2
    simp only [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X, Nat.cast_ofNat,
      Nat.cast_one] at h
    rw [susceptibleSecondMoment, h]
    congr 1
    field_simp
  refine ⟨hS, hS1, hS2, ?_, ?_⟩
  · rw [hS1, hS, ← rpow_mul hu.le]
    congr 1
    field_simp
  · rw [hS2, hS, ← rpow_mul hu.le]
    congr 2
    field_simp

-- Mean `1` and variance `ν²` of the trait law, from the moment-matched gamma law.
private lemma traitLaw_moments {ν : ℝ} (hν : ν ≠ 0) :
    IsProbabilityMeasure (traitLaw ν) ∧ ∫ x, x ∂traitLaw ν = 1 ∧
      ∫ x, (x - 1) ^ 2 ∂traitLaw ν = ν ^ 2 := by
  have hv : 0 < ν ^ 2 := by positivity
  have hP : IsProbabilityMeasure (traitLaw ν) :=
    isProbabilityMeasure_gammaMeasureOfMoments one_pos hv
  have h1 : ∫ x, x ∂traitLaw ν = 1 := integral_id_gammaMeasureOfMoments one_pos hv
  refine ⟨hP, h1, ?_⟩
  have hvar := variance_id_gammaMeasureOfMoments one_pos hv
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  rw [← traitLaw] at hvar
  simpa [h1] using hvar

/-- **Susceptibles of one trait under a force of infection.** Let `λ` be continuous and let `s`
solve `s'(t) = -λ(t) x s(t)` for `t ≥ 0` with `s(0) = 1`. Then `s(t) = e^{-x Λ(t)}` for `t ≥ 0`,
where `Λ(t) = ∫₀ᵗ λ`.

Source: Montalbán, Corder and Gomes (2022), Section 4.1, Eq. (19). -/
theorem ratio_eq_exp {lam s : ℝ → ℝ} {x : ℝ} (hlam : Continuous lam) (h0 : s 0 = 1)
    (hs : ∀ t, 0 ≤ t → HasDerivAt s (-(lam t * x * s t)) t) {t : ℝ} (ht : 0 ≤ t) :
    s t = exp (-((∫ u in (0 : ℝ)..t, lam u) * x)) := by
  have hΛ : ∀ τ, HasDerivAt (fun τ => ∫ u in (0 : ℝ)..τ, lam u) (lam τ) τ := fun τ =>
    (hlam.integral_hasStrictDerivAt 0 τ).hasDerivAt
  set g : ℝ → ℝ := fun τ => s τ * exp ((∫ u in (0 : ℝ)..τ, lam u) * x) with hgdef
  have hg : ∀ τ, 0 ≤ τ → HasDerivAt g 0 τ := by
    intro τ hτ
    have h1 := (hs τ hτ).mul (((hΛ τ).mul_const x).exp)
    convert h1 using 1
    ring
  have hcont : ContinuousOn g (Icc 0 t) := fun τ hτ =>
    (hg τ hτ.1).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun τ hτ => (hg τ hτ.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [hgdef, intervalIntegral.integral_same, zero_mul, exp_zero, mul_one, h0] at hconst
  rw [exp_neg]
  exact eq_inv_of_mul_eq_one_left hconst

/-- **Herd immunity threshold under gamma-distributed susceptibility or connectivity.** Let
`ν > 0` and let `q = traitLaw ν` be the gamma law of shape and rate `1 / ν²`. Let the force of
infection `λ` be continuous with `λ(t) ≥ 0` for `t ≥ 0`, and for each trait `x` let
`s x t = S(x, t) / q(x)` solve `∂ₜ s x t = -λ(t) x s x t` for `t ≥ 0` with `s x 0 = 1` (every
individual susceptible at time `0`). Write `Λ(t) = ∫₀ᵗ λ`, `S(t) = ∫ s x t dq`,
`S̄(t) = ∫ x s x t dq` and `S̄̄(t) = ∫ x² s x t dq`. Then:

* **Trait law.** `q` is a probability law with `∫ x dq = 1` and `∫ (x - 1)² dq = ν²`.
* **Along the epidemic,** for `t ≥ 0`: `s x t = e^{-x Λ(t)}` for every `x`,
  `S(t) = (1 + ν² Λ(t))^{-1/ν²}`, `S̄(t) = S(t)^{1 + ν²}` and
  `S̄̄(t) = (1 + ν²) S(t)^{1 + 2 ν²}`.
* **Closure of the susceptibles,** for `t > 0`: `Ṡ(t) = -λ(t) S̄(t)`, which is
  `-λ(t) S(t)^{1 + ν²}` by the previous item.
* **Herd immunity thresholds.** Let `β, γ > 0` and `t ≥ 0`. In the susceptibility model,
  `R₀ = β / γ` and `R_eff = R₀ S̄`: if `R₀ S̄(t) = 1`, then the proportion `1 - S(t)` that has
  left the susceptible class is `1 - R₀^{-1/(1 + ν²)}`. In the connectivity model,
  `R₀ = (1 + ν²) β / γ` and `R_eff = (β / γ) S̄̄`: if `(β / γ) S̄̄(t) = 1`, then
  `1 - S(t) = 1 - R₀^{-1/(1 + 2 ν²)}`.
* **Comparison.** For `R₀ > 1`, both `1 - R₀^{-1/(1 + ν²)}` and `1 - R₀^{-1/(1 + 2 ν²)}` are
  below the homogeneous value `1 - 1 / R₀`, and both are strictly decreasing in `ν > 0`.

Source: Montalbán, Corder and Gomes (2022): Eq. (5) and Appendix A (the trait law), Eq. (19)
(the trait solution), Eqs. (20)–(21) (the moment identities), Eq. (22) (`Ṡ = -λ S̄` in the
susceptibility model), Eqs. (14)–(18) (`R₀` and `R_eff`), and Eqs. (7), (12), (26) and (27)
(the thresholds). The source starts from `S(x, 0) = (1 - ε) q(x)` and drops the factor `1 - ε`
from its Eq. (19) on; `s x 0 = 1` encodes that Eq. (19). The comparison with `1 - 1 / R₀` and the
decrease in `ν`, which the source shows in its Fig. 1, are proved here. -/
theorem herd_immunity_threshold_gamma {ν : ℝ} (hν : 0 < ν) {lam : ℝ → ℝ} (hlam : Continuous lam)
    (hlam0 : ∀ t, 0 ≤ t → 0 ≤ lam t) {s : ℝ → ℝ → ℝ} (h0 : ∀ x, s x 0 = 1)
    (hs : ∀ x t, 0 ≤ t → HasDerivAt (fun τ => s x τ) (-(lam t * x * s x t)) t) :
    (IsProbabilityMeasure (traitLaw ν) ∧ ∫ x, x ∂traitLaw ν = 1 ∧
      ∫ x, (x - 1) ^ 2 ∂traitLaw ν = ν ^ 2) ∧
    (∀ t, 0 ≤ t →
      (∀ x, s x t = exp (-((∫ u in (0 : ℝ)..t, lam u) * x))) ∧
      ∫ x, s x t ∂traitLaw ν = (1 + ν ^ 2 * ∫ u in (0 : ℝ)..t, lam u) ^ (-(ν ^ 2)⁻¹) ∧
      ∫ x, x * s x t ∂traitLaw ν = (∫ x, s x t ∂traitLaw ν) ^ (1 + ν ^ 2) ∧
      ∫ x, x ^ 2 * s x t ∂traitLaw ν =
        (1 + ν ^ 2) * (∫ x, s x t ∂traitLaw ν) ^ (1 + 2 * ν ^ 2)) ∧
    (∀ t, 0 < t → HasDerivAt (fun τ => ∫ x, s x τ ∂traitLaw ν)
      (-(lam t * ∫ x, x * s x t ∂traitLaw ν)) t) ∧
    (∀ β γ : ℝ, 0 < β → 0 < γ → ∀ t, 0 ≤ t →
      (β / γ * ∫ x, x * s x t ∂traitLaw ν = 1 →
        1 - ∫ x, s x t ∂traitLaw ν = 1 - (β / γ) ^ (-(1 + ν ^ 2)⁻¹)) ∧
      (β / γ * ∫ x, x ^ 2 * s x t ∂traitLaw ν = 1 →
        1 - ∫ x, s x t ∂traitLaw ν = 1 - ((1 + ν ^ 2) * β / γ) ^ (-(1 + 2 * ν ^ 2)⁻¹))) ∧
    (∀ R₀ : ℝ, 1 < R₀ →
      1 - R₀ ^ (-(1 + ν ^ 2)⁻¹) < 1 - R₀⁻¹ ∧ 1 - R₀ ^ (-(1 + 2 * ν ^ 2)⁻¹) < 1 - R₀⁻¹ ∧
      StrictAntiOn (fun ν' : ℝ => 1 - R₀ ^ (-(1 + ν' ^ 2)⁻¹)) (Ioi 0) ∧
      StrictAntiOn (fun ν' : ℝ => 1 - R₀ ^ (-(1 + 2 * ν' ^ 2)⁻¹)) (Ioi 0)) := by
  set Λ : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, lam u with hΛdef
  have hΛ : ∀ t, HasDerivAt Λ (lam t) t := fun t =>
    (hlam.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hν2 : 0 < ν ^ 2 := by positivity
  have hΛnn : ∀ t, 0 ≤ t → 0 ≤ Λ t := fun t ht =>
    intervalIntegral.integral_nonneg ht fun u hu => hlam0 u hu.1
  have hu : ∀ t, 0 ≤ t → 0 < 1 + ν ^ 2 * Λ t := fun t ht => by
    have := mul_nonneg hν2.le (hΛnn t ht)
    linarith
  have hsol : ∀ t, 0 ≤ t → ∀ x, s x t = exp (-(Λ t * x)) := fun t ht x =>
    ratio_eq_exp hlam (h0 x) (hs x) ht
  have hS : ∀ t, 0 ≤ t → ∫ x, s x t ∂traitLaw ν = susceptible ν (Λ t) := fun t ht => by
    simp_rw [hsol t ht]
    rfl
  have hS1 : ∀ t, 0 ≤ t → ∫ x, x * s x t ∂traitLaw ν = susceptibleMean ν (Λ t) := fun t ht => by
    simp_rw [hsol t ht]
    rfl
  have hS2 : ∀ t, 0 ≤ t →
      ∫ x, x ^ 2 * s x t ∂traitLaw ν = susceptibleSecondMoment ν (Λ t) := fun t ht => by
    simp_rw [hsol t ht]
    rfl
  have hmom := fun t (ht : 0 ≤ t) => susceptible_moments hν.ne' (hu t ht)
  have hSpos : ∀ t, 0 ≤ t → 0 < ∫ x, s x t ∂traitLaw ν := fun t ht => by
    rw [hS t ht, (hmom t ht).1]
    exact rpow_pos_of_pos (hu t ht) _
  refine ⟨traitLaw_moments hν.ne', fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · refine ⟨hsol t ht, ?_, ?_, ?_⟩
    · rw [hS t ht, (hmom t ht).1]
    · rw [hS1 t ht, hS t ht, (hmom t ht).2.2.2.1]
    · rw [hS2 t ht, hS t ht, (hmom t ht).2.2.2.2]
  · -- Near `t > 0`, `S` is `(1 + ν² Λ)^{-1/ν²}`.
    have heq : (fun τ => ∫ x, s x τ ∂traitLaw ν) =ᶠ[𝓝 t]
        fun τ => (1 + ν ^ 2 * Λ τ) ^ (-(ν ^ 2)⁻¹) := by
      filter_upwards [lt_mem_nhds ht] with τ hτ
      rw [hS τ hτ.le, (hmom τ hτ.le).1]
    have hd := (((hΛ t).const_mul (ν ^ 2)).const_add 1).rpow_const
      (p := -(ν ^ 2)⁻¹) (Or.inl (hu t ht.le).ne')
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [hS1 t ht.le, (hmom t ht.le).2.1, show -(ν ^ 2)⁻¹ - 1 = -((ν ^ 2)⁻¹ + 1) by ring]
    field_simp
  · intro β γ hβ hγ t ht
    have hR : 0 < β / γ := div_pos hβ hγ
    have hR' : 0 < (1 + ν ^ 2) * β / γ := by positivity
    have hSp := hSpos t ht
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hS1 t ht, (hmom t ht).2.2.2.1, ← hS t ht] at h
      have h' : (β / γ)⁻¹ = (∫ x, s x t ∂traitLaw ν) ^ (1 + ν ^ 2) :=
        inv_eq_of_mul_eq_one_right h
      congr 1
      rw [rpow_neg hR.le, ← inv_rpow hR.le]
      exact ((rpow_inv_eq (inv_nonneg.2 hR.le) hSp.le (by positivity)).2 h').symm
    · rw [hS2 t ht, (hmom t ht).2.2.2.2, ← hS t ht] at h
      have h' : ((1 + ν ^ 2) * β / γ)⁻¹ = (∫ x, s x t ∂traitLaw ν) ^ (1 + 2 * ν ^ 2) := by
        refine inv_eq_of_mul_eq_one_right ?_
        linear_combination h
      congr 1
      rw [rpow_neg hR'.le, ← inv_rpow hR'.le]
      exact ((rpow_inv_eq (inv_nonneg.2 hR'.le) hSp.le (by positivity)).2 h').symm
  · intro R₀ hR₀
    -- `t ↦ R₀ ^ (-(1 + t)⁻¹)` is strictly increasing on `(0, ∞)`.
    have key : ∀ a b : ℝ, 0 < a → a < b → R₀ ^ (-(1 + a)⁻¹) < R₀ ^ (-(1 + b)⁻¹) := by
      intro a b ha hab
      refine rpow_lt_rpow_of_exponent_lt hR₀ (neg_lt_neg ?_)
      exact (inv_lt_inv₀ (by linarith) (by linarith)).2 (by linarith)
    have below : ∀ a : ℝ, 0 < a → 1 - R₀ ^ (-(1 + a)⁻¹) < 1 - R₀⁻¹ := by
      intro a ha
      have h1 : R₀ ^ (-(1 + 0 : ℝ)⁻¹) < R₀ ^ (-(1 + a)⁻¹) := by
        refine rpow_lt_rpow_of_exponent_lt hR₀ (neg_lt_neg ?_)
        exact (inv_lt_inv₀ (by linarith) (by linarith)).2 (by linarith)
      simp only [add_zero, inv_one, rpow_neg_one] at h1
      linarith
    refine ⟨below _ hν2, below _ (by positivity), ?_, ?_⟩
    · intro a ha b hb hab
      have := key (a ^ 2) (b ^ 2) (pow_pos ha 2) (pow_lt_pow_left₀ hab (le_of_lt ha) two_ne_zero)
      dsimp only
      linarith
    · intro a ha b hb hab
      have := key (2 * a ^ 2) (2 * b ^ 2) (mul_pos two_pos (pow_pos ha 2))
        (by have := pow_lt_pow_left₀ hab (le_of_lt ha) two_ne_zero; linarith)
      dsimp only
      linarith

/-- **The susceptibility model closes exactly.** Let `ν > 0`, `β ≥ 0`, `q = traitLaw ν`, and let
`s`, `e`, `i`, `r` be the trait-structured compartments as ratios to `q`
(`S(x, t) = q(x) s x t`, and so on), solving for `t ≥ 0` the SEIR model in which `x` is a
susceptibility:
`∂ₜ s = -λ x s`, `∂ₜ e = λ x s - δ e`, `∂ₜ i = δ e - γ i`, `∂ₜ r = γ i`, with
`λ(t) = β I(t)`, `I(t) = ∫ i x t dq`, and `s x 0 = 1`. Suppose the force of infection `λ` is
continuous, and that for `t ≥ 0` the compartments `e`, `i`, `r` are measurable in `x` and, for
traits `x ≥ 0`, bounded by a constant `C`, with `i ≥ 0`. Then for every `t > 0` the totals
`S = ∫ s dq`,
`E = ∫ e dq`, `I` and `R = ∫ r dq` solve the closed SEIR system
`Ṡ = -β I S^{1 + ν²}`, `Ė = β I S^{1 + ν²} - δ E`, `İ = δ E - γ I`, `Ṙ = γ I`.

Source: Montalbán, Corder and Gomes (2022), Eqs. (1)–(4) and (8)–(11), derived in Section 4.2 as
Eqs. (22)–(25) from Eq. (20). The measurability, the bound and the continuity of `λ` are
hypotheses of this formalization, under which the trait equations can be integrated term by
term. -/
theorem susceptibility_model_closed {ν β δ γ C : ℝ} (hν : 0 < ν) (hβ : 0 ≤ β) {lam : ℝ → ℝ}
    (hlam : Continuous lam) {s e i r : ℝ → ℝ → ℝ}
    (hlamI : ∀ t, 0 ≤ t → lam t = β * ∫ x, i x t ∂traitLaw ν) (h0 : ∀ x, s x 0 = 1)
    (hs : ∀ x t, 0 ≤ t → HasDerivAt (fun τ => s x τ) (-(lam t * x * s x t)) t)
    (he : ∀ x t, 0 ≤ t → HasDerivAt (fun τ => e x τ) (lam t * x * s x t - δ * e x t) t)
    (hi : ∀ x t, 0 ≤ t → HasDerivAt (fun τ => i x τ) (δ * e x t - γ * i x t) t)
    (hr : ∀ x t, 0 ≤ t → HasDerivAt (fun τ => r x τ) (γ * i x t) t)
    (hmeas : ∀ t, 0 ≤ t → AEStronglyMeasurable (fun x => e x t) (traitLaw ν) ∧
      AEStronglyMeasurable (fun x => i x t) (traitLaw ν) ∧
      AEStronglyMeasurable (fun x => r x t) (traitLaw ν))
    (hbdd : ∀ x, 0 ≤ x → ∀ t, 0 ≤ t → |e x t| ≤ C ∧ 0 ≤ i x t ∧ i x t ≤ C ∧ |r x t| ≤ C)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => ∫ x, s x τ ∂traitLaw ν)
      (-(β * (∫ x, i x t ∂traitLaw ν) * (∫ x, s x t ∂traitLaw ν) ^ (1 + ν ^ 2))) t ∧
    HasDerivAt (fun τ => ∫ x, e x τ ∂traitLaw ν)
      (β * (∫ x, i x t ∂traitLaw ν) * (∫ x, s x t ∂traitLaw ν) ^ (1 + ν ^ 2) -
        δ * ∫ x, e x t ∂traitLaw ν) t ∧
    HasDerivAt (fun τ => ∫ x, i x τ ∂traitLaw ν)
      (δ * (∫ x, e x t ∂traitLaw ν) - γ * ∫ x, i x t ∂traitLaw ν) t ∧
    HasDerivAt (fun τ => ∫ x, r x τ ∂traitLaw ν) (γ * ∫ x, i x t ∂traitLaw ν) t := by
  have : IsProbabilityMeasure (traitLaw ν) := (traitLaw_moments hν.ne').1
  have ha : 0 < (ν ^ 2)⁻¹ := inv_pos.2 (by positivity)
  have hx0 : ∀ᵐ x ∂traitLaw ν, 0 ≤ x := by
    rw [traitLaw_eq]
    exact ae_nonneg_gammaMeasure _ _
  have hlam0 : ∀ τ, 0 ≤ τ → 0 ≤ lam τ := fun τ hτ => by
    rw [hlamI τ hτ]
    refine mul_nonneg hβ (integral_nonneg_of_ae ?_)
    filter_upwards [hx0] with x hx
    exact (hbdd x hx τ hτ).2.1
  obtain ⟨-, hmom, hderS, -, -⟩ := herd_immunity_threshold_gamma hν hlam hlam0 h0 hs
  set Λ : ℝ → ℝ := fun τ => ∫ u in (0 : ℝ)..τ, lam u with hΛdef
  have hΛnn : ∀ τ, 0 ≤ τ → 0 ≤ Λ τ := fun τ hτ =>
    intervalIntegral.integral_nonneg hτ fun u hu => hlam0 u hu.1
  -- Integrability of the compartments at nonnegative times.
  have hint : ∀ (f : ℝ → ℝ → ℝ) τ, AEStronglyMeasurable (fun x => f x τ) (traitLaw ν) →
      (∀ x, 0 ≤ x → |f x τ| ≤ C) → Integrable (fun x => f x τ) (traitLaw ν) :=
    fun f τ hm hb => Integrable.of_bound hm C (by
      filter_upwards [hx0] with x hx
      simpa [Real.norm_eq_abs] using hb x hx)
  have heI : ∀ τ, 0 ≤ τ → Integrable (fun x => e x τ) (traitLaw ν) := fun τ hτ =>
    hint e τ (hmeas τ hτ).1 fun x hx => (hbdd x hx τ hτ).1
  have hiI : ∀ τ, 0 ≤ τ → Integrable (fun x => i x τ) (traitLaw ν) := fun τ hτ =>
    hint i τ (hmeas τ hτ).2.1 fun x hx => by
      rw [abs_of_nonneg (hbdd x hx τ hτ).2.1]
      exact (hbdd x hx τ hτ).2.2.1
  have hrI : ∀ τ, 0 ≤ τ → Integrable (fun x => r x τ) (traitLaw ν) := fun τ hτ =>
    hint r τ (hmeas τ hτ).2.2 fun x hx => (hbdd x hx τ hτ).2.2.2
  -- A neighbourhood of `t` in `(0, ∞)` on which `|λ| ≤ L`.
  set U : Set ℝ := Ioo (t / 2) (t + 1) with hUdef
  have hU : U ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hUpos : ∀ τ ∈ U, 0 ≤ τ := fun τ hτ => by
    have := hτ.1
    linarith
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := t / 2) (b := t + 1)).exists_bound_of_continuousOn
    hlam.continuousOn
  have heventually : ∀ᶠ τ in 𝓝 t, 0 ≤ τ := Filter.mem_of_superset hU hUpos
  have hxI : Integrable (fun x : ℝ => |x|) (traitLaw ν) :=
    by rw [traitLaw_eq]; exact (integrable_id_gammaMeasure ha ha).norm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hderS t ht
    rw [(hmom t ht.le).2.2.1, hlamI t ht.le] at h
    convert h using 1
  · -- The exposed total.
    have hsx : ∀ τ, 0 ≤ τ → ∀ x, s x τ = exp (-(Λ τ * x)) := fun τ hτ => (hmom τ hτ).1
    have hF' : AEStronglyMeasurable (fun x => lam t * x * s x t - δ * e x t) (traitLaw ν) := by
      rw [show (fun x => lam t * x * s x t - δ * e x t) =
        fun x => lam t * x * exp (-(Λ t * x)) - δ * e x t from by
          funext x
          rw [hsx t ht.le x]]
      exact (by fun_prop : Continuous fun x : ℝ => lam t * x * exp (-(Λ t * x)))
        |>.aestronglyMeasurable.sub ((hmeas t ht.le).1.const_mul δ)
    have hbound : ∀ᵐ x ∂traitLaw ν, ∀ τ ∈ U,
        ‖lam τ * x * s x τ - δ * e x τ‖ ≤ L * |x| + |δ| * C := by
      filter_upwards [hx0] with x hx τ hτ
      have hτ0 := hUpos τ hτ
      have hs1 : 0 ≤ s x τ ∧ s x τ ≤ 1 := by
        rw [hsx τ hτ0 x]
        refine ⟨(exp_pos _).le, exp_le_one_iff.2 ?_⟩
        have := mul_nonneg (hΛnn τ hτ0) hx
        linarith
      have hLτ : |lam τ| ≤ L := by
        simpa [Real.norm_eq_abs] using hL τ ⟨hτ.1.le, hτ.2.le⟩
      have hL0 : 0 ≤ L := (abs_nonneg _).trans hLτ
      have h1 : |lam τ| * |x| * s x τ ≤ L * |x| * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hLτ (abs_nonneg x)) hs1.2 hs1.1
          (mul_nonneg hL0 (abs_nonneg x))
      have h2 : |δ| * |e x τ| ≤ |δ| * C :=
        mul_le_mul_of_nonneg_left (hbdd x hx τ hτ0).1 (abs_nonneg δ)
      rw [Real.norm_eq_abs]
      calc |lam τ * x * s x τ - δ * e x τ| ≤ |lam τ * x * s x τ| + |δ * e x τ| := abs_sub _ _
        _ = |lam τ| * |x| * s x τ + |δ| * |e x τ| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs1.1]
        _ ≤ L * |x| + |δ| * C := by linarith
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun τ x => e x τ)
      (F' := fun τ x => lam τ * x * s x τ - δ * e x τ) hU
      (heventually.mono fun τ hτ => (hmeas τ hτ).1) (heI t ht.le) hF' hbound
      ((hxI.const_mul L).add (integrable_const _))
      (ae_of_all _ fun x τ hτ => he x τ (hUpos τ hτ))
    have hxs : Integrable (fun x => x * s x t) (traitLaw ν) := by
      have h1 := integrable_pow_mul_exp_neg_mul_gammaMeasure (a := (ν ^ 2)⁻¹) (b := (ν ^ 2)⁻¹)
        (c := Λ t) ha ha (by have := hΛnn t ht.le; linarith) 1
      rw [← traitLaw_eq] at h1
      refine (integrable_congr (ae_of_all _ fun x => ?_)).1 h1
      simp [hsx t ht.le x]
    convert h.2 using 1
    rw [integral_sub ((hxs.const_mul (lam t)).congr (ae_of_all _ fun x => by simp only; ring))
      ((heI t ht.le).const_mul δ), integral_const_mul]
    simp_rw [mul_assoc (lam t)]
    rw [integral_const_mul, (hmom t ht.le).2.2.1, hlamI t ht.le]
  · -- The infectious total.
    have hbound : ∀ᵐ x ∂traitLaw ν, ∀ τ ∈ U,
        ‖δ * e x τ - γ * i x τ‖ ≤ |δ| * C + |γ| * C := by
      filter_upwards [hx0] with x hx τ hτ
      have hτ0 := hUpos τ hτ
      obtain ⟨he1, hi0, hi1, -⟩ := hbdd x hx τ hτ0
      rw [Real.norm_eq_abs]
      calc |δ * e x τ - γ * i x τ| ≤ |δ * e x τ| + |γ * i x τ| := abs_sub _ _
        _ = |δ| * |e x τ| + |γ| * |i x τ| := by rw [abs_mul, abs_mul]
        _ ≤ |δ| * C + |γ| * C := by
          gcongr
          rw [abs_of_nonneg hi0]
          exact hi1
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun τ x => i x τ)
      (F' := fun τ x => δ * e x τ - γ * i x τ) hU
      (heventually.mono fun τ hτ => (hmeas τ hτ).2.1) (hiI t ht.le)
      (((hmeas t ht.le).1.const_mul δ).sub ((hmeas t ht.le).2.1.const_mul γ)) hbound
      (integrable_const _) (ae_of_all _ fun x τ hτ => hi x τ (hUpos τ hτ))
    convert h.2 using 1
    rw [integral_sub ((heI t ht.le).const_mul δ) ((hiI t ht.le).const_mul γ), integral_const_mul,
      integral_const_mul]
  · -- The removed total.
    have hbound : ∀ᵐ x ∂traitLaw ν, ∀ τ ∈ U, ‖γ * i x τ‖ ≤ |γ| * C := by
      filter_upwards [hx0] with x hx τ hτ
      obtain ⟨-, hi0, hi1, -⟩ := hbdd x hx τ (hUpos τ hτ)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hi0]
      gcongr
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun τ x => r x τ)
      (F' := fun τ x => γ * i x τ) hU (heventually.mono fun τ hτ => (hmeas τ hτ).2.2)
      (hrI t ht.le) ((hmeas t ht.le).2.1.const_mul γ) hbound (integrable_const _)
      (ae_of_all _ fun x τ hτ => hr x τ (hUpos τ hτ))
    convert h.2 using 1
    rw [integral_const_mul]

end Domains.Biology.Epidemiology.GammaHeterogeneityHerdImmunity
