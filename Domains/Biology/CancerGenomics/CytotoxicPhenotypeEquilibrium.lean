/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Moments.Variance

/-!
# Equilibrium phenotype distribution under a constant cytotoxic drug

Cancer cells are structured by the rescaled expression level `x ∈ ℝ` of a gene that controls both
drug resistance and proliferative potential, normalised so that `x = 0` is the most proliferative
state without drug and `x = 1` the most drug-resistant state. A density `n(x, t) ≥ 0` has total
number `ρ(t) = ∫ n dx`, mean phenotype `μ(t) = ρ⁻¹ ∫ x n dx` and variance
`σ²(t) = ρ⁻¹ ∫ x² n dx - μ²`. Under a cytotoxic drug at constant concentration `C` it solves

$$\partial_t n = \beta\,\partial_{xx} n + \big(\gamma - \eta x^2 - d\rho(t) - C (x - 1)^2\big) n,$$

with epimutation rate `β`, maximal fitness `γ`, selection gradient `η`, competition death rate `d`
and drug-induced death rate `C (x - 1)^2`, and `n` and all its `x`-derivatives vanish as
`|x| → ∞`. With `γ_C = γ - η C / (η + C)`, `η_C = η + C` and `x̄_C = C / (η + C)`, the fitness is
`γ_C - η_C (x - x̄_C)^2 - d ρ`, and the candidate equilibrium is the Gaussian `n̄_C` of mass
`ρ̄_C = (γ_C - (β η_C)^{1/2}) / d`, mean `x̄_C` and variance `σ̄_C^2 = (β / η_C)^{1/2}`.

An equilibrium here is a smooth integrable `n : ℝ → ℝ` whose derivatives of every order tend to `0`
as `|x| → ∞` and that solves the stationary equation `β n'' + R(x, ∫ n, C) n = 0`. Let `β > 0`
and `d > 0`. We prove:

* for `η + C > 0`, a nonnegative equilibrium that is not identically zero exists exactly when
  `γ_C > (β η_C)^{1/2}`, and it is then the Gaussian `n̄_C`, of total number `ρ̄_C`, mean
  phenotype `x̄_C` and variance `σ̄_C^2`;
* a nonnegative equilibrium, extended constantly in time, solves the time-dependent model with
  itself as initial datum;
* for `η > 0` and doses `C ≥ 0`, the selected phenotype `x̄_C` increases strictly from
  `x̄_0 = 0` towards `1`, the equilibrium variance `σ̄_C^2` and the equilibrium size `ρ̄_C`
  decrease strictly, and `dγ_C / dC = -η² / (η + C)²`;
* at `C = 0`, `ρ̄_0 = (γ - (β η)^{1/2}) / d`, and for `γ > 0` and `η ≥ 0` the extinction
  condition `γ_0 ≤ (β η_0)^{1/2}` is `γ² ≤ β η`.

The uniqueness proof compares an equilibrium `n` with the Gaussian profile
`φ(x) = exp(-(1/2) (η_C / β)^{1/2} (x - x̄_C)^2)` through the Wronskian `W = n' φ - n φ'`, whose
derivative is a constant multiple of `n φ`; integrating it over `ℝ` pins the total number, and then
`W = 0` makes `n / φ` constant.

The long-time convergence of `ρ`, `μ` and `σ²` along solutions of the time-dependent model is
recorded in
`WantedExt.Biology.CancerGenomics.CytotoxicPhenotypeEquilibriumWanted.tendsto_of_isSolution`.

## Main definitions

* `fitness`, `effectiveMaxFitness`, `effectiveGradient`, `selectedPhenotype`: the fitness
  `R(x, ρ, C)` and the parameters `γ_C`, `η_C`, `x̄_C`.
* `equilibriumSize`, `equilibriumVariance`, `equilibriumDensity`: `ρ̄_C`, `σ̄_C^2` and `n̄_C`.
* `totalNumber`, `meanPhenotype`, `phenotypeVariance`: `ρ`, `μ` and `σ²` of a density.
* `IsEquilibrium`, `IsSolution`: equilibria and classical solutions of the model.

## Main results

* `fitness_eq`: the completed square `R = γ_C - η_C (x - x̄_C)^2 - d ρ`.
* `isEquilibrium_equilibriumDensity`, `equilibriumDensity_pos`, `totalNumber_equilibriumDensity`,
  `meanPhenotype_equilibriumDensity`, `phenotypeVariance_equilibriumDensity`: the Gaussian `n̄_C`.
* `eq_equilibriumDensity_of_isEquilibrium`, `exists_isEquilibrium_iff`: uniqueness and existence
  of a nontrivial nonnegative equilibrium.
* `isSolution_of_isEquilibrium`: an equilibrium is a stationary solution.
* `strictMonoOn_selectedPhenotype`, `tendsto_selectedPhenotype`,
  `strictAntiOn_equilibriumVariance`, `hasDerivAt_effectiveMaxFitness`,
  `strictAntiOn_equilibriumSize`, `drugFree`: dependence on the dose and the case `C = 0`.

## References

* T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell populations
  through the mathematical lens of phenotype-structured equations", *Biology Direct* 11 (2016),
  43, Methods, Eqs. (1)–(7); Results and discussion, Theorem 2, Eqs. (13)–(18), and points R6–R8;
  Appendix 1, Lemma 1, Eqs. (20)–(22); Appendix 2, Eq. (25).
  https://doi.org/10.1186/s13062-016-0143-4
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CytotoxicPhenotypeEquilibrium

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped ContDiff NNReal

/-- **Fitness under a constant cytotoxic dose.** For maximal fitness `γ`, selection gradient `η`,
competition death rate `d`, drug concentration `C`, total cell number `ρ` and phenotype `x`,

$$R(x, \rho, C) = \gamma - \eta x^2 - d \rho - C (x - 1)^2,$$

the net proliferation rate `γ - η x^2` minus the competition death rate `d ρ` and the
drug-induced death rate `C (x - 1)^2`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Methods, "Mathematical modelling of natural selection", Eqs. (6)–(7).
https://doi.org/10.1186/s13062-016-0143-4 -/
def fitness (γ η d C ρ x : ℝ) : ℝ :=
  γ - η * x ^ 2 - d * ρ - C * (x - 1) ^ 2

/-- **Effective maximal fitness under a constant dose.** `γ_C = γ - η C / (η + C)`, with Lean's
convention `a / 0 = 0` when `η + C = 0`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, "Cell dynamics under the action of cytotoxic drug",
Theorem 2, Eq. (13). https://doi.org/10.1186/s13062-016-0143-4 -/
noncomputable def effectiveMaxFitness (γ η C : ℝ) : ℝ :=
  γ - η * C / (η + C)

/-- **Effective selection gradient under a constant dose.** `η_C = η + C`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, "Cell dynamics under the action of cytotoxic drug",
Theorem 2, Eq. (13). https://doi.org/10.1186/s13062-016-0143-4 -/
def effectiveGradient (η C : ℝ) : ℝ :=
  η + C

/-- **Phenotype selected by a constant dose.** `x̄_C = C / (η + C)`, with Lean's convention
`a / 0 = 0` when `η + C = 0`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, "Cell dynamics under the action of cytotoxic drug",
Theorem 2, Eq. (17). https://doi.org/10.1186/s13062-016-0143-4 -/
noncomputable def selectedPhenotype (η C : ℝ) : ℝ :=
  C / (η + C)

/-- **Equilibrium cell number under a constant dose.**
`ρ̄_C = (γ_C - (β η_C)^{1/2}) / d`, where `(β η_C)^{1/2}` is the real square root `√(β * η_C)`
(which is `0` for negative arguments) and `a / 0 = 0` when `d = 0`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, "Cell dynamics under the action of cytotoxic drug",
Theorem 2, Eq. (15). https://doi.org/10.1186/s13062-016-0143-4 -/
noncomputable def equilibriumSize (β γ η d C : ℝ) : ℝ :=
  (effectiveMaxFitness γ η C - √(β * effectiveGradient η C)) / d

/-- **Equilibrium phenotypic variance under a constant dose.** `σ̄_C^2 = (β / η_C)^{1/2}`,
written with the real square root `√(β / η_C)`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, "Cell dynamics under the action of cytotoxic drug",
Theorem 2, Eq. (18). https://doi.org/10.1186/s13062-016-0143-4 -/
noncomputable def equilibriumVariance (β η C : ℝ) : ℝ :=
  √(β / effectiveGradient η C)

/-- **Gaussian equilibrium phenotype density under a constant dose.**

$$\bar n_C(x) = \bar\rho_C \, \frac{(\eta_C / \beta)^{1/4}}{(2\pi)^{1/2}}
  \exp\Big(-\tfrac12 \Big(\frac{\eta_C}{\beta}\Big)^{1/2} (x - \bar x_C)^2\Big),$$

with `ρ̄_C = equilibriumSize β γ η d C`, `η_C = effectiveGradient η C` and
`x̄_C = selectedPhenotype η C`; the fourth root `(η_C / β)^{1/4}` is written `√(√(η_C / β))`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, "Cell dynamics under the action of cytotoxic drug",
Theorem 2, Eq. (16). https://doi.org/10.1186/s13062-016-0143-4 -/
noncomputable def equilibriumDensity (β γ η d C x : ℝ) : ℝ :=
  equilibriumSize β γ η d C * √(√(effectiveGradient η C / β)) / √(2 * π) *
    exp (-(1 / 2) * √(effectiveGradient η C / β) * (x - selectedPhenotype η C) ^ 2)

/-- **Total number of cells of a phenotype density.** `ρ = ∫ n(x) dx` over `ℝ` (the Bochner
integral, which is `0` when `n` is not integrable).

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Methods, Eq. (1). https://doi.org/10.1186/s13062-016-0143-4 -/
noncomputable def totalNumber (n : ℝ → ℝ) : ℝ :=
  ∫ x, n x

/-- **Mean phenotype of a phenotype density.** `μ = ρ⁻¹ ∫ x n(x) dx` with `ρ = totalNumber n`
(Bochner integrals, `0` when not integrable, and `a / 0 = 0` when `ρ = 0`).

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Methods, Eq. (2). https://doi.org/10.1186/s13062-016-0143-4 -/
noncomputable def meanPhenotype (n : ℝ → ℝ) : ℝ :=
  (∫ x, x * n x) / totalNumber n

/-- **Phenotypic variance of a phenotype density.** `σ² = ρ⁻¹ ∫ x² n(x) dx - μ²` with
`ρ = totalNumber n` and `μ = meanPhenotype n` (Bochner integrals, `0` when not integrable, and
`a / 0 = 0` when `ρ = 0`).

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Methods, Eq. (2). https://doi.org/10.1186/s13062-016-0143-4 -/
noncomputable def phenotypeVariance (n : ℝ → ℝ) : ℝ :=
  (∫ x, x ^ 2 * n x) / totalNumber n - meanPhenotype n ^ 2

/-- **Equilibrium of the phenotype-structured model under a constant dose.** A function
`n : ℝ → ℝ` is an equilibrium when it is smooth (`C^∞`), integrable, every derivative
`iteratedDeriv q n` (`q = 0, 1, 2, …`) tends to `0` along `cocompact ℝ` (that is, as `|x| → ∞`),
and

$$\beta\, n''(x) + R\big(x, \textstyle\int n, C\big)\, n(x) = 0 \quad\text{for every } x,$$

where `R = fitness γ η d C`, `∫ n = totalNumber n` and `n'' = iteratedDeriv 2 n`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Methods, Eqs. (3)–(4) and (6)–(7); Appendix 1, Eq. (20).
https://doi.org/10.1186/s13062-016-0143-4 -/
def IsEquilibrium (β γ η d C : ℝ) (n : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ n ∧ Integrable n ∧ (∀ q : ℕ, Tendsto (iteratedDeriv q n) (cocompact ℝ) (𝓝 0)) ∧
    ∀ x, β * iteratedDeriv 2 n x + fitness γ η d C (totalNumber n) x * n x = 0

/-- **Classical solution of the phenotype-structured model under a constant dose.** A function
`n : ℝ → ℝ → ℝ`, with `n x t` the density at phenotype `x` and time `t`, solves the model with
initial datum `n₀ : ℝ → ℝ` when

* `(x, t) ↦ n x t` is `C²` on `ℝ × (0, ∞)`;
* `n x t ≥ 0` and `x ↦ n x t` is integrable for every `t > 0`;
* the total number `ρ(t) = totalNumber (n · t)` is continuous on `(0, ∞)`;
* for every `x` and `t > 0`,
  `∂ₜ n(x, t) = β ∂ₓₓ n(x, t) + R(x, ρ(t), C) n(x, t)` with `R = fitness γ η d C`, the time
  derivative written `deriv (fun s => n x s) t` and the second phenotype derivative
  `iteratedDeriv 2 (fun y => n y t) x`;
* for every `t > 0` and every `q`, `iteratedDeriv q (fun y => n y t)` tends to `0` along
  `cocompact ℝ`;
* `∫ |n(x, t) - n₀(x)| dx → 0` as `t → 0⁺` (Bochner integral).

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Methods, Eqs. (1) and (3)–(7). https://doi.org/10.1186/s13062-016-0143-4 -/
def IsSolution (β γ η d C : ℝ) (n₀ : ℝ → ℝ) (n : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (fun p : ℝ × ℝ => n p.1 p.2) (univ ×ˢ Ioi 0) ∧
    (∀ x t, 0 < t → 0 ≤ n x t) ∧ (∀ t, 0 < t → Integrable (fun x => n x t)) ∧
    ContinuousOn (fun t => totalNumber (fun x => n x t)) (Ioi 0) ∧
    (∀ x t, 0 < t → deriv (fun s => n x s) t =
      β * iteratedDeriv 2 (fun y => n y t) x +
        fitness γ η d C (totalNumber (fun y => n y t)) x * n x t) ∧
    (∀ t, 0 < t → ∀ q : ℕ, Tendsto (iteratedDeriv q (fun y => n y t)) (cocompact ℝ) (𝓝 0)) ∧
    Tendsto (fun t => ∫ x, |n x t - n₀ x|) (𝓝[>] 0) (𝓝 0)

/-! ### Completing the square -/

/-- **Completed square of the fitness under a constant dose.** For real parameters with
`η + C ≠ 0`,

$$\gamma - \eta x^2 - d\rho - C (x - 1)^2 = \gamma_C - \eta_C (x - \bar x_C)^2 - d\rho.$$

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Appendix 2, Eq. (25). https://doi.org/10.1186/s13062-016-0143-4 -/
theorem fitness_eq {γ η d C : ℝ} (hηC : η + C ≠ 0) (ρ x : ℝ) :
    fitness γ η d C ρ x = effectiveMaxFitness γ η C -
      effectiveGradient η C * (x - selectedPhenotype η C) ^ 2 - d * ρ := by
  unfold fitness effectiveMaxFitness effectiveGradient selectedPhenotype
  field_simp
  ring

/-! ### Gaussian profiles -/

private lemma hasDerivAt_profile (a m x : ℝ) :
    HasDerivAt (fun x => exp (-(1 / 2) * a * (x - m) ^ 2))
      (-(a * (x - m)) * exp (-(1 / 2) * a * (x - m) ^ 2)) x := by
  have h := ((((hasDerivAt_id' x).sub_const m).fun_pow 2).const_mul (-(1 / 2) * a)).exp
  convert h using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  ring

private lemma hasDerivAt_profile_deriv (a m x : ℝ) :
    HasDerivAt (fun x => -(a * (x - m)) * exp (-(1 / 2) * a * (x - m) ^ 2))
      ((a ^ 2 * (x - m) ^ 2 - a) * exp (-(1 / 2) * a * (x - m) ^ 2)) x := by
  have h1 : HasDerivAt (fun x => -(a * (x - m))) (-a) x := by
    simpa using (((hasDerivAt_id' x).sub_const m).const_mul a).fun_neg
  convert h1.fun_mul (hasDerivAt_profile a m x) using 1
  ring

private lemma iteratedDeriv_gaussian (K c m : ℝ) (q : ℕ) :
    ∃ p : Polynomial ℝ, iteratedDeriv q (fun x => K * exp (-c * (x - m) ^ 2)) =
      fun x => p.eval x * exp (-c * (x - m) ^ 2) := by
  induction q with
  | zero => exact ⟨Polynomial.C K, by funext x; simp⟩
  | succ q ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨Polynomial.derivative p +
      p * (Polynomial.C (-(2 * c)) * (Polynomial.X - Polynomial.C m)), ?_⟩
    rw [iteratedDeriv_succ, hp]
    funext x
    have hg : HasDerivAt (fun x => exp (-c * (x - m) ^ 2))
        (exp (-c * (x - m) ^ 2) * (-(2 * c) * (x - m))) x := by
      have h := ((((hasDerivAt_id' x).sub_const m).fun_pow 2).const_mul (-c)).exp
      convert h using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      ring
    rw [((p.hasDerivAt x).fun_mul hg).deriv]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X]
    ring

private lemma tendsto_pow_mul_gaussian {c : ℝ} (hc : 0 < c) (m : ℝ) (i : ℕ) :
    Tendsto (fun x : ℝ => x ^ i * exp (-c * (x - m) ^ 2)) (cocompact ℝ) (𝓝 0) := by
  have h0 := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (half_pos hc) (i : ℝ)).const_mul
    (exp (c * m ^ 2))
  rw [mul_zero] at h0
  refine squeeze_zero_norm (fun x => ?_) h0
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos (exp_pos _),
    Real.rpow_natCast]
  have hle : exp (-c * (x - m) ^ 2) ≤ exp (c * m ^ 2) * exp (-(c / 2) * x ^ 2) := by
    rw [← exp_add]
    apply exp_le_exp.2
    nlinarith [mul_nonneg hc.le (sq_nonneg (x - 2 * m))]
  calc |x| ^ i * exp (-c * (x - m) ^ 2)
      ≤ |x| ^ i * (exp (c * m ^ 2) * exp (-(c / 2) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = exp (c * m ^ 2) * (|x| ^ i * exp (-(c / 2) * x ^ 2)) := by ring

private lemma tendsto_poly_mul_gaussian (p : Polynomial ℝ) {c : ℝ} (hc : 0 < c) (m : ℝ) :
    Tendsto (fun x => p.eval x * exp (-c * (x - m) ^ 2)) (cocompact ℝ) (𝓝 0) := by
  have hfun : (fun x => p.eval x * exp (-c * (x - m) ^ 2)) = fun x =>
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (x ^ i * exp (-c * (x - m) ^ 2)) := by
    funext x
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfun]
  have h := tendsto_finsetSum (Finset.range (p.natDegree + 1))
    fun i _ => (tendsto_pow_mul_gaussian hc m i).const_mul (p.coeff i)
  simpa using h

private lemma integral_pos_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ x, 0 ≤ f x)
    (hint : Integrable f) {x₀ : ℝ} (hx₀ : f x₀ ≠ 0) : 0 < ∫ x, f x :=
  (integral_pos_iff_support_of_nonneg hnn hint).2
    (hf.isOpen_support.measure_pos volume ⟨x₀, hx₀⟩)

/-- **Equilibrium density as a scaled Gaussian probability density.** For `β > 0` and
`η + C > 0`, `n̄_C(x)` equals `ρ̄_C` times the Gaussian probability density with mean `x̄_C` and
variance `σ̄_C^2 = (β / η_C)^{1/2}` at `x`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, Theorem 2, Eqs. (16)–(18).
https://doi.org/10.1186/s13062-016-0143-4 -/
theorem equilibriumDensity_eq_gaussianPDFReal {β γ η d C : ℝ} (hβ : 0 < β) (hηC : 0 < η + C)
    (x : ℝ) :
    equilibriumDensity β γ η d C x = equilibriumSize β γ η d C *
      gaussianPDFReal (selectedPhenotype η C) (equilibriumVariance β η C).toNNReal x := by
  have hb : 0 < β / effectiveGradient η C := div_pos hβ hηC
  have hvpos : 0 < √(β / effectiveGradient η C) := Real.sqrt_pos.2 hb
  have h1 : √(effectiveGradient η C / β) = (√(β / effectiveGradient η C))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  have h2 : √(√(effectiveGradient η C / β)) = (√(√(β / effectiveGradient η C)))⁻¹ := by
    rw [h1, Real.sqrt_inv]
  have hsq : √(2 * π * √(β / effectiveGradient η C)) =
      √(2 * π) * √(√(β / effectiveGradient η C)) :=
    Real.sqrt_mul (by positivity) _
  simp only [equilibriumDensity, gaussianPDFReal, equilibriumVariance,
    Real.coe_toNNReal _ hvpos.le]
  rw [h2, h1, hsq]
  have h4 : 0 < √(√(β / effectiveGradient η C)) := Real.sqrt_pos.2 hvpos
  have h5 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  rw [show -(x - selectedPhenotype η C) ^ 2 / (2 * √(β / effectiveGradient η C)) =
    -(1 / 2) * (√(β / effectiveGradient η C))⁻¹ * (x - selectedPhenotype η C) ^ 2 by
      field_simp]
  field_simp

private lemma variance_toNNReal_ne_zero {β η C : ℝ} (hβ : 0 < β) (hηC : 0 < η + C) :
    (equilibriumVariance β η C).toNNReal ≠ 0 := by
  have : 0 < equilibriumVariance β η C := Real.sqrt_pos.2 (div_pos hβ hηC)
  simpa using this

/-- **Total number of cells of the Gaussian equilibrium.** For `β > 0` and `η + C > 0`,
`∫ n̄_C dx = ρ̄_C`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, Theorem 2, Eqs. (15)–(16); Appendix 1, proof of Lemma 1
(normalization of Eq. (22)). https://doi.org/10.1186/s13062-016-0143-4 -/
theorem totalNumber_equilibriumDensity {β γ η d C : ℝ} (hβ : 0 < β) (hηC : 0 < η + C) :
    totalNumber (equilibriumDensity β γ η d C) = equilibriumSize β γ η d C := by
  unfold totalNumber
  simp_rw [equilibriumDensity_eq_gaussianPDFReal hβ hηC]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (variance_toNNReal_ne_zero hβ hηC),
    mul_one]

/-- **Mean phenotype of the Gaussian equilibrium.** For `β > 0`, `η + C > 0` and `ρ̄_C ≠ 0`, the
mean phenotype of `n̄_C` is `x̄_C = C / (η + C)`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, Theorem 2, Eqs. (16)–(18).
https://doi.org/10.1186/s13062-016-0143-4 -/
theorem meanPhenotype_equilibriumDensity {β γ η d C : ℝ} (hβ : 0 < β) (hηC : 0 < η + C)
    (hρ : equilibriumSize β γ η d C ≠ 0) :
    meanPhenotype (equilibriumDensity β γ η d C) = selectedPhenotype η C := by
  have hv := variance_toNNReal_ne_zero hβ hηC
  unfold meanPhenotype
  rw [totalNumber_equilibriumDensity hβ hηC]
  simp_rw [equilibriumDensity_eq_gaussianPDFReal hβ hηC]
  have h : ∫ x, x * (equilibriumSize β γ η d C *
      gaussianPDFReal (selectedPhenotype η C) (equilibriumVariance β η C).toNNReal x) =
      equilibriumSize β γ η d C * ∫ x, x ∂gaussianReal (selectedPhenotype η C)
        (equilibriumVariance β η C).toNNReal := by
    rw [integral_gaussianReal_eq_integral_smul hv, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [smul_eq_mul]; ring)
  rw [h, integral_id_gaussianReal]
  field_simp

/-- **Phenotypic variance of the Gaussian equilibrium.** For `β > 0`, `η + C > 0` and
`ρ̄_C ≠ 0`, the phenotypic variance of `n̄_C` is `σ̄_C^2 = (β / η_C)^{1/2}`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, Theorem 2, Eqs. (16)–(18).
https://doi.org/10.1186/s13062-016-0143-4 -/
theorem phenotypeVariance_equilibriumDensity {β γ η d C : ℝ} (hβ : 0 < β) (hηC : 0 < η + C)
    (hρ : equilibriumSize β γ η d C ≠ 0) :
    phenotypeVariance (equilibriumDensity β γ η d C) = equilibriumVariance β η C := by
  have hv := variance_toNNReal_ne_zero hβ hηC
  have hvar := variance_eq_sub (memLp_id_gaussianReal (μ := selectedPhenotype η C)
    (v := (equilibriumVariance β η C).toNNReal) 2)
  rw [variance_id_gaussianReal,
    Real.coe_toNNReal (equilibriumVariance β η C) (Real.sqrt_nonneg _)] at hvar
  unfold phenotypeVariance
  rw [meanPhenotype_equilibriumDensity hβ hηC hρ, totalNumber_equilibriumDensity hβ hηC]
  simp_rw [equilibriumDensity_eq_gaussianPDFReal hβ hηC]
  have h : ∫ x, x ^ 2 * (equilibriumSize β γ η d C *
      gaussianPDFReal (selectedPhenotype η C) (equilibriumVariance β η C).toNNReal x) =
      equilibriumSize β γ η d C * ∫ x, (id ^ 2 : ℝ → ℝ) x ∂gaussianReal (selectedPhenotype η C)
        (equilibriumVariance β η C).toNNReal := by
    rw [integral_gaussianReal_eq_integral_smul hv, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, Pi.pow_apply, id]
    ring
  have hmean : ∫ x, id x ∂gaussianReal (selectedPhenotype η C)
      (equilibriumVariance β η C).toNNReal = selectedPhenotype η C := integral_id_gaussianReal
  rw [hmean] at hvar
  rw [h]
  field_simp
  linarith

/-- **Positivity of the Gaussian equilibrium.** For `β > 0`, `η + C > 0`, `d > 0` and
`γ_C > (β η_C)^{1/2}`, `ρ̄_C > 0` and `n̄_C(x) > 0` for every `x`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, Theorem 2 (ii), Eqs. (15)–(16).
https://doi.org/10.1186/s13062-016-0143-4 -/
theorem equilibriumDensity_pos {β γ η d C : ℝ} (hβ : 0 < β) (hηC : 0 < η + C) (hd : 0 < d)
    (hγ : √(β * effectiveGradient η C) < effectiveMaxFitness γ η C) :
    0 < equilibriumSize β γ η d C ∧ ∀ x, 0 < equilibriumDensity β γ η d C x := by
  have hρ : 0 < equilibriumSize β γ η d C := div_pos (by linarith) hd
  refine ⟨hρ, fun x => ?_⟩
  rw [equilibriumDensity_eq_gaussianPDFReal hβ hηC]
  exact mul_pos hρ (gaussianPDFReal_pos _ _ _ (variance_toNNReal_ne_zero hβ hηC))

private lemma equilibriumDensity_eq_profile (β γ η d C : ℝ) :
    equilibriumDensity β γ η d C = fun x =>
      (equilibriumSize β γ η d C * √(√(effectiveGradient η C / β)) / √(2 * π)) *
        exp (-(1 / 2) * √(effectiveGradient η C / β) * (x - selectedPhenotype η C) ^ 2) := rfl

/-- **The Gaussian is an equilibrium under a constant dose.** For `β > 0`, `η + C > 0` and
`d ≠ 0`, the Gaussian `n̄_C` is an equilibrium of the model in the sense of `IsEquilibrium`: it is
smooth and integrable, all its derivatives tend to `0` as `|x| → ∞`, and
`β n̄_C'' + R(x, ∫ n̄_C, C) n̄_C = 0`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, Theorem 2 (ii), Eq. (16); Appendix 1, proof of Lemma 1,
Eqs. (20)–(22); Appendix 2, Eq. (25). https://doi.org/10.1186/s13062-016-0143-4 -/
theorem isEquilibrium_equilibriumDensity {β γ η d C : ℝ} (hβ : 0 < β) (hηC : 0 < η + C)
    (hd : d ≠ 0) : IsEquilibrium β γ η d C (equilibriumDensity β γ η d C) := by
  set e := effectiveGradient η C with he
  have hepos : 0 < e := hηC
  set m := selectedPhenotype η C with hm
  set a := √(e / β) with ha
  have hapos : 0 < a := Real.sqrt_pos.2 (div_pos hepos hβ)
  set K := equilibriumSize β γ η d C * √(√(e / β)) / √(2 * π) with hK
  have hfun := equilibriumDensity_eq_profile β γ η d C
  rw [← he, ← hm, ← ha, ← hK] at hfun
  have hfun' : equilibriumDensity β γ η d C = fun x => K * exp (-((1 / 2) * a) * (x - m) ^ 2) := by
    rw [hfun]
    funext x
    congr 2
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfun']
    fun_prop
  · rw [equilibriumDensity_eq_profile]
    have hi := (integrable_exp_neg_mul_sq (half_pos hapos)).comp_sub_right m
    refine (hi.const_mul K).congr (ae_of_all _ fun x => ?_)
    simp only [← he, ← hm, ← ha]
    congr 2
    ring
  · intro q
    obtain ⟨p, hp⟩ := iteratedDeriv_gaussian K ((1 / 2) * a) m q
    rw [hfun', hp]
    exact tendsto_poly_mul_gaussian p (by positivity) m
  · intro x
    have hd1 : deriv (equilibriumDensity β γ η d C) = fun x =>
        K * (-(a * (x - m)) * exp (-(1 / 2) * a * (x - m) ^ 2)) := by
      funext y
      rw [hfun]
      exact ((hasDerivAt_profile a m y).const_mul K).deriv
    have hd2 : iteratedDeriv 2 (equilibriumDensity β γ η d C) x =
        K * ((a ^ 2 * (x - m) ^ 2 - a) * exp (-(1 / 2) * a * (x - m) ^ 2)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact ((hasDerivAt_profile_deriv a m x).const_mul K).deriv
    rw [hd2, totalNumber_equilibriumDensity hβ hηC, fitness_eq hηC.ne', ← he, ← hm, hfun]
    have hβa : β * a ^ 2 = e := by
      rw [ha, Real.sq_sqrt (div_pos hepos hβ).le]
      field_simp
    have hsa : √(β * e) = β * a := by
      rw [ha, show β * e = β ^ 2 * (e / β) by field_simp, Real.sqrt_mul (sq_nonneg β),
        Real.sqrt_sq hβ.le]
    have hρ : d * equilibriumSize β γ η d C = effectiveMaxFitness γ η C - √(β * e) := by
      unfold equilibriumSize
      rw [← he]
      field_simp
    simp only
    linear_combination (K * exp (-(1 / 2) * a * (x - m) ^ 2)) *
      ((x - m) ^ 2 * hβa - hρ + hsa)

/-! ### Uniqueness of the nontrivial nonnegative equilibrium -/

/-- **Uniqueness of the nontrivial nonnegative equilibrium under a constant dose.** Let `β > 0`,
`η + C > 0` and `d > 0`, and let `n` be an equilibrium in the sense of `IsEquilibrium` with
`n(x) ≥ 0` for every `x` and `n(x₀) ≠ 0` for some `x₀`. Then `γ_C > (β η_C)^{1/2}`, the total
number of `n` is `ρ̄_C = (γ_C - (β η_C)^{1/2}) / d`, and `n` is the Gaussian `n̄_C`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, Theorem 2 (ii), Eqs. (15)–(16); Appendix 1, Lemma 1 and
its proof, Eqs. (20)–(22); Appendix 2, Eq. (25). https://doi.org/10.1186/s13062-016-0143-4 -/
theorem eq_equilibriumDensity_of_isEquilibrium {β γ η d C : ℝ} (hβ : 0 < β) (hηC : 0 < η + C)
    (hd : 0 < d) {n : ℝ → ℝ} (hn : IsEquilibrium β γ η d C n) (hnn : ∀ x, 0 ≤ n x)
    {x₀ : ℝ} (hx₀ : n x₀ ≠ 0) :
    √(β * effectiveGradient η C) < effectiveMaxFitness γ η C ∧
      totalNumber n = equilibriumSize β γ η d C ∧ n = equilibriumDensity β γ η d C := by
  obtain ⟨hsmooth, hint, hdecay, hstat⟩ := hn
  set e := effectiveGradient η C with he
  have hepos : 0 < e := hηC
  set m := selectedPhenotype η C with hm
  set a := √(e / β) with ha
  have hapos : 0 < a := Real.sqrt_pos.2 (div_pos hepos hβ)
  set s := √(β * e) with hs
  have hβa : β * a ^ 2 = e := by
    rw [ha, Real.sq_sqrt (div_pos hepos hβ).le]
    field_simp
  have hsa : s = β * a := by
    rw [hs, ha, show β * e = β ^ 2 * (e / β) by field_simp, Real.sqrt_mul (sq_nonneg β),
      Real.sqrt_sq hβ.le]
  set ρ := totalNumber n with hρdef
  set lam := effectiveMaxFitness γ η C - d * ρ with hlam
  -- the Gaussian profile and its derivative
  set φ : ℝ → ℝ := fun x => exp (-(1 / 2) * a * (x - m) ^ 2) with hφdef
  set φ' : ℝ → ℝ := fun x => -(a * (x - m)) * φ x with hφ'def
  have hφ : ∀ x, HasDerivAt φ (φ' x) x := fun x => hasDerivAt_profile a m x
  have hφ' : ∀ x, HasDerivAt φ' ((a ^ 2 * (x - m) ^ 2 - a) * φ x) x :=
    fun x => hasDerivAt_profile_deriv a m x
  have hφpos : ∀ x, 0 < φ x := fun x => exp_pos _
  have hφle : ∀ x, φ x ≤ 1 := fun x => by
    rw [hφdef]
    apply exp_le_one_iff.2
    have : 0 ≤ a * (x - m) ^ 2 := mul_nonneg hapos.le (sq_nonneg _)
    nlinarith
  have hφform : φ = fun x => 1 * exp (-((1 / 2) * a) * (x - m) ^ 2) := by
    funext x
    simp only [hφdef, one_mul]
    congr 1
    ring
  have hφ'form : φ' = fun x => (Polynomial.C (-a) * (Polynomial.X - Polynomial.C m)).eval x *
      exp (-((1 / 2) * a) * (x - m) ^ 2) := by
    funext x
    simp only [hφ'def, hφdef, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X]
    rw [show -(1 / 2) * a * (x - m) ^ 2 = -((1 / 2) * a) * (x - m) ^ 2 by ring]
    ring
  have hc : 0 < (1 / 2) * a := by positivity
  have hφlim : Tendsto φ (cocompact ℝ) (𝓝 0) := by
    rw [hφform]
    simpa using tendsto_poly_mul_gaussian (Polynomial.C 1) hc m
  have hφ'lim : Tendsto φ' (cocompact ℝ) (𝓝 0) := by
    rw [hφ'form]
    exact tendsto_poly_mul_gaussian _ hc m
  -- derivatives of `n`
  have hdiff : Differentiable ℝ n := hsmooth.differentiable (by simp)
  have hsmooth' : ContDiff ℝ ∞ (deriv n) := (contDiff_infty_iff_deriv.1 hsmooth).2
  have hdiff' : Differentiable ℝ (deriv n) := hsmooth'.differentiable (by simp)
  have hn1 : ∀ x, HasDerivAt n (deriv n x) x := fun x => (hdiff x).hasDerivAt
  have hn2 : ∀ x, HasDerivAt (deriv n) (deriv (deriv n) x) x := fun x => (hdiff' x).hasDerivAt
  have hcont : Continuous n := hdiff.continuous
  have h2 : ∀ x, iteratedDeriv 2 n x = deriv (deriv n) x := fun x => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hode : ∀ x, β * deriv (deriv n) x = (e * (x - m) ^ 2 - lam) * n x := by
    intro x
    have h := hstat x
    rw [h2, fitness_eq hηC.ne', ← he, ← hm] at h
    rw [hlam]
    linear_combination h
  have hnlim : Tendsto n (cocompact ℝ) (𝓝 0) := by simpa using hdecay 0
  have hn'lim : Tendsto (deriv n) (cocompact ℝ) (𝓝 0) := by simpa using hdecay 1
  -- the Wronskian
  set W : ℝ → ℝ := fun x => deriv n x * φ x - n x * φ' x with hWdef
  have hW : ∀ x, HasDerivAt W ((s - lam) / β * (n x * φ x)) x := by
    intro x
    have h := ((hn2 x).fun_mul (hφ x)).fun_sub ((hn1 x).fun_mul (hφ' x))
    convert h using 1
    have key : (s - lam) * (n x * φ x) = β * (deriv (deriv n) x * φ x + deriv n x * φ' x -
        (deriv n x * φ' x + n x * ((a ^ 2 * (x - m) ^ 2 - a) * φ x))) := by
      linear_combination (-(φ x)) * hode x + (n x * φ x * (x - m) ^ 2) * hβa +
        (n x * φ x) * hsa
    rw [div_mul_eq_mul_div, div_eq_iff hβ.ne']
    linear_combination key
  have hWlim : Tendsto W (cocompact ℝ) (𝓝 0) := by
    have h := (hn'lim.mul hφlim).sub (hnlim.mul hφ'lim)
    simpa using h
  have hcoc : atBot ⊔ atTop = cocompact ℝ := cocompact_eq_atBot_atTop.symm
  have hWbot : Tendsto W atBot (𝓝 0) := hWlim.mono_left (hcoc ▸ le_sup_left)
  have hWtop : Tendsto W atTop (𝓝 0) := hWlim.mono_left (hcoc ▸ le_sup_right)
  have hnφint : Integrable fun x => n x * φ x := by
    refine hint.norm.mono' (hcont.mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hφpos x).le]
    calc ‖n x‖ * φ x ≤ ‖n x‖ * 1 := mul_le_mul_of_nonneg_left (hφle x) (norm_nonneg _)
      _ = ‖n x‖ := mul_one _
  have hFTC := integral_of_hasDerivAt_of_tendsto hW (hnφint.const_mul _) hWbot hWtop
  rw [integral_const_mul, sub_zero] at hFTC
  have hnφpos : 0 < ∫ x, n x * φ x :=
    integral_pos_of_continuous (hcont.mul (by fun_prop))
      (fun x => mul_nonneg (hnn x) (hφpos x).le) hnφint (mul_ne_zero hx₀ (hφpos x₀).ne')
  have hlams : lam = s := by
    have : (s - lam) / β = 0 := by
      rcases mul_eq_zero.1 hFTC with h | h
      · exact h
      · exact absurd h hnφpos.ne'
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · linarith
    · exact absurd h hβ.ne'
  -- the total number
  have hρpos : 0 < ρ := integral_pos_of_continuous hcont hnn hint hx₀
  have hρeq : ρ = equilibriumSize β γ η d C := by
    unfold equilibriumSize
    rw [← he, ← hs, ← hlams, hlam]
    field_simp
    ring
  have hγ : s < effectiveMaxFitness γ η C := by
    have : 0 < d * ρ := mul_pos hd hρpos
    linarith
  refine ⟨hγ, hρeq, ?_⟩
  -- the Wronskian vanishes, so `n / φ` is constant
  have hW0 : ∀ x, W x = 0 := by
    have hconst : ∀ x y, W x = W y := is_const_of_deriv_eq_zero
      (fun x => (hW x).differentiableAt) (fun x => by rw [(hW x).deriv, hlams]; simp)
    intro x
    have h : Tendsto W atTop (𝓝 (W x)) :=
      tendsto_const_nhds.congr fun y => hconst x y
    exact tendsto_nhds_unique h hWtop
  set q : ℝ → ℝ := fun x => n x / φ x with hqdef
  have hq : ∀ x, HasDerivAt q 0 x := by
    intro x
    have h := (hn1 x).fun_div (hφ x) (hφpos x).ne'
    convert h using 1
    have := hW0 x
    simp only [hWdef] at this
    rw [this, zero_div]
  have hqconst : ∀ x, q x = q 0 := fun x => is_const_of_deriv_eq_zero
    (fun y => (hq y).differentiableAt) (fun y => (hq y).deriv) x 0
  have hnform : n = fun x => q 0 * φ x := by
    funext x
    have h : n x / φ x = q 0 := hqconst x
    rw [← h, div_mul_cancel₀ _ (hφpos x).ne']
  -- compare constants through the total number
  set K := equilibriumSize β γ η d C * √(√(e / β)) / √(2 * π) with hK
  have hfun : equilibriumDensity β γ η d C = fun x => K * φ x := by
    rw [equilibriumDensity_eq_profile]
  have hφint : Integrable φ := by
    rw [hφform]
    simpa using (integrable_exp_neg_mul_sq hc).comp_sub_right m
  have hφintpos : 0 < ∫ x, φ x :=
    integral_pos_of_continuous (by fun_prop) (fun x => (hφpos x).le) hφint (hφpos 0).ne'
  have htot := totalNumber_equilibriumDensity (γ := γ) (d := d) hβ hηC
  rw [hfun] at htot
  unfold totalNumber at htot hρdef
  rw [integral_const_mul] at htot
  have htot' : ρ = q 0 * ∫ x, φ x := by
    rw [hρdef, hnform, integral_const_mul]
  have hqK : q 0 = K := by
    have h : (q 0 - K) * ∫ x, φ x = 0 := by
      rw [sub_mul, ← htot', htot, hρeq, sub_self]
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd h hφintpos.ne'
  rw [hnform, hfun, hqK]

/-- **Existence of a nontrivial nonnegative equilibrium under a constant dose.** For `β > 0`,
`η + C > 0` and `d > 0`, an equilibrium `n` in the sense of `IsEquilibrium` with `n ≥ 0`
everywhere and `n(x₀) ≠ 0` for some `x₀` exists if and only if `γ_C > (β η_C)^{1/2}`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, Theorem 2, Eqs. (14)–(16); Appendix 1, Lemma 1 and its
proof. https://doi.org/10.1186/s13062-016-0143-4 -/
theorem exists_isEquilibrium_iff {β γ η d C : ℝ} (hβ : 0 < β) (hηC : 0 < η + C) (hd : 0 < d) :
    (∃ n : ℝ → ℝ, IsEquilibrium β γ η d C n ∧ (∀ x, 0 ≤ n x) ∧ ∃ x₀, n x₀ ≠ 0) ↔
      √(β * effectiveGradient η C) < effectiveMaxFitness γ η C := by
  constructor
  · rintro ⟨n, hn, hnn, x₀, hx₀⟩
    exact (eq_equilibriumDensity_of_isEquilibrium hβ hηC hd hn hnn hx₀).1
  · intro hγ
    have hpos := (equilibriumDensity_pos hβ hηC hd hγ).2
    exact ⟨_, isEquilibrium_equilibriumDensity hβ hηC hd.ne', fun x => (hpos x).le, 0,
      (hpos 0).ne'⟩

/-- **An equilibrium is a stationary solution.** For real parameters, if `n̄` is an equilibrium in
the sense of `IsEquilibrium` with `n̄(x) ≥ 0` for every `x`, then `(x, t) ↦ n̄(x)` is a solution of
the model with initial datum `n̄` in the sense of `IsSolution`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Methods, Eqs. (3)–(7); Appendix 1, Eq. (20).
https://doi.org/10.1186/s13062-016-0143-4 -/
theorem isSolution_of_isEquilibrium {β γ η d C : ℝ} {n : ℝ → ℝ}
    (hn : IsEquilibrium β γ η d C n) (hnn : ∀ x, 0 ≤ n x) :
    IsSolution β γ η d C n (fun x _ => n x) := by
  obtain ⟨hsmooth, hint, hdecay, hstat⟩ := hn
  refine ⟨?_, fun x _ _ => hnn x, fun _ _ => hint, continuousOn_const, ?_,
    fun _ _ => hdecay, ?_⟩
  · have h2 : ContDiff ℝ 2 n := by simpa using contDiff_infty.1 hsmooth 2
    exact (h2.comp contDiff_fst).contDiffOn
  · intro x t _
    rw [deriv_const]
    linarith [hstat x]
  · simp

/-! ### Dependence on the dose -/

/-- **The selected phenotype increases strictly with the dose.** For `η > 0`,
`C ↦ x̄_C = C / (η + C)` is strictly increasing on `C ≥ 0`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, Theorem 2, Eq. (17), and point R7.
https://doi.org/10.1186/s13062-016-0143-4 -/
theorem strictMonoOn_selectedPhenotype {η : ℝ} (hη : 0 < η) :
    StrictMonoOn (selectedPhenotype η) (Ici 0) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  unfold selectedPhenotype
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **The selected phenotype lies strictly between the extremes under a positive dose.** For
`η > 0` and `C > 0`, `0 < x̄_C < 1`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, Theorem 2, Eq. (17), and point R7.
https://doi.org/10.1186/s13062-016-0143-4 -/
theorem selectedPhenotype_mem_Ioo {η C : ℝ} (hη : 0 < η) (hC : 0 < C) :
    selectedPhenotype η C ∈ Ioo 0 1 := by
  unfold selectedPhenotype
  exact ⟨div_pos hC (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- **The selected phenotype tends to the most resistant state at high doses.** For `η > 0`,
`x̄_C = C / (η + C) → 1` as `C → ∞`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, Theorem 2, Eq. (17), and point R7.
https://doi.org/10.1186/s13062-016-0143-4 -/
theorem tendsto_selectedPhenotype {η : ℝ} (hη : 0 < η) :
    Tendsto (selectedPhenotype η) atTop (𝓝 1) := by
  have h : Tendsto (fun C : ℝ => 1 - η / (η + C)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ η
      tendsto_id))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with C hC
  unfold selectedPhenotype
  field_simp
  ring

/-- **The equilibrium variance decreases strictly with the dose.** For `β > 0` and `η > 0`,
`C ↦ σ̄_C^2 = (β / (η + C))^{1/2}` is strictly decreasing on `C ≥ 0`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, Theorem 2, Eq. (18), and point R8.
https://doi.org/10.1186/s13062-016-0143-4 -/
theorem strictAntiOn_equilibriumVariance {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    StrictAntiOn (equilibriumVariance β η) (Ici 0) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  unfold equilibriumVariance effectiveGradient
  apply Real.sqrt_lt_sqrt (div_pos hβ (by linarith)).le
  exact div_lt_div_of_pos_left hβ (by linarith) (by linarith)

/-- **Dose derivative of the effective maximal fitness.** For real `γ`, `η` and `C` with
`η + C ≠ 0`, `dγ_C / dC = -η² / (η + C)²`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, Theorem 2, Eq. (13), and point R6.
https://doi.org/10.1186/s13062-016-0143-4 -/
theorem hasDerivAt_effectiveMaxFitness (γ : ℝ) {η C : ℝ} (hηC : η + C ≠ 0) :
    HasDerivAt (effectiveMaxFitness γ η) (-(η ^ 2 / (η + C) ^ 2)) C := by
  have h := (((hasDerivAt_id' C).const_mul η).fun_div ((hasDerivAt_id' C).const_add η)
    hηC).const_sub γ
  have hv : -(η ^ 2 / (η + C) ^ 2) = -((η * 1 * (η + C) - η * C * 1) / (η + C) ^ 2) := by
    ring
  rw [hv]
  exact h

/-- **The equilibrium cell number decreases strictly with the dose.** For `β > 0`, `η > 0` and
`d > 0`, `C ↦ ρ̄_C = (γ_C - (β η_C)^{1/2}) / d` is strictly decreasing on `C ≥ 0`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, Theorem 2, Eq. (15), and point R6.
https://doi.org/10.1186/s13062-016-0143-4 -/
theorem strictAntiOn_equilibriumSize {β γ η d : ℝ} (hβ : 0 < β) (hη : 0 < η) (hd : 0 < d) :
    StrictAntiOn (fun C => equilibriumSize β γ η d C) (Ici 0) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  unfold equilibriumSize effectiveMaxFitness effectiveGradient
  apply div_lt_div_of_pos_right _ hd
  have h1 : η * a / (η + a) < η * b / (η + b) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos hη hη]
  have h2 : √(β * (η + a)) < √(β * (η + b)) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  linarith

/-- **The drug-free case.** For real parameters, without drug (`C = 0`) the selected phenotype is
`x̄_0 = 0`, `γ_0 = γ`, `η_0 = η` and `ρ̄_0 = (γ - (β η)^{1/2}) / d`; and if `γ > 0`, `β ≥ 0` and
`η ≥ 0`, then `γ_0 ≤ (β η_0)^{1/2}` holds if and only if `γ² ≤ β η`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, Theorem 1, Eqs. (9)–(12), and Theorem 2, Eqs. (13)–(17).
https://doi.org/10.1186/s13062-016-0143-4 -/
theorem drugFree (β γ η d : ℝ) :
    selectedPhenotype η 0 = 0 ∧ effectiveMaxFitness γ η 0 = γ ∧ effectiveGradient η 0 = η ∧
      equilibriumSize β γ η d 0 = (γ - √(β * η)) / d ∧
      (0 < γ → 0 ≤ β → 0 ≤ η →
        (effectiveMaxFitness γ η 0 ≤ √(β * effectiveGradient η 0) ↔ γ ^ 2 ≤ β * η)) := by
  have h0 : effectiveMaxFitness γ η 0 = γ := by simp [effectiveMaxFitness]
  have h1 : effectiveGradient η 0 = η := by simp [effectiveGradient]
  refine ⟨by simp [selectedPhenotype], h0, h1, by rw [equilibriumSize, h0, h1], ?_⟩
  intro hγ hβ hη
  rw [h0, h1, Real.le_sqrt hγ.le (mul_nonneg hβ hη)]

end Domains.Biology.CancerGenomics.CytotoxicPhenotypeEquilibrium
