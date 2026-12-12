/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Probability.Distributions.PoissonKernel

/-!
# Spatio-temporal Poisson relative-risk model

Areas `i` have populations `P i j` in age groups `j`, and `f j` is the national incidence in age
group `j`. The expected count of area `i` by indirect standardization is `E_i = ∑_j f_j P_{ij}`
(`expectedCount`). The observed counts `O_{it}` (area `i`, day `t`) follow
`O_{it} ~ Poisson (E_i μ_{it})` with

`log μ_{it} = α + ∑_k β_k X_{ik} + p (X_{i,t-ℓ}) + s_i + u_i + δ_t + ε_t`

(`logRelativeRisk`), where `X_{ik}` are area-level covariates, `p` is a cubic polynomial in a
covariate lagged by `ℓ` days, `s_i` is a spatially structured effect with the Besag intrinsic
conditional autoregressive prior on the contiguity graph (given the others, `s_i` is normal with
mean the average of `s` over the `n_i` neighbours of `i` and variance `σ_s² / n_i`:
`icarConditionalLaw`), `u_i` and `ε_t` are independent Gaussian effects (`gaussianEffectsLaw`), and
`δ_t` is a second-order random walk (`δ_t - 2 δ_{t-1} + δ_{t-2}` independent normal with mean zero
and common variance: `secondDifference`).

The intrinsic autoregressive and random-walk priors are improper: their log densities
`icarLogDensity` and `rw2LogDensity` (up to an additive constant) are invariant under adding a
constant to all `s_i` and a constant or a linear trend in `t` to `δ_t`, so a sum-to-zero
constraint is needed to identify them separately from `α`. `icarLogDensity_update_sub` shows that
`icarLogDensity` has the stated conditional laws.

Source: Á. Briz-Redón and Á. Serrano-Aroca, "A spatio-temporal analysis for exploring the effect of
temperature on COVID-19 early evolution in Spain", Science of the Total Environment 728 (2020),
138811, Data (Eq. 1), Methodology, "Statistical modelling approach", Eq. (2), and Results,
<https://doi.org/10.1016/j.scitotenv.2020.138811>.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.SpatioTemporalPoissonRelativeRisk

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Area Age : Type*} [Fintype Area] [Fintype Age]

/-- The expected count `E_i = ∑_j f_j P_{ij}` of area `i` by indirect standardization: the
national incidence `f j` in each age group `j` applied to the area's population `P i j`. -/
def expectedCount (f : Age → ℝ) (P : Area → Age → ℝ) (i : Area) : ℝ := ∑ j, f j * P i j

/-- A cubic polynomial `x ↦ c₀ + c₁ x + c₂ x² + c₃ x³`. -/
structure CubicPolynomial where
  /-- The constant coefficient. -/
  c₀ : ℝ
  /-- The coefficient of `x`. -/
  c₁ : ℝ
  /-- The coefficient of `x²`. -/
  c₂ : ℝ
  /-- The coefficient of `x³`. -/
  c₃ : ℝ

/-- The value of a cubic polynomial at `x`. -/
def CubicPolynomial.eval (p : CubicPolynomial) (x : ℝ) : ℝ :=
  p.c₀ + p.c₁ * x + p.c₂ * x ^ 2 + p.c₃ * x ^ 3

/-- The log relative risk `log μ_{it} = α + ∑_k β_k X_{ik} + p (Z_{i,t-ℓ}) + s_i + u_i + δ_t +
ε_t` of area `i` on day `t`, for the intercept `α`, covariate coefficients `β`, area-level
covariates `X`, the cubic polynomial `p` of the covariate series `Z` lagged by `ℓ` days, the
spatially structured effects `s`, the unstructured area effects `u`, the temporal trend `δ` and the
unstructured day effects `ε`. -/
def logRelativeRisk {K : ℕ} (α : ℝ) (β : Fin K → ℝ) (X : Area → Fin K → ℝ) (p : CubicPolynomial)
    (ℓ : ℤ) (Z : Area → ℤ → ℝ) (s u : Area → ℝ) (δ ε : ℕ → ℝ) (i : Area) (t : ℕ) : ℝ :=
  α + ∑ k, β k * X i k + p.eval (Z i ((t : ℤ) - ℓ)) + s i + u i + δ t + ε t

/-- The relative risk `μ_{it} = exp (log μ_{it})` of area `i` on day `t`. -/
noncomputable def relativeRisk {K : ℕ} (α : ℝ) (β : Fin K → ℝ) (X : Area → Fin K → ℝ)
    (p : CubicPolynomial) (ℓ : ℤ) (Z : Area → ℤ → ℝ) (s u : Area → ℝ) (δ ε : ℕ → ℝ) (i : Area)
    (t : ℕ) : ℝ :=
  Real.exp (logRelativeRisk α β X p ℓ Z s u δ ε i t)

/-- The law of the observed counts `O_{it}` for `T` days, given the expected counts `E` and the
relative risks `μ`: independent Poisson variables with means `E_i μ_{it}`
(`log E_i` is the offset). Negative means, which do not occur for nonnegative `E`, are read as
`0`. -/
noncomputable def countLaw (T : ℕ) (E : Area → ℝ) (μ : Area → ℕ → ℝ) :
    Measure (Area × Fin T → ℕ) :=
  Measure.pi fun x => poissonMeasure (E x.1 * μ x.1 x.2).toNNReal

/-- The conditional mean of the Besag intrinsic autoregressive effect `s i` given the others: the
average of `s` over the neighbours of `i` in the contiguity graph `adj`. -/
noncomputable def icarConditionalMean (adj : Area → Area → Prop) [DecidableRel adj]
    (s : Area → ℝ) (i : Area) : ℝ :=
  (∑ j ∈ Finset.univ.filter (adj i), s j) / (Finset.univ.filter (adj i)).card

/-- The conditional law of the Besag intrinsic autoregressive effect `s i` given the others:
normal with mean the average of `s` over the `n_i` neighbours of `i` and variance `σ_s² / n_i`
(`varS` is `σ_s²`). -/
noncomputable def icarConditionalLaw (adj : Area → Area → Prop) [DecidableRel adj] (varS : ℝ≥0)
    (s : Area → ℝ) (i : Area) : Measure ℝ :=
  gaussianReal (icarConditionalMean adj s i) (varS / (Finset.univ.filter (adj i)).card)

/-- The log density, up to an additive constant, of the improper Besag intrinsic autoregressive
prior on the contiguity graph `adj`: `-(1 / (2 σ_s²)) ∑_{i ~ j} (s_i - s_j)²` over the unordered
pairs of neighbours (`varS` is `σ_s²`). -/
noncomputable def icarLogDensity (adj : Area → Area → Prop) [DecidableRel adj] (varS : ℝ)
    (s : Area → ℝ) : ℝ :=
  -(1 / (4 * varS)) * ∑ i, ∑ j, if adj i j then (s i - s j) ^ 2 else 0

/-- The second difference `δ_t - 2 δ_{t-1} + δ_{t-2}` of the temporal effect at day `t`, for
`t ≥ 2`. -/
def secondDifference (δ : ℕ → ℝ) (t : ℕ) : ℝ := δ (t + 2) - 2 * δ (t + 1) + δ t

/-- The log density, up to an additive constant, of the improper second-order random-walk prior on
the effects `δ_0, …, δ_{T-1}`: the second differences are independent normal with mean zero and
common variance `varδ`. -/
noncomputable def rw2LogDensity (T : ℕ) (varδ : ℝ) (δ : ℕ → ℝ) : ℝ :=
  -(1 / (2 * varδ)) * ∑ t ∈ Finset.range (T - 2), (secondDifference δ t) ^ 2

/-- The law of independent Gaussian effects with mean zero and common variance `v`, such as the
unstructured area effects `u_i` and day effects `ε_t`. -/
noncomputable def gaussianEffectsLaw (ι : Type*) [Fintype ι] (v : ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 v

/-- The expected counts add up to the national total: `∑_i E_i = ∑_j f_j ∑_i P_{ij}`, so they are
calibrated to the overall count when `f` are the observed national age-specific incidences. -/
theorem sum_expectedCount (f : Age → ℝ) (P : Area → Age → ℝ) :
    ∑ i, expectedCount f P i = ∑ j, f j * ∑ i, P i j := by
  simp only [expectedCount, Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype Area] [Fintype Age] in
/-- With every effect zero and `α = 0` the relative risk is `1`: the mean count is the
age-standardized expectation `E_i`. -/
theorem relativeRisk_eq_one {K : ℕ} (β : Fin K → ℝ) (X : Area → Fin K → ℝ) (ℓ : ℤ)
    (Z : Area → ℤ → ℝ) (hβ : β = 0) (i : Area) (t : ℕ) :
    relativeRisk 0 β X ⟨0, 0, 0, 0⟩ ℓ Z (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) i t
      = 1 := by
  simp [relativeRisk, logRelativeRisk, CubicPolynomial.eval, hβ]

/-- **Calibration of the counts.** With nonnegative expected counts, each count `O_{it}` has mean
`E_i μ_{it}`; in particular, with all effects zero and `α = 0`, `E[O_{it}] = E_i`. -/
theorem integral_countLaw (T : ℕ) (E : Area → ℝ) (μ : Area → ℕ → ℝ) (hE : ∀ i, 0 ≤ E i)
    (hμ : ∀ i t, 0 ≤ μ i t) (i : Area) (t : Fin T) :
    ∫ x, (x (i, t) : ℝ) ∂countLaw T E μ = E i * μ i t := by
  have hm : ∀ x : Area × Fin T, IsProbabilityMeasure
      (poissonMeasure (E x.1 * μ x.1 x.2).toNNReal) := fun x => inferInstance
  have hmp := measurePreserving_eval (fun x : Area × Fin T =>
    poissonMeasure (E x.1 * μ x.1 x.2).toNNReal) (i, t)
  have h : ∫ x, (x (i, t) : ℝ) ∂countLaw T E μ =
      ∫ n, (n : ℝ) ∂(poissonMeasure (E i * μ i t).toNNReal) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply _).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    rfl
  rw [h, integral_natCast_poissonMeasure]
  simp [Real.coe_toNNReal _ (mul_nonneg (hE i) (hμ i t))]

/-- The intrinsic autoregressive prior is invariant under adding a constant to all `s_i`. -/
theorem icarLogDensity_add_const (adj : Area → Area → Prop) [DecidableRel adj] (varS : ℝ)
    (s : Area → ℝ) (c : ℝ) :
    icarLogDensity adj varS (fun i => s i + c) = icarLogDensity adj varS s := by
  simp [icarLogDensity]

/-- **The density matches the conditional laws.** For a symmetric contiguity graph without loops,
the log density `icarLogDensity` changes with `s i` as the log density of the normal law
`icarConditionalLaw` with mean the average `m` of `s` over the `n_i` neighbours and variance
`σ_s² / n_i`: for all `x, y`, the difference of the log densities at `s i = x` and `s i = y` is
`-(n_i / (2 σ_s²)) ((x - m)² - (y - m)²)`. -/
theorem icarLogDensity_update_sub [DecidableEq Area] (adj : Area → Area → Prop)
    [DecidableRel adj]
    (hsymm : ∀ a b, adj a b → adj b a) (hirr : ∀ a, ¬ adj a a) {varS : ℝ} (hv : varS ≠ 0)
    (s : Area → ℝ) (i : Area) (hn : (Finset.univ.filter (adj i)).Nonempty) (x y : ℝ) :
    icarLogDensity adj varS (Function.update s i x) -
        icarLogDensity adj varS (Function.update s i y) =
      -((Finset.univ.filter (adj i)).card / (2 * varS)) *
        ((x - icarConditionalMean adj s i) ^ 2 - (y - icarConditionalMean adj s i) ^ 2) := by
  set N := Finset.univ.filter (adj i) with hN
  have hcard : (0 : ℝ) < N.card := by exact_mod_cast hn.card_pos
  have key : ∀ a, (∑ b, if adj a b then (Function.update s i x a - Function.update s i x b) ^ 2
        else 0) - (∑ b, if adj a b then (Function.update s i y a - Function.update s i y b) ^ 2
        else 0) =
      if a = i then ∑ b ∈ N, ((x - s b) ^ 2 - (y - s b) ^ 2)
      else if adj a i then (s a - x) ^ 2 - (s a - y) ^ 2 else 0 := by
    intro a
    rw [← Finset.sum_sub_distrib]
    by_cases ha : a = i
    · subst ha
      simp only [ite_true, Function.update_self]
      rw [hN, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : adj a b
      · have : b ≠ a := fun h => hirr a (h ▸ hb)
        simp [hb, Function.update_of_ne this]
      · simp [hb]
    · simp only [ha, ite_false]
      rw [Finset.sum_eq_single i]
      · by_cases hai : adj a i
        · simp [hai, Function.update_of_ne ha]
        · simp [hai]
      · intro b _ hb
        by_cases hab : adj a b
        · simp [hab, Function.update_of_ne ha, Function.update_of_ne hb]
        · simp [hab]
      · simp
  have hsum : ∑ a, ((∑ b, if adj a b then (Function.update s i x a - Function.update s i x b) ^ 2
        else 0) - (∑ b, if adj a b then (Function.update s i y a - Function.update s i y b) ^ 2
        else 0)) = 2 * ∑ b ∈ N, ((x - s b) ^ 2 - (y - s b) ^ 2) := by
    simp_rw [key]
    have h1 : ∀ a, (if a = i then ∑ b ∈ N, ((x - s b) ^ 2 - (y - s b) ^ 2)
        else if adj a i then (s a - x) ^ 2 - (s a - y) ^ 2 else 0) =
        (if a = i then ∑ b ∈ N, ((x - s b) ^ 2 - (y - s b) ^ 2) else 0) +
          (if a ∈ N then (x - s a) ^ 2 - (y - s a) ^ 2 else 0) := by
      intro a
      by_cases ha : a = i
      · subst ha
        have : a ∉ N := by simp [hN, hirr a]
        simp [this]
      · have hmem : a ∈ N ↔ adj a i := by
          simp only [hN, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hsymm _ _, hsymm _ _⟩
        by_cases hai : adj a i
        · simp [ha, hai, hmem.2 hai, sub_sq]
          ring
        · simp [ha, hai, mt hmem.1 hai]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, ← Finset.sum_filter]
    simp only [Finset.mem_univ, ite_true]
    have : Finset.univ.filter (· ∈ N) = N := by ext; simp
    rw [this]
    ring
  have hA : ∑ b ∈ N, ((x - s b) ^ 2 - (y - s b) ^ 2) =
      N.card * (x ^ 2 - y ^ 2) - 2 * (x - y) * ∑ b ∈ N, s b := by
    have : ∀ b ∈ N, (x - s b) ^ 2 - (y - s b) ^ 2 = (x ^ 2 - y ^ 2) - 2 * (x - y) * s b := by
      intro b _; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum]
    simp
  unfold icarLogDensity
  rw [← mul_sub, ← Finset.sum_sub_distrib, hsum, hA]
  unfold icarConditionalMean
  rw [← hN]
  field_simp
  ring

/-- The second-order random-walk prior is invariant under adding a constant and a linear trend
to the effects `δ_t`. -/
theorem rw2LogDensity_add_affine (T : ℕ) (varδ : ℝ) (δ : ℕ → ℝ) (a b : ℝ) :
    rw2LogDensity T varδ (fun t => δ t + a + b * t) = rw2LogDensity T varδ δ := by
  unfold rw2LogDensity secondDifference
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  push_cast
  ring_nf

end Domains.Biology.Epidemiology.SpatioTemporalPoissonRelativeRisk
