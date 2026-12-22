/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.FellerPoissonMark
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import MathlibExt.Probability.BinomialPoissonLimit

/-!
# Mark probabilities at the recursive rates of k-step evolutionary rescue

Osmond, Otto and Martin distinguish direct establishment of the first mutant from rescue through
its descendants. `stepRate` implements their first-mutant recursion, taking the conditional growth
density as input (Eq. (1) gives their Fisher geometric model choice). Its positive index is the
number of mutations in the paper's recursion, not elapsed time.

The probability theorems ask a different question: if a doomed Feller diffusion is marked at a
prescribed per-copy rate, what is the probability that at least one of `N` independent founders
ever gets a mark? Each founder starts with one copy and has unit infinitesimal variance per copy.
`probability_kStep_rescue` supplies `stepRate` as the mark intensity; it does not construct a
mutation genealogy or identify its successful paths with those marks. `probability_rescue` uses
the sum of the positive-index rates only under a separate finite-sum hypothesis. Normalization of
the conditional density and the bound on each individual rate do not ensure summability.

## References

* M. M. Osmond, S. P. Otto and G. Martin, *Genetic paths to evolutionary rescue and the
  distribution of fitness effects along them*, Genetics 214 (2020), 493–510,
  https://doi.org/10.1534/genetics.119.302890.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open MathlibExt.Probability.FellerBranchingDiffusion
open scoped ENNReal NNReal unitInterval

namespace Domains.Biology.PopulationGenetics.KStepEvolutionaryRescue

/-- For growth `m` and successful mark rate `L ≥ 0`, the probability formula for one copy
conditioned on eventual extinction in the absence of marks is `1 - exp (|m| - √(m²+2L))`.
This nonsingular expression includes `m = 0`. Outside the rate domain it is just a real
expression, with the convention `√s = 0` for `s < 0`.
Sources: Osmond, Otto and Martin (2020), Eq. (3), https://doi.org/10.1534/genetics.119.302890. -/
noncomputable def lineageRescue (m L : ℝ) : ℝ := 1 - exp (|m| - √(m ^ 2 + 2 * L))

/-- For any nonzero growth rate `m` and nonnegative mark rate `L`, the nonsingular lineage
formula equals the printed expression `1 - exp (|m|(1 - √(1 + 2L/m²)))`.
Sources: Osmond, Otto and Martin (2020), Eq. (3), https://doi.org/10.1534/genetics.119.302890. -/
theorem lineageRescue_eq_printed {m : ℝ} (hm : m ≠ 0) (L : ℝ≥0) :
    lineageRescue m L = 1 - exp (|m| * (1 - √(1 + 2 * (L : ℝ) / m ^ 2))) := by
  have hh : m ^ 2 + 2 * (L : ℝ) = m ^ 2 * (1 + 2 * (L : ℝ) / m ^ 2) := by
    field_simp [hm]
  rw [lineageRescue, hh, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq_eq_abs, mul_sub, mul_one]

/-- Let a single lineage of any growth `m` be conditioned on extinction without marks. If its
mass `Z` and decreasing no-mark events `A` on a probability space obey the doomed marked Feller
forward model with initial mass one, conditioned drift `-|m|`, and mark rate `L ≥ 0`, then its
probability of ever being marked is `p(m,L)`. No exception for critical growth is needed.
Sources: Osmond, Otto and Martin (2020), Eq. (3), https://doi.org/10.1534/genetics.119.302890. -/
theorem prob_lineageRescue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℝ → Ω → ℝ≥0} {A : ℝ → Set Ω} (m : ℝ) (L : ℝ≥0)
    (h : IsDoomedMarkedDiffusion P Z A 1 (|m|).toNNReal L) :
    P.real (⋂ n : ℕ, A n)ᶜ = lineageRescue m L := by
  rw [h.prob_ever_marked, lineageRescue, Real.coe_toNNReal _ (abs_nonneg m), sq_abs]
  simp only [NNReal.coe_one, mul_one, neg_sub]

/-- The establishment probability in the variance-one diffusion approximation for a new mutant
of growth `m`, ignoring further mutation: `1 - exp (-2m)` if `m > 0`, otherwise zero.
Sources: Osmond, Otto and Martin (2020), Eq. (4), https://doi.org/10.1534/genetics.119.302890. -/
noncomputable def establishment (m : ℝ) : ℝ := 1 - exp (-(2 * max m 0))

/-- With one initial copy and any real growth `m`, the survival probabilities at integer times
of the variance-one Feller diffusion converge to `1 - exp (-2m)` for `m > 0` and `0` otherwise.
This is a limit in the diffusion, not an equality for the discrete offspring process.
Sources: Osmond, Otto and Martin (2020), Eq. (4), https://doi.org/10.1534/genetics.119.302890. -/
theorem tendsto_establishment (m : ℝ) :
    Tendsto (fun n : ℕ => 1 - (transitionKernel (1 / 2) m n 1).real {0}) atTop
      (𝓝 (if 0 < m then 1 - exp (-(2 * m)) else 0)) := by
  have h := tendsto_transitionKernel_survival (by norm_num : (0 : ℝ) < 1 / 2) m 1
  by_cases hm : 0 < m
  · simpa [hm, max_eq_left hm.le, div_eq_mul_inv, mul_comm] using h
  · simpa [hm, max_eq_right (le_of_not_gt hm)] using h

/-- Mutation probability `U ∈ [0,1]`, maximum growth `M`, and a jointly measurable nonnegative
density `f(m' | m)`, written `density m m'`, of total mass one on `(-∞,M]` for every parent `m`.
Values of the density above `M` are ignored. Equation (1) specifies one such density;
the subsequent first-mutant decomposition only uses the density as an input.
Sources: Osmond, Otto and Martin (2020), Eqs. (1), (5)–(7),
https://doi.org/10.1534/genetics.119.302890. -/
structure MutationModel where
  /-- Mutation probability per offspring, between zero and one inclusive.
Sources: Osmond, Otto and Martin (2020), Table 1 and “Lifecycle”. -/
  U : I
  /-- Upper endpoint of mutant growth rates.
Sources: Osmond, Otto and Martin (2020), Eq. (1). -/
  maximum : ℝ
  /-- Nonnegative conditional density, taking the parent's growth rate first and the child's second.
Sources: Osmond, Otto and Martin (2020), Eqs. (1), (5)–(7). -/
  density : ℝ → ℝ → ℝ≥0
  /-- Joint measurability in parent and child growth rates.
Sources: Osmond, Otto and Martin (2020), Eqs. (1), (5)–(7), density convention. -/
  measurable_density : Measurable (Function.uncurry density)
  /-- For each parent the density integrates to one on the growth range `(-∞,maximum]`.
Sources: Osmond, Otto and Martin (2020), Eq. (1), conditional probability density. -/
  normalized : ∀ m, ∫⁻ y in Iic maximum, (density m y : ℝ≥0∞) = 1

/-- Conditional growth law of the first mutant of a parent `m`: Lebesgue measure restricted to
`(-∞,M]` and weighted by the mutation model's measurable, normalized density `f(y | m)`.
Sources: Osmond, Otto and Martin (2020), Eqs. (1), (5)–(7). -/
noncomputable def MutationModel.mutantLaw (D : MutationModel) (m : ℝ) : Measure ℝ :=
  (volume.restrict (Iic D.maximum)).withDensity fun y => (D.density m y : ℝ≥0∞)

/-- For every parent `m`, the mutation model's conditional growth law is a probability measure,
by normalization of its density on `(-∞,M]`.
Sources: Osmond, Otto and Martin (2020), Eq. (1), conditional probability density. -/
instance (D : MutationModel) (m : ℝ) : IsProbabilityMeasure (D.mutantLaw m) where
  measure_univ := by simp [MutationModel.mutantLaw, MeasureTheory.withDensity_apply, D.normalized]

private theorem integral_mutantLaw (D : MutationModel) (m : ℝ) (g : ℝ → ℝ) :
    ∫ y, g y ∂D.mutantLaw m = ∫ y in Iic D.maximum, (D.density m y : ℝ) * g y := by
  have hd : Measurable (D.density m) :=
    D.measurable_density.comp (measurable_const.prodMk measurable_id)
  rw [MutationModel.mutantLaw, integral_withDensity_eq_integral_smul hd]
  rfl

/-- The paper's recursively specified intensity `Λₖ(m)` for a parent of growth `m`, with
index zero set to zero. For one step take `U` times the mean establishment probability under the
model's mutant growth law. For `k+2` steps take `U` times the mean of the establishment-failure
probability multiplied by the mark probability at rate `Λₖ₊₁`. This defines an intensity for
each index, not a random count of paths in a mutation genealogy.
Sources: Osmond, Otto and Martin (2020), Eqs. (5)–(7),
https://doi.org/10.1534/genetics.119.302890. -/
noncomputable def MutationModel.stepRate (D : MutationModel) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, m => D.U * ∫ y, establishment y ∂D.mutantLaw m
  | k + 2, m => D.U * ∫ y, (1 - establishment y) * lineageRescue y (D.stepRate (k + 1) y)
      ∂D.mutantLaw m

/-- For any parent `m`, the first recursively specified intensity is `U ∫₀ᴹ f(y | m) p_est(y) dy`.
The integral is over `0 < y ≤ M` (empty if `M ≤ 0`) because `p_est` vanishes at nonpositive growth.
Sources: Osmond, Otto and Martin (2020), Eq. (5), https://doi.org/10.1534/genetics.119.302890. -/
theorem MutationModel.stepRate_one (D : MutationModel) (m : ℝ) :
    D.stepRate 1 m = D.U * ∫ y in Ioc 0 D.maximum, (D.density m y : ℝ) * establishment y := by
  rw [MutationModel.stepRate, integral_mutantLaw]
  congr 1
  have hh : (fun y => (D.density m y : ℝ) * establishment y) = (Ioi (0 : ℝ)).indicator
      (fun y => (D.density m y : ℝ) * establishment y) := by
    funext y
    by_cases hy : 0 < y
    · simp [hy, mem_Ioi]
    · simp [hy, mem_Ioi, establishment, max_eq_right (le_of_not_gt hy)]
  conv_lhs => rw [hh]
  have hs : Iic D.maximum ∩ Ioi 0 = Ioc 0 D.maximum := Set.ext fun _ => and_comm
  rw [setIntegral_indicator measurableSet_Ioi, hs]

/-- For every `k ≥ 2` (written `j+2`), every parent `m` and normalized conditional mutant
density `f` supported up to `M`, the recursive intensity `Λₖ(m)` is the integral of `U f(y | m)`
times the failure probability of direct establishment and the single-lineage mark probability
at intensity `Λₖ₋₁(y)`. The case `j = 0` gives the two-step integral.
Sources: Osmond, Otto and Martin (2020), Eqs. (6)–(7),
https://doi.org/10.1534/genetics.119.302890. -/
theorem MutationModel.stepRate_add_two (D : MutationModel) (j : ℕ) (m : ℝ) :
    D.stepRate (j + 2) m = D.U * ∫ y in Iic D.maximum,
      (D.density m y : ℝ) * (1 - establishment y) * lineageRescue y (D.stepRate (j + 1) y) := by
  simp only [MutationModel.stepRate, integral_mutantLaw, mul_assoc]

private theorem establishment_mem (m : ℝ) : establishment m ∈ Icc (0 : ℝ) 1 := by
  have h : -(2 * max m 0) ≤ 0 := neg_nonpos.mpr (mul_nonneg (by norm_num) (le_max_right ..))
  exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr h), sub_le_self _ (exp_pos _).le⟩

private theorem lineageRescue_mem (m : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    lineageRescue m L ∈ Icc (0 : ℝ) 1 := by
  have hh := Real.sqrt_le_sqrt (show m ^ 2 ≤ m ^ 2 + 2 * L by linarith)
  rw [Real.sqrt_sq_eq_abs] at hh
  exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (sub_nonpos.mpr hh)), sub_le_self _ (exp_pos _).le⟩

private theorem mean_mem (D : MutationModel) (m : ℝ) {g : ℝ → ℝ}
    (hg : ∀ y, g y ∈ Icc (0 : ℝ) 1) :
    (D.U : ℝ) * (∫ y, g y ∂D.mutantLaw m) ∈ Icc 0 (D.U : ℝ) := by
  have hn := integral_nonneg (μ := D.mutantLaw m) fun y => (hg y).1
  have hu : (∫ y, g y ∂D.mutantLaw m) ≤ ∫ _ : ℝ, (1 : ℝ) ∂D.mutantLaw m :=
    integral_mono_of_nonneg (ae_of_all _ fun y => (hg y).1) (integrable_const _)
      (ae_of_all _ fun y => (hg y).2)
  exact ⟨mul_nonneg D.U.2.1 hn, mul_le_of_le_one_right D.U.2.1 (by simpa using hu)⟩

/-- For each mutation-model kernel and every natural `k`, including the zero-index sentinel,
the rate `Λₖ` is measurable in parental growth, and for every parent is between `0` and `U`.
In particular the conditional expectations in the recursion have bounded measurable integrands.
Sources: derived here from Osmond, Otto and Martin (2020), Eqs. (3)–(7). -/
theorem MutationModel.stepRate_spec (D : MutationModel) (k : ℕ) :
    Measurable (D.stepRate k) ∧ ∀ m, D.stepRate k m ∈ Icc 0 (D.U : ℝ) := by
  have hmean {g : ℝ → ℝ} (hg : Measurable g) :
      Measurable (fun m => (D.U : ℝ) * ∫ y, g y ∂D.mutantLaw m) := by
    simp_rw [integral_mutantLaw]
    apply measurable_const.mul
    have hd : Measurable fun p : ℝ × ℝ => (D.density p.1 p.2 : ℝ) :=
      D.measurable_density.coe_nnreal_real
    exact ((hd.mul (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
  have he : Measurable establishment := by unfold establishment; fun_prop
  induction k with
  | zero => exact ⟨measurable_const, fun _ => ⟨le_rfl, D.U.2.1⟩⟩
  | succ k ih =>
    cases k with
    | zero => exact ⟨hmean he, fun m => mean_mem D m establishment_mem⟩
    | succ j =>
      refine ⟨hmean ((measurable_const.sub he).mul ?_), fun m => mean_mem D m (fun y => ?_)⟩
      · unfold lineageRescue
        have hm := ih.1
        fun_prop
      · have h₁ := establishment_mem y
        have h₂ := lineageRescue_mem y (ih.2 y).1
        exact ⟨mul_nonneg (sub_nonneg.mpr h₁.2) h₂.1,
          (mul_le_of_le_one_right (sub_nonneg.mpr h₁.2) h₂.2).trans (sub_le_self _ h₁.1)⟩

private theorem founder_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m₀ : ℝ} (hm : m₀ < 0) {L : ℝ≥0}
    {Z : ℝ → Ω → ℝ≥0} {A : ℝ → Set Ω}
    (h : IsDoomedMarkedDiffusion P Z A 1 (-m₀).toNNReal L) (N : ℕ) :
    (Measure.pi fun _ : Fin N => P).real (univ.pi fun _ => ⋂ n : ℕ, A n)ᶜ =
      1 - (1 - lineageRescue m₀ L) ^ N := by
  have hmeas : MeasurableSet (⋂ n : ℕ, A n) := MeasurableSet.iInter fun n =>
    h.measurable_unmarked n (by positivity)
  have hp := prob_lineageRescue m₀ L (by simpa only [abs_of_neg hm] using h)
  rw [measureReal_compl hmeas, probReal_univ] at hp
  have heq : (P (⋂ n : ℕ, A n)).toReal = 1 - lineageRescue m₀ L := by
    change P.real _ = _
    linarith only [hp]
  rw [measureReal_compl (MeasurableSet.univ_pi fun _ => hmeas), probReal_univ,
    measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, heq]

/-- For a mutation model `D`, negative wild-type growth `m₀`, and `j ≥ 0`, prescribe
`Λ = D.stepRate (j+1) m₀` as the per-copy marking intensity. Suppose a single founder on a
probability space satisfies the doomed marked diffusion's weak forward equation at that intensity,
with initial mass one, drift `m₀`, measurable mass, decreasing measurable no-mark events from
the whole space, and almost-sure extinction. Among `N` independent such founders (also `N = 0`),
the probability of at least one mark is `1 - (1 - p(m₀,Λ))^N`. The hypothesis supplies the
mark intensity; the conclusion does not identify a mark with a descendant carrying `j+1` mutations.
Sources: Osmond, Otto and Martin (2020), Eqs. (2)–(7) and Fig. 3. -/
theorem MutationModel.probability_kStep_rescue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : MutationModel) {m₀ : ℝ} (hm : m₀ < 0) (j N : ℕ)
    {Z : ℝ → Ω → ℝ≥0} {A : ℝ → Set Ω} (h : IsDoomedMarkedDiffusion P Z A 1
      (-m₀).toNNReal (D.stepRate (j + 1) m₀).toNNReal) :
    (Measure.pi fun _ : Fin N => P).real (univ.pi fun _ => ⋂ n : ℕ, A n)ᶜ =
      1 - (1 - lineageRescue m₀ (D.stepRate (j + 1) m₀)) ^ N := by
  simpa only [Real.coe_toNNReal _ ((D.stepRate_spec (j + 1)).2 m₀).1] using
    founder_probability hm h N

/-- For a mutation model and negative wild-type growth `m₀`, **assume** `HasSum` of the
positive-index rates `Λ₁(m₀), Λ₂(m₀), …` to a finite `L ≥ 0`. This is an extra hypothesis:
`MutationModel` alone does not guarantee convergence. Suppose a single founder on a probability
space satisfies the doomed marked diffusion's weak forward equation at per-copy intensity `L`,
with initial mass one, drift `m₀`, measurable mass, decreasing measurable no-mark events from
the whole space, and almost-sure extinction. Among `N` independent such founders (also `N = 0`),
the probability of at least one mark is `1 - (1 - p(m₀,∑ᵢ Λᵢ(m₀)))^N`, with `i` starting at one.
No conclusion is asserted for divergent rates, or about a union of genealogical path events.
Sources: Osmond, Otto and Martin (2020), Eqs. (2), (3), (5)–(7),
https://doi.org/10.1534/genetics.119.302890. -/
theorem MutationModel.probability_rescue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : MutationModel) {m₀ : ℝ} (hm : m₀ < 0) {L : ℝ≥0}
    (hs : HasSum (fun k : ℕ => D.stepRate (k + 1) m₀) (L : ℝ))
    {Z : ℝ → Ω → ℝ≥0} {A : ℝ → Set Ω}
    (h : IsDoomedMarkedDiffusion P Z A 1 (-m₀).toNNReal L) (N : ℕ) :
    (Measure.pi fun _ : Fin N => P).real (univ.pi fun _ => ⋂ n : ℕ, A n)ᶜ =
      1 - (1 - lineageRescue m₀ (∑' k : ℕ, D.stepRate (k + 1) m₀)) ^ N := by
  rw [hs.tsum_eq]
  exact founder_probability hm h N

/-- If the one-founder success probabilities `pₙ ∈ [0,1]` tend to zero and the natural founder
counts satisfy `Nₙ pₙ → r ≥ 0`, then the exact independent-founder probabilities tend to
`1 - exp (-r)`. This is the rare-event interpretation of the approximation, not a finite-sample
equality.
Sources: Osmond, Otto and Martin (2020), Eq. (2), https://doi.org/10.1534/genetics.119.302890. -/
theorem tendsto_rare_founder_rescue {N : ℕ → ℕ} {p : ℕ → I} {r : ℝ≥0}
    (hp : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0))
    (hN : Tendsto (fun n => (N n : ℝ) * p n) atTop (𝓝 (r : ℝ))) :
    Tendsto (fun n => 1 - (1 - (p n : ℝ)) ^ N n) atTop (𝓝 (1 - exp (-(r : ℝ)))) := by
  simpa [binomial_real_singleton, poissonMeasure_real_singleton] using
    (tendsto_binomial_real_singleton_poisson hp hN 0).const_sub 1

end Domains.Biology.PopulationGenetics.KStepEvolutionaryRescue
