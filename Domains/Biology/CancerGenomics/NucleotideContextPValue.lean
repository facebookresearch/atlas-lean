/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NucleotideContext
public import Mathlib.Probability.StrongLaw

/-!
# Nucleotide-context test for cancer driver genes

MutPanning (Dietlein et al. 2020) assigns a gene `g` with observed nonsynonymous count vector
`v₀` (total `n₀ = ∑ᵢ v₀ᵢ`) a `p`-value by Monte Carlo simulation: it draws random scenarios, count
vectors from the joint null law `P = nullLaw q m` of the gene's passenger mutations (the total
from the regional law `q = P(· ∣ s)`, the positions from the multinomial law weighted by the
context-dependent mutabilities `λ`), and reports the fraction of scenarios that have at least
`n₀` nonsynonymous mutations **and** a joint null probability lower than that of the observed
data. A gene is therefore significant when it carries too many mutations for its regional rate
or when its mutations sit at low-mutability positions that passengers rarely hit.

This file defines the exact `p`-value that the simulated fraction estimates, the null
probability of the set of such scenarios,

`p(v₀) = P{v : n₀ ≤ ∑ᵢ vᵢ ∧ P(v) < P(v₀)}`,

and proves its basic properties and the almost sure convergence of the simulated fraction.

## Main definitions

* `contextPValue q m v₀`: the exact nucleotide-context `p`-value of the observed count vector
  `v₀`.

## Main results

* `contextPValue_eq_tsum`, `contextPValue_nonneg`, `contextPValue_le_one`: the `p`-value is the
  null mass of the scenarios at least as extreme as `v₀` and lies in `[0, 1]`.
* `contextPValue_add_nullLaw_le_one`: the observed configuration itself never counts, so
  `p(v₀) + P(v₀) ≤ 1`.
* `contextPValue_le_tail`, `contextPValue_le_lowerProb`: the `p`-value is at most the regional
  tail `P(N ≥ n₀)` and at most the null probability of a strictly less probable configuration.
* `contextPValue_le_contextPValue`: a configuration with at least as many mutations and at most
  the null probability of another is at least as significant.
* `contextPValue_eq_tail_mul_cond`: the `p`-value is the regional tail `P(N ≥ n₀)` times the
  conditional probability, given at least `n₀` mutations, of a strictly smaller null probability.
* `contextPValue_pure`: with a deterministic total, the test is the exact multinomial test of
  the positions.
* `tendsto_scenarioFraction`: the fraction of extreme scenarios among independent draws from
  the null law converges almost surely to `contextPValue q m v₀`.

## References

* F. Dietlein, D. Weghorn, A. Taylor-Weiner, A. Richters, B. Reardon, D. Liu, E. S. Lander,
  E. M. Van Allen and S. R. Sunyaev, *Identification of cancer driver genes based on nucleotide
  context*, Nat. Genet. 52 (2020), 208–218, Results, "A framework for identifying driver genes
  in cancer", and Online Methods, "Statistical analyses to identify driver genes" (fourth step),
  https://doi.org/10.1038/s41588-019-0572-y (PMC7031046).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal
open Domains.Biology.CancerGenomics.NucleotideContext

namespace Domains.Biology.CancerGenomics.NucleotideContextPValue

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Nucleotide-context p-value of a gene.** For a regional law `q` on `ℕ` (the law
`P(n ∣ s)` of the gene's nonsynonymous count given its synonymous count `s`), positive
context-dependent mutabilities `λ` on the gene's candidate nonsynonymous mutations `ι`, and the
observed count vector `v₀` with `n₀ = ∑ᵢ v₀ᵢ` mutations, the probability under the joint null
law `P = nullLaw q m`, `P(n, v ∣ s; λ) = P(n ∣ s) · P(v ∣ n; λ)`, that a random scenario `v` has
at least as many mutations as observed and a strictly smaller joint null probability:

`p(v₀) = P{v : n₀ ≤ ∑ᵢ vᵢ ∧ P(v) < P(v₀)}` (`contextPValue_eq_tsum`).

It is the value that the fraction of such scenarios among independent simulated scenarios
converges to (`tendsto_scenarioFraction`). Ties in the joint null probability do not count, so
`v₀` itself never counts (`contextPValue_add_nullLaw_le_one`).

Source: F. Dietlein et al., *Identification of cancer driver genes based on nucleotide
context*, Nat. Genet. 52 (2020), 208–218, Results, "A framework for identifying driver genes in
cancer" (Eq. (1) and the `p`-value of gene `g`), and Online Methods, "Statistical analyses to
identify driver genes" (fourth step), https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
noncomputable def contextPValue (q : PMF ℕ) (m : Mutability ι) (v₀ : ι → ℕ) : ℝ :=
  ((nullLaw q m).toOuterMeasure (extremeSet q m v₀)).toReal

/-- The mass of a set under a probability mass function is finite. -/
private lemma toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ∞ := by
  rw [PMF.toOuterMeasure_apply]
  exact p.tsum_coe_indicator_ne_top s

/-- The mass of a set under a probability mass function is at most one. -/
private lemma toOuterMeasure_le_one {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]
  exact tsum_le_tsum fun a => Set.indicator_le_self s p a

/-- **The p-value as a sum over scenarios.** For a regional law `q`, mutabilities `λ` and an
observed count vector `v₀`, the nucleotide-context `p`-value is the sum of the joint null
probabilities `P(v)` over the count vectors `v` with `∑ᵢ v₀ᵢ ≤ ∑ᵢ vᵢ` and `P(v) < P(v₀)`:
`p(v₀) = ∑'_v 1[v ∈ extremeSet q m v₀] · P(v)`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer", https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem contextPValue_eq_tsum (q : PMF ℕ) (m : Mutability ι) (v₀ : ι → ℕ) :
    contextPValue q m v₀ =
      ∑' v, (extremeSet q m v₀).indicator (fun v => (nullLaw q m v).toReal) v := by
  rw [contextPValue, PMF.toOuterMeasure_apply,
    ENNReal.tsum_toReal_eq fun v => ne_top_of_le_ne_top ((nullLaw q m).apply_ne_top v)
      (Set.indicator_le_self _ _ v)]
  congr 1
  funext v
  by_cases hv : v ∈ extremeSet q m v₀ <;> simp [hv]

/-- **The p-value is nonnegative.** For a regional law `q`, mutabilities `λ` and an observed
count vector `v₀`, `0 ≤ p(v₀)`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer", https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem contextPValue_nonneg (q : PMF ℕ) (m : Mutability ι) (v₀ : ι → ℕ) :
    0 ≤ contextPValue q m v₀ :=
  ENNReal.toReal_nonneg

/-- **The p-value is at most one.** For a regional law `q`, mutabilities `λ` and an observed
count vector `v₀`, `p(v₀) ≤ 1`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer", https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem contextPValue_le_one (q : PMF ℕ) (m : Mutability ι) (v₀ : ι → ℕ) :
    contextPValue q m v₀ ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact toOuterMeasure_le_one _ _)

/-- **The observed configuration does not count.** For a regional law `q`, mutabilities `λ`
and an observed count vector `v₀`, the `p`-value and the joint null probability of `v₀` itself
add up to at most one: `p(v₀) + P(v₀) ≤ 1`, because `v₀` does not have a strictly smaller null
probability than itself. In particular `p(v₀) < 1` whenever `P(v₀) > 0`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer" (scenarios with a joint probability lower than that of the
observed data), https://doi.org/10.1038/s41588-019-0572-y (PMC7031046). -/
theorem contextPValue_add_nullLaw_le_one (q : PMF ℕ) (m : Mutability ι) (v₀ : ι → ℕ) :
    contextPValue q m v₀ + (nullLaw q m v₀).toReal ≤ 1 := by
  set P := nullLaw q m
  set S := extremeSet q m v₀
  have hv₀ : v₀ ∉ S := fun h => lt_irrefl _ h.2
  have hsum : P.toOuterMeasure S + P v₀ ≤ 1 := by
    rw [PMF.toOuterMeasure_apply, ← PMF.toOuterMeasure_apply_singleton P v₀,
      PMF.toOuterMeasure_apply, ← tsum_add, ← P.tsum_coe]
    refine tsum_le_tsum fun v => ?_
    by_cases hv : v ∈ S
    · have hne : v ≠ v₀ := fun h => hv₀ (h ▸ hv)
      simp [Set.indicator_of_mem hv, hne]
    · rw [Set.indicator_of_notMem hv, zero_add]
      exact Set.indicator_le_self _ _ v
  have hfin : P.toOuterMeasure S + P v₀ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hsum
  rw [contextPValue, ← ENNReal.toReal_add (toOuterMeasure_ne_top P S) (P.apply_ne_top v₀)]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hsum)

/-- **Regional tail bound.** For a regional law `q`, mutabilities `λ` and an observed count
vector `v₀` with `n₀ = ∑ᵢ v₀ᵢ` mutations, the `p`-value is at most the probability that the
regional law gives at least `n₀` mutations: `p(v₀) ≤ q{n : n₀ ≤ n} = P(N ≥ n₀)`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer", https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem contextPValue_le_tail (q : PMF ℕ) (m : Mutability ι) (v₀ : ι → ℕ) :
    contextPValue q m v₀ ≤ (q.toOuterMeasure {n | ∑ i, v₀ i ≤ n}).toReal := by
  have hmap : q.toOuterMeasure {n | ∑ i, v₀ i ≤ n} =
      (nullLaw q m).toOuterMeasure ((fun v => ∑ i, v i) ⁻¹' {n | ∑ i, v₀ i ≤ n}) := by
    rw [← PMF.toOuterMeasure_map_apply, map_sum_nullLaw]
  rw [contextPValue, hmap]
  exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((nullLaw q m).toOuterMeasure_mono fun _ hv => hv.1.1)

/-- **Context bound.** For a regional law `q`, mutabilities `λ` and an observed count vector
`v₀`, the `p`-value is at most the null probability that a scenario has a strictly smaller
joint null probability than `v₀`, whatever its number of mutations:
`p(v₀) ≤ P{v : P(v) < P(v₀)}`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer", https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem contextPValue_le_lowerProb (q : PMF ℕ) (m : Mutability ι) (v₀ : ι → ℕ) :
    contextPValue q m v₀ ≤
      ((nullLaw q m).toOuterMeasure {v | nullLaw q m v < nullLaw q m v₀}).toReal :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((nullLaw q m).toOuterMeasure_mono fun _ hv => hv.1.2)

/-- **More extreme data are more significant.** For a regional law `q`, mutabilities `λ` and
two count vectors `v₀`, `v₁`, if `v₀` has at least as many mutations as `v₁`,
`∑ᵢ v₁ᵢ ≤ ∑ᵢ v₀ᵢ`, and at most its joint null probability, `P(v₀) ≤ P(v₁)`, then
`p(v₀) ≤ p(v₁)`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer", https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem contextPValue_le_contextPValue (q : PMF ℕ) (m : Mutability ι) {v₀ v₁ : ι → ℕ}
    (hn : ∑ i, v₁ i ≤ ∑ i, v₀ i) (hP : nullLaw q m v₀ ≤ nullLaw q m v₁) :
    contextPValue q m v₀ ≤ contextPValue q m v₁ :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((nullLaw q m).toOuterMeasure_mono fun _ hv => ⟨hn.trans hv.1.1, hv.1.2.trans_le hP⟩)

/-- **Deterministic total: the exact multinomial test of positions.** If the regional law is
the point mass at `n` (no uncertainty in the number of mutations), and the observed count
vector `v₀` has exactly `n` mutations, the nucleotide-context `p`-value is the total positional
probability of the placements of `n` mutations that are strictly less probable than the
observed one:

`p(v₀) = ∑_{v : ∑ᵢ vᵢ = n, P(v ∣ n; λ) < P(v₀ ∣ n; λ)} P(v ∣ n; λ)`,

the sum running over the finite set `piAntidiag univ n` of count vectors with total `n`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer" (second factor of Eq. (1)),
https://doi.org/10.1038/s41588-019-0572-y (PMC7031046). -/
theorem contextPValue_pure (m : Mutability ι) {n : ℕ} {v₀ : ι → ℕ} (hv₀ : ∑ i, v₀ i = n) :
    contextPValue (PMF.pure n) m v₀ =
      ∑ v ∈ (piAntidiag univ n).filter (fun v => positionalProb m n v < positionalProb m n v₀),
        positionalProb m n v := by
  have hnull : ∀ v : ι → ℕ, nullLaw (PMF.pure n) m v =
      if ∑ i, v i = n then ENNReal.ofReal (positionalProb m n v) else 0 := fun v => by
    rw [nullLaw_apply, PMF.pure_apply]
    split_ifs with h
    · rw [one_mul, h]
    · rw [zero_mul]
  have hpos : 0 < positionalProb m n v₀ := positionalProb_pos m hv₀
  have key : ∀ v : ι → ℕ, (extremeSet (PMF.pure n) m v₀).indicator
      (fun v => (nullLaw (PMF.pure n) m v).toReal) v =
      if v ∈ (piAntidiag univ n).filter
        (fun v => positionalProb m n v < positionalProb m n v₀) then positionalProb m n v
      else 0 := fun v => by
    by_cases hv : ∑ i, v i = n
    · have hmem : v ∈ piAntidiag univ n := by simpa using hv
      have hiff : v ∈ extremeSet (PMF.pure n) m v₀ ↔
          positionalProb m n v < positionalProb m n v₀ := by
        simp only [extremeSet, Set.mem_ofPred_eq, hnull, hv, hv₀, ite_true, le_refl, true_and]
        exact ENNReal.ofReal_lt_ofReal_iff hpos
      have hF : v ∈ (piAntidiag univ n).filter
          (fun v => positionalProb m n v < positionalProb m n v₀) ↔
          positionalProb m n v < positionalProb m n v₀ := by
        rw [Finset.mem_filter]
        exact and_iff_right hmem
      by_cases hlt : positionalProb m n v < positionalProb m n v₀
      · rw [Set.indicator_of_mem (hiff.2 hlt), ite_eq_left (hF.2 hlt), hnull,
          ite_eq_left hv, ENNReal.toReal_ofReal (positionalProb_nonneg m n v)]
      · rw [Set.indicator_of_notMem (mt hiff.1 hlt), ite_eq_right (mt hF.1 hlt)]
    · have hnot : v ∉ (piAntidiag univ n).filter
          (fun v => positionalProb m n v < positionalProb m n v₀) := fun h =>
        hv (by simpa using (Finset.mem_filter.1 h).1)
      rw [ite_eq_right hnot]
      by_cases hS : v ∈ extremeSet (PMF.pure n) m v₀
      · rw [Set.indicator_of_mem hS, hnull, ite_eq_right hv, ENNReal.toReal_zero]
      · rw [Set.indicator_of_notMem hS]
  rw [contextPValue_eq_tsum, tsum_congr key, tsum_eq_sum (s := piAntidiag univ n), sum_filter]
  · refine Finset.sum_congr rfl fun v hv => ?_
    simp only [Finset.mem_filter, hv, true_and]
  · intro v hv
    exact ite_eq_right fun h => hv (Finset.mem_filter.1 h).1

/-- **The p-value as regional tail times conditional context probability.** For a regional
law `q`, mutabilities `λ` and an observed count vector `v₀` with `n₀ = ∑ᵢ v₀ᵢ` mutations, the
`p`-value factors into the regional tail probability `P(N ≥ n₀) = q{n : n₀ ≤ n}` and the
conditional null probability, given at least `n₀` mutations, of a strictly smaller joint null
probability than `v₀`:

`p(v₀) = P(N ≥ n₀) · P(P(V) < P(v₀) ∣ N ≥ n₀)`,

where `V` has the joint null law `nullLaw q m` and `N = ∑ᵢ Vᵢ`. The fraction of strictly less
probable scenarios among scenarios simulated with at least `n₀` mutations estimates the second
factor.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer" (scenarios with `n_g` or more nonsynonymous mutations), and
Online Methods, "Statistical analyses to identify driver genes" (fourth step),
https://doi.org/10.1038/s41588-019-0572-y (PMC7031046). -/
theorem contextPValue_eq_tail_mul_cond (q : PMF ℕ) (m : Mutability ι) (v₀ : ι → ℕ) :
    contextPValue q m v₀ = (q.toOuterMeasure {n | ∑ i, v₀ i ≤ n}).toReal *
      ((nullLaw q m).toMeasure[{v | nullLaw q m v < nullLaw q m v₀} |
        {v | ∑ i, v₀ i ≤ ∑ i, v i}]).toReal := by
  set A : Set (ι → ℕ) := {v | ∑ i, v₀ i ≤ ∑ i, v i}
  set B : Set (ι → ℕ) := {v | nullLaw q m v < nullLaw q m v₀}
  have hA : MeasurableSet A := A.to_countable.measurableSet
  have hAB : MeasurableSet (A ∩ B) := (A ∩ B).to_countable.measurableSet
  have htail : q.toOuterMeasure {n | ∑ i, v₀ i ≤ n} = (nullLaw q m).toMeasure A := by
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hA, ← map_sum_nullLaw q m,
      PMF.toOuterMeasure_map_apply, map_sum_nullLaw q m]
    rfl
  have hE : (nullLaw q m).toOuterMeasure (extremeSet q m v₀) =
      (nullLaw q m).toMeasure (A ∩ B) :=
    (PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hAB).symm
  rw [contextPValue, hE, htail, ← cond_mul_eq_inter hA B, ENNReal.toReal_mul, mul_comm]

/-- **Monte Carlo consistency of the simulated p-value.** Let `X 0, X 1, …` be random count
vectors on a probability space `(Ω, μ)`, pairwise independent and each distributed as the joint
null law `nullLaw q m` (total from the regional law `q`, positions multinomial with
probabilities proportional to the mutabilities `λ`). Then for an observed count vector `v₀`,
almost surely the fraction of the first `k` scenarios that have at least `∑ᵢ v₀ᵢ` mutations and
a strictly smaller joint null probability than `v₀` (`scenarioFraction`) converges to the
nucleotide-context `p`-value `contextPValue q m v₀` as `k → ∞`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer" (fraction of random scenarios), and Online Methods,
"Statistical analyses to identify driver genes" (Monte Carlo simulations),
https://doi.org/10.1038/s41588-019-0572-y (PMC7031046). -/
theorem tendsto_scenarioFraction {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (q : PMF ℕ) (m : Mutability ι) (v₀ : ι → ℕ) {X : ℕ → Ω → ι → ℕ}
    (hX : ∀ k, HasLaw (X k) (nullLaw q m).toMeasure μ)
    (hindep : Pairwise fun j k => IndepFun (X j) (X k) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => scenarioFraction q m v₀ (fun j => X j ω) k) atTop
      (𝓝 (contextPValue q m v₀)) := by
  set S := extremeSet q m v₀
  set f : (ι → ℕ) → ℝ := S.indicator fun _ => (1 : ℝ)
  have hS : MeasurableSet S := S.to_countable.measurableSet
  have hf : Measurable f := measurable_const.indicator hS
  have hint : Integrable (f ∘ X 0) μ :=
    (hX 0).integrable_comp ((integrable_const (1 : ℝ)).indicator hS)
  have hindY : Pairwise fun j k => IndepFun (f ∘ X j) (f ∘ X k) μ :=
    fun j k hjk => (hindep hjk).comp hf hf
  have hident : ∀ k, IdentDistrib (f ∘ X k) (f ∘ X 0) μ μ := fun k =>
    (⟨(hX k).aemeasurable, (hX 0).aemeasurable, by rw [(hX k).map_eq, (hX 0).map_eq]⟩ :
      IdentDistrib (X k) (X 0) μ μ).comp hf
  have hmean : μ[f ∘ X 0] = contextPValue q m v₀ := by
    rw [(hX 0).integral_comp hf.aestronglyMeasurable]
    change ∫ x, S.indicator 1 x ∂(nullLaw q m).toMeasure = _
    rw [integral_indicator_one hS, measureReal_def,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS, contextPValue]
  filter_upwards [strong_law_ae_real (fun k => f ∘ X k) hint hindY hident] with ω hω
  rw [← hmean]
  exact hω

end Domains.Biology.CancerGenomics.NucleotideContextPValue
