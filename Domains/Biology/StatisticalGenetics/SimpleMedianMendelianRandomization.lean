/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Order.Filter.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-!
# Simple median Mendelian randomization estimator

Let `β̂₁, …, β̂_J` be the single-SNP ratio estimates (`ratioEstimate`) for `J ≥ 1` genetic
variants, and let `β̂_(1) ≤ … ≤ β̂_(J)` denote their order statistics. The simple median
Mendelian randomization estimator `β̂_M` is `β̂_(k+1)` when `J = 2 * k + 1` and
`(β̂_(k) + β̂_(k+1)) / 2` when `J = 2 * k`.

`β̂_M` has a 50% breakdown point: as sample size `N → ∞`, with `J` fixed, if strictly more
than `J / 2` genetic variants are valid instrumental variables (so their ratio estimates
converge in probability to the true causal effect `β`), then `β̂_M` converges in probability
to `β`, whatever the estimates of the remaining, invalid variants do, provided every gene–exposure
estimate, invalid variants included, is almost surely nonzero at every sample size.

## Main definitions

* `simpleMedian`: the median of `J` reals, the middle order statistic or the mean of the two.
* `simpleMedianMREstimator`: the simple median of the single-SNP ratio estimates.

## Main results

* `tendstoInMeasure_simpleMedianMREstimator`: if strictly more than `J / 2` ratio estimates
  converge in probability to `β`, the simple median estimator converges in probability to `β`.

## Implementation notes

* The declarations keep the names, the statements and the docstrings they had as wanted
  statements.
* The proof is derived here; the source states the breakdown property and illustrates it
  (its Figure 2) without a proof. If strictly more than `J / 2` of the reals `x_j` lie within
  `ε` of `β`, then so does every order statistic `x_(p+1)` for which both `p` and `J - 1 - p`
  are less than the number of those reals, by counting
  (`Tuple.lt_card_lt_iff_apply_lt_of_monotone`, `Tuple.lt_card_le_iff_apply_le_of_monotone`);
  the one or two order statistics that make up the median are such. So the event that the
  median is at least `ε` from `β` lies in the union over the valid variants of the events that
  their ratio estimates are, whose probabilities tend to `0`.
* The proof uses neither `0 < J`, which the majority hypothesis already gives, nor the
  hypothesis that the gene–exposure estimates are almost surely nonzero: the median is within
  `ε` of `β` whatever values the other ratio estimates take, with a/0 read as 0.

## References

* J. Bowden, G. Davey Smith, P. C. Haycock and S. Burgess, *Consistent Estimation in Mendelian
  Randomization with Some Invalid Instruments Using a Weighted Median Estimator*, Genetic
  Epidemiology 40 (2016), 304–314, doi:10.1002/gepi.21965, PMC4849733: Methods, "Simple Median
  Estimator" (the estimator, and its "50% breakdown level": "it provides a consistent estimate of
  the causal effect when up to (but not including) 50% of genetic variants are invalid"), and
  "Inverse-Variance Weighted Method" (the ratio estimates).
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.SimpleMedianMendelianRandomizationWanted

open MeasureTheory Filter
open scoped Topology
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ratioEstimate)

/-- The simple median of reals $x_1, \ldots, x_J$ with order statistics
$x_{(1)} \le \cdots \le x_{(J)}$: $x_{(k+1)}$ when $J = 2k + 1$ is odd, $(x_{(k)} + x_{(k+1)}) / 2$
when $J = 2k \ge 2$ is even, and $0$ when $J = 0$, by convention. -/
noncomputable def simpleMedian {J : ℕ} (x : Fin J → ℝ) : ℝ :=
  if _hJ : J = 0 then 0
  else if _hodd : Odd J then x (Tuple.sort x ⟨J / 2, by omega⟩)
  else (x (Tuple.sort x ⟨J / 2 - 1, by omega⟩) + x (Tuple.sort x ⟨J / 2, by omega⟩)) / 2

/-- The simple median Mendelian randomization estimator: for gene–exposure estimates `b_X(j)` and
gene–outcome estimates `b_Y(j)` of `J` variants, the simple median of the single-SNP ratio
estimates `β̂_j = b_Y(j) / b_X(j)`, that is `β̂_(k+1)` when `J = 2k + 1` and
`(β̂_(k) + β̂_(k+1)) / 2` when `J = 2k ≥ 2`. It is `0` when `J = 0`, and a ratio is taken to be `0`
where `b_X(j) = 0`. Bowden, Davey Smith, Haycock and Burgess (2016) use `J ≥ 1` variants with
nonzero gene–exposure estimates.

Source: J. Bowden, G. Davey Smith, P. C. Haycock, and S. Burgess, Genetic Epidemiology 40 (2016),
304–314. -/
noncomputable def simpleMedianMREstimator {J : ℕ} (bX bY : Fin J → ℝ) : ℝ :=
  simpleMedian (fun j => ratioEstimate bX bY j)

/-! ### Order statistics near a majority -/

-- If the entries of `x` indexed by `S` lie within `ε` of `β`, so does the order statistic at the
-- zero-based position `p`, provided that `p < #S` and `J ≤ #S + p`.
private theorem abs_sort_sub_lt {J : ℕ} {x : Fin J → ℝ} {S : Finset (Fin J)} {β ε : ℝ}
    (hx : ∀ j ∈ S, |x j - β| < ε) (p : Fin J) (h1 : (p : ℕ) < S.card)
    (h2 : J ≤ S.card + p) : |x (Tuple.sort x p) - β| < ε := by
  set σ := Tuple.sort x with hσ
  have hmono : Monotone (x ∘ σ) := Tuple.monotone_sort x
  have hmem : ∀ i, i ∈ S.map σ.symm.toEmbedding ↔ σ i ∈ S := fun i => by
    rw [Finset.mem_map_equiv, Equiv.symm_symm]
  rw [abs_sub_lt_iff]
  constructor
  · -- at least `#S` entries of the sorted tuple lie below `β + ε`
    have hcard : S.card ≤ (Finset.univ.filter fun i => (x ∘ σ) i < β + ε).card := by
      rw [← Finset.card_map σ.symm.toEmbedding]
      refine Finset.card_le_card fun i hi => ?_
      have h := hx _ ((hmem i).1 hi)
      rw [abs_sub_lt_iff] at h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      linarith
    have h := (Tuple.lt_card_lt_iff_apply_lt_of_monotone hmono (j := p) (a := β + ε)).1
      (lt_of_lt_of_le h1 hcard)
    simp only [Function.comp_apply] at h
    linarith
  · -- at most `J - #S` entries of the sorted tuple lie at or below `β - ε`
    by_contra hle
    have hle' : (x ∘ σ) p ≤ β - ε := by
      simp only [Function.comp_apply]
      linarith [not_lt.1 hle]
    have hlt := (Tuple.lt_card_le_iff_apply_le_of_monotone hmono (j := p) (a := β - ε)).2 hle'
    have hdisj : Disjoint (Finset.univ.filter fun i => (x ∘ σ) i ≤ β - ε)
        (S.map σ.symm.toEmbedding) := by
      rw [Finset.disjoint_left]
      intro i hi hiS
      have h := hx _ ((hmem i).1 hiS)
      rw [abs_sub_lt_iff] at h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi
      linarith
    have hsum := Finset.card_le_univ ((Finset.univ.filter fun i => (x ∘ σ) i ≤ β - ε) ∪
      S.map σ.symm.toEmbedding)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Fintype.card_fin] at hsum
    omega

-- If strictly more than half of the entries of `x` lie within `ε` of `β`, so does their simple
-- median.
private theorem abs_simpleMedian_sub_lt {J : ℕ} {x : Fin J → ℝ} {S : Finset (Fin J)} {β ε : ℝ}
    (hS : (J : ℝ) / 2 < S.card) (hx : ∀ j ∈ S, |x j - β| < ε) :
    |simpleMedian x - β| < ε := by
  have hS' : J < 2 * S.card := by
    have : (J : ℝ) < 2 * S.card := by linarith
    exact_mod_cast this
  have hSJ : S.card ≤ J := by simpa using Finset.card_le_univ S
  unfold simpleMedian
  split_ifs with h0 hodd
  · omega
  · exact abs_sort_sub_lt hx _ (by simp only; omega) (by simp only; omega)
  · have heven : J % 2 = 0 := Nat.even_iff.1 (Nat.not_odd_iff_even.1 hodd)
    have h1 := abs_sort_sub_lt hx ⟨J / 2 - 1, by omega⟩ (by simp only; omega)
      (by simp only; omega)
    have h2 := abs_sort_sub_lt hx ⟨J / 2, by omega⟩ (by simp only; omega) (by simp only; omega)
    rw [abs_sub_lt_iff] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### Consistency -/

-- The statement keeps the hypotheses `hJ` and `hXne` of the wanted statement; the proof uses
-- neither (see the implementation notes).
set_option linter.unusedVariables false in
/-- **Consistency of the simple median estimator with a majority of valid instruments.** With
`J ≥ 1` fixed and sample size `N → ∞` (Bowden, Davey Smith, Haycock and Burgess 2016),
if strictly more than `J / 2` variants are valid instruments, in the sense that their ratio
estimates converge in probability to the true causal effect `β`, then the simple median of the
`J` ratio estimates converges in probability to `β`, assuming only that every gene–exposure
estimate, invalid variants included, is almost surely nonzero.

Well-definedness, stated separately from the convergence hypothesis below: every gene–exposure
estimate `bX N j` is almost surely nonzero, for every sample size `N` and every variant `j`, so
each single-SNP ratio is a genuine ratio rather than the value `0` given by the convention
`x / 0 = 0`. This reflects the source's ratio-estimate convention and instrument-relevance
condition.

Source: J. Bowden, G. Davey Smith, P. C. Haycock, and S. Burgess, "Consistent Estimation in
Mendelian Randomization with Some Invalid Instruments Using a Weighted Median Estimator",
Genetic Epidemiology 40 (2016), 304–314, https://doi.org/10.1002/gepi.21965 (PMC4849733). -/
theorem tendstoInMeasure_simpleMedianMREstimator
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : ℕ} (hJ : 0 < J)
    (Valid : Finset (Fin J)) (hValid : (J : ℝ) / 2 < (Valid.card : ℝ))
    (β : ℝ)
    (bX bY : ℕ → Fin J → Ω → ℝ)
    (hXne : ∀ (N : ℕ) (j : Fin J), ∀ᵐ ω ∂μ, bX N j ω ≠ 0)
    (hValidConv : ∀ j ∈ Valid, TendstoInMeasure μ
      (fun N ω => ratioEstimate (fun k => bX N k ω) (fun k => bY N k ω) j) atTop
      (fun _ => β)) :
    TendstoInMeasure μ
      (fun N ω => simpleMedianMREstimator (fun k => bX N k ω) (fun k => bY N k ω))
      atTop (fun _ => β) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  -- The median is at least `ε` from `β` only where some valid ratio estimate is.
  have hsub : ∀ N, {ω | ε ≤ dist (simpleMedianMREstimator (fun k => bX N k ω)
      (fun k => bY N k ω)) β} ⊆ ⋃ j ∈ Valid,
      {ω | ε ≤ dist (ratioEstimate (fun k => bX N k ω) (fun k => bY N k ω) j) β} := by
    intro N ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have h : |simpleMedianMREstimator (fun k => bX N k ω) (fun k => bY N k ω) - β| < ε :=
      abs_simpleMedian_sub_lt hValid fun j hj => by
        rw [← Real.dist_eq]
        exact hnot j hj
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω
    linarith
  have hsum : Tendsto (fun N => ∑ j ∈ Valid,
      μ {ω | ε ≤ dist (ratioEstimate (fun k => bX N k ω) (fun k => bY N k ω) j) β}) atTop
      (𝓝 0) := by
    simpa using
      tendsto_finsetSum Valid fun j hj => tendstoInMeasure_iff_dist.1 (hValidConv j hj) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun N => ?_
  exact (measure_mono (hsub N)).trans (measure_biUnion_finset_le Valid _)

end WantedExt.Biology.StatisticalGenetics.SimpleMedianMendelianRandomizationWanted
