/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Defs

/-!
# When maximum likelihood fails, some wrong phylogeny is at least as likely

If a maximum-likelihood estimator outputs a topology other than that of the generating
phylogeny `T₀`, then the phylogeny `T` it selected has a different split set and a likelihood
at least that of `T₀`. With every leaf pattern of positive probability, this is the event that
the `k`-site law of `T` gives the alignment at least the mass that the law of `T₀` does.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MeasureTheory MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

/- The `k`-site law of a phylogeny gives each alignment the product of the leaf-law
probabilities of its sites. -/
theorem datasetLaw_singleton {n : ℕ} (T : UTree (Fin n)) (k : ℕ)
    (data : Fin k → (Fin n → Bool)) :
    datasetLaw T k {data} = ∏ i, leafLaw T (data i) := by
  rw [datasetLaw, Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ => PMF.toMeasure_apply_singleton _ _
    (MeasurableSet.singleton _)

/- **A smaller negative log-likelihood means a larger likelihood.** For phylogenies `T₀`
and `T` with positive branch lengths, if `T` has negative log-likelihood at most that of `T₀`
on an alignment, the `k`-site law of `T` gives the alignment at least the mass that the law of
`T₀` does. -/
theorem datasetLaw_le_of_negLogLik_le {n k : ℕ} {T₀ T : UTree (Fin n)} (h₀ : IsPhylogeny T₀)
    (h : IsPhylogeny T) (hl₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w)
    (hl : ∀ w ∈ utreeEdgeLengths T, 0 < w) {data : Fin k → (Fin n → Bool)}
    (hle : negLogLik T data ≤ negLogLik T₀ data) :
    datasetLaw T₀ k {data} ≤ datasetLaw T k {data} := by
  rw [datasetLaw_singleton, datasetLaw_singleton]
  have hp : ∀ i, 0 < ((leafLaw T₀) (data i)).toReal := fun i =>
    ENNReal.toReal_pos (leafLaw_pos h₀ hl₀ _).ne' ((leafLaw T₀).apply_ne_top _)
  have hq : ∀ i, 0 < ((leafLaw T) (data i)).toReal := fun i =>
    ENNReal.toReal_pos (leafLaw_pos h hl _).ne' ((leafLaw T).apply_ne_top _)
  have hsum : ∑ i, Real.log ((leafLaw T₀) (data i)).toReal ≤
      ∑ i, Real.log ((leafLaw T) (data i)).toReal := by
    unfold negLogLik at hle; linarith
  have hprod : ∏ i, ((leafLaw T₀) (data i)).toReal ≤ ∏ i, ((leafLaw T) (data i)).toReal := by
    rw [← Real.exp_log (Finset.prod_pos fun i _ => hp i),
      ← Real.exp_log (Finset.prod_pos fun i _ => hq i),
      Real.log_prod (fun i _ => (hp i).ne'), Real.log_prod (fun i _ => (hq i).ne')]
    exact Real.exp_le_exp.mpr hsum
  have e₀ : ∏ i, leafLaw T₀ (data i) = ENNReal.ofReal (∏ i, ((leafLaw T₀) (data i)).toReal) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => (hp i).le]
    exact Finset.prod_congr rfl fun i _ =>
      (ENNReal.ofReal_toReal ((leafLaw T₀).apply_ne_top _)).symm
  have e₁ : ∏ i, leafLaw T (data i) = ENNReal.ofReal (∏ i, ((leafLaw T) (data i)).toReal) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => (hq i).le]
    exact Finset.prod_congr rfl fun i _ => (ENNReal.ofReal_toReal ((leafLaw T).apply_ne_top _)).symm
  rw [e₀, e₁]
  exact ENNReal.ofReal_le_ofReal hprod

/- **Failure of maximum likelihood.** Let `ΨML` be a maximum-likelihood estimator over
`𝕐^{(n)}_{f,g}[Δ]` with `0 < f` and `2 ≤ n`, and `T₀` a regular phylogeny. On every
alignment where `ΨML` does not output the split set of `T₀`, some regular phylogeny `T` with a
different split set has a `k`-site law giving the alignment at least the mass that the law of
`T₀` does. -/
theorem exists_pref_of_fail {f g Δ : ℝ} (hf : 0 < f) {ΨML : ReconMethod}
    (hML : IsMaxLikelihood ΨML f g Δ) {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {T₀ : UTree (Fin n)}
    (hT₀ : T₀ ∈ regPhylo f g Δ n) {data : Fin k → (Fin n → Bool)}
    (hfail : ΨML n k data ≠ utreeSplitSet T₀) :
    ∃ T ∈ regPhylo f g Δ n, utreeSplitSet T ≠ utreeSplitSet T₀ ∧
      datasetLaw T₀ k {data} ≤ datasetLaw T k {data} := by
  obtain ⟨T, hT, hout, hmin⟩ := hML n k data hn
  have hpos : ∀ {S : UTree (Fin n)}, S ∈ regPhylo f g Δ n → ∀ w ∈ utreeEdgeLengths S, 0 < w :=
    fun hS w hw => lt_of_lt_of_le hf (hS.2 w hw).1
  refine ⟨T, hT, fun h => hfail (hout.trans h), ?_⟩
  exact datasetLaw_le_of_negLogLik_le hT₀.1 hT.1 (hpos hT₀) (hpos hT) (hmin T₀ hT₀)

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
