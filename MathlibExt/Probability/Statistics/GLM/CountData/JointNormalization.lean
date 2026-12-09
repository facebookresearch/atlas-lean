/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.GLM.CountData.Model
public import MathlibExt.Topology.Algebra.InfiniteSum.ProdPi

/-!
# Count-matrix model: joint normalization and joint identifiability

The count-matrix model of `MathlibExt.Probability.Statistics.GLM.CountData.Model` (counts
`K_{g,j}` of genes `g` in samples `j`, independent across entries, with Poisson or negative
binomial law of mean `μ_{g,j} = s_j q_{g, condition j}`) is the observation model of DESeq2
(Love, Huber, Anders, *Moderated estimation of fold change and dispersion for RNA-seq data with
DESeq2*, Genome Biology 15 (2014) 550, Methods: `K_ij ~ NB(μ_ij, α_i)`, `μ_ij = s_j q_ij`) and
of edgeR (Robinson, McCarthy, Smyth, Bioinformatics 26 (2010) 139–140). Its likelihood
`CountModel.likelihood Y = ∏_g ∏_j P(K_{g,j} = Y g j)` was defined there as a product of entry
masses; this file proves that it is a probability mass function on count matrices and that the
law it defines identifies the parameters.

## Main results

* `CountModel.hasSum_likelihood`, `CountModel.tsum_likelihood`: **joint normalization**, the
  likelihood sums to `1` over all count matrices `Y : G → J → ℕ`.
* `CountModel.hasSum_likelihood_entry`, `CountModel.tsum_likelihood_entry`: the entry `(g, j)`
  of the joint law has the model's entry law `countPMF g j`.
* Joint identifiability, from the joint law of the whole count matrix:
  `CountModel.countPMF_eq_of_likelihood_eq` (entry laws), `CountModel.rate_eq_of_likelihood_eq`
  (rates, for a known nonzero library size), `CountModel.law_eq_of_likelihood_eq` (Poisson versus
  negative binomial and the shape, via the dispersion: `CountModel.law_eq_of_countPMF_eq`,
  `CountLaw.eq_of_dispersion_eq`); `CountModel.likelihood_eq_iff` (with known positive library
  sizes, equal joint laws if and only if equal laws and equal rates at every sample's condition)
  and `CountModel.eq_of_likelihood_eq` (with a known design in which every condition has a
  replicate, the parameters are identified).
* `CountModel.likelihood_rescale`: multiplying all library sizes by `t ≠ 0` and dividing all
  rates by `t` does not change the likelihood function; for a valid model and `0 < t` the
  rescaled model is valid (`CountModel.valid_rescale`), with the same joint law. Library sizes are
  not identified (when at least two conditions each occur in a sample with nonzero library size,
  not even up to a common scale: the samples of each condition can be rescaled separately, with
  that condition's rates divided by the same factor), so they are taken as known in the
  identifiability results. DESeq and DESeq2 estimate them by the median-of-ratios method (Anders,
  Huber, *Differential expression analysis for sequence count data*, Genome Biology 11 (2010)
  R106), which relies on most genes not being differentially expressed.

A sample with library size `0` carries no information
(`CountModel.countPMF_eq_of_librarySize_eq_zero`), hence the nonzero library size hypotheses.

## Implementation notes

The finite-product summation lemma (`∑_x ∏_i f i (x i) = ∏_i ∑_k f i k` for nonnegative
summable families over a finite index type) is `MetaMathlibExt.hasSum_prod_pi`
(`MathlibExt.Topology.Algebra.InfiniteSum.ProdPi`), as Mathlib has only the finite-sum version
`Finset.prod_univ_sum` and the two-factor `HasSum.mul`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Probability.Statistics.GLM.CountData

open Finset

universe u

/-- **Marginalization over one coordinate.** If every factor sums to `1`, restricting the
coordinate `i₀` to the event `p` sums to the mass of `p` under the factor `f i₀`. -/
private theorem hasSum_prod_pi_ite {ι : Type u} {κ : Type*} [Fintype ι] (f : ι → κ → ℝ)
    (hf0 : ∀ i k, 0 ≤ f i k) (hf : ∀ i, HasSum (f i) 1) (i₀ : ι) (p : κ → Prop)
    [DecidablePred p] {b : ℝ} (hb : HasSum (fun k => if p k then f i₀ k else 0) b) :
    HasSum (fun x : ι → κ => if p (x i₀) then ∏ i, f i (x i) else 0) b := by
  classical
  have h := MetaMathlibExt.hasSum_prod_pi (f := fun i k => if i = i₀ ∧ ¬p k then 0 else f i k)
    (a := fun i => if i = i₀ then b else 1)
    (fun i k => by split_ifs <;> simp [hf0])
    (fun i => by
      by_cases hi : i = i₀
      · subst hi
        simpa [ite_not] using hb
      · simpa [hi] using hf i)
  rw [Fintype.prod_ite_eq'] at h
  refine h.congr_fun fun x => ?_
  by_cases hp : p (x i₀)
  · rw [ite_eq_left hp]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i = i₀
    · subst hi
      simp [hp]
    · simp [hi]
  · rw [ite_eq_right hp]
    exact (prod_eq_zero (mem_univ i₀) (by simp [hp])).symm

/-- A valid count law is determined by its dispersion: `0` only for Poisson, and `1 / θ`
determines the shape `θ > 0` of the negative binomial. -/
theorem CountLaw.eq_of_dispersion_eq {L L' : CountLaw} (hL : L.Valid) (hL' : L'.Valid)
    (h : L.dispersion = L'.dispersion) : L = L' := by
  cases L with
  | poisson =>
    cases L' with
    | poisson => rfl
    | negBinomial θ' =>
      have hθ' : 0 < θ' := hL'
      simp only [CountLaw.dispersion_poisson, CountLaw.dispersion_negBinomial] at h
      exact absurd h.symm (inv_pos.2 hθ').ne'
  | negBinomial θ =>
    cases L' with
    | poisson =>
      have hθ : 0 < θ := hL
      simp only [CountLaw.dispersion_poisson, CountLaw.dispersion_negBinomial] at h
      exact absurd h (inv_pos.2 hθ).ne'
    | negBinomial θ' =>
      simp only [CountLaw.dispersion_negBinomial, inv_inj] at h
      rw [h]

namespace CountModel

variable {G J C : Type*} {M M' : CountModel G J C}

/-- Entry masses are nonnegative on the parameter domain. -/
theorem countPMF_nonneg (hM : M.Valid) (g : G) (j : J) (k : ℕ) : 0 ≤ M.countPMF g j k :=
  CountLaw.pmf_nonneg (hM.law_valid g) (mean_nonneg hM g j) k

/-- The likelihood of the counts of one gene (a row of the count matrix) sums to `1`. -/
private theorem hasSum_row [Fintype J] (hM : M.Valid) (g : G) :
    HasSum (fun y : J → ℕ => ∏ j, M.countPMF g j (y j)) 1 := by
  simpa using MetaMathlibExt.hasSum_prod_pi (f := fun j => M.countPMF g j) (a := fun _ => 1)
    (countPMF_nonneg hM g) (hasSum_countPMF hM g)

/-- **Joint normalization of the count-matrix likelihood.** Consider a valid count-matrix model with
finitely many units and samples for units $g$, samples $j$ and conditions $c$: each sample $j$ is a
replicate of a condition $c(j)$ with exposure (size factor) $s_j \ge 0$, each unit $g$ has a valid
count law $L_g$ (Poisson, or negative binomial with positive shape) and a rate $\lambda_{g,c} > 0$
in each condition, and the count $Y_{gj}$ has law $L_g$ at mean $\mu_{gj} = s_j\lambda_{g,c(j)}$.
Then the likelihood $\prod_g\prod_jP(Y_{gj})$ sums to $1$ over all count matrices $Y$. -/
theorem hasSum_likelihood [Fintype G] [Fintype J] (hM : M.Valid) : HasSum M.likelihood 1 := by
  have h := MetaMathlibExt.hasSum_prod_pi (f := fun g (y : J → ℕ) => ∏ j, M.countPMF g j (y j))
    (a := fun _ => 1)
    (fun g y => prod_nonneg fun j _ => countPMF_nonneg hM g j (y j)) (hasSum_row hM)
  rw [prod_const_one] at h
  exact h

/-- The likelihood is summable over count matrices. -/
theorem summable_likelihood [Fintype G] [Fintype J] (hM : M.Valid) : Summable M.likelihood :=
  (hasSum_likelihood hM).summable

/-- **Joint normalization**, `tsum` form: `∑_Y L(Y) = 1`. -/
theorem tsum_likelihood [Fintype G] [Fintype J] (hM : M.Valid) :
    ∑' Y : G → J → ℕ, M.likelihood Y = 1 :=
  (hasSum_likelihood hM).tsum_eq

/-- **Entry marginals of the joint law.** Summing the likelihood over the count matrices whose
entry `(g, j)` equals `k` gives the entry mass `countPMF g j k`: under the joint law the count of
gene `g` in sample `j` has the law `(law g).pmf (mean g j)` of the model. -/
theorem hasSum_likelihood_entry [Fintype G] [Fintype J] (hM : M.Valid) (g : G) (j : J)
    (k : ℕ) :
    HasSum (fun Y : G → J → ℕ => if Y g j = k then M.likelihood Y else 0)
      (M.countPMF g j k) := by
  have hb : HasSum (fun k' : ℕ => if k' = k then M.countPMF g j k' else 0)
      (M.countPMF g j k) := by
    convert hasSum_ite_eq k (M.countPMF g j k) using 1
    funext k'
    split_ifs with h
    · rw [h]
    · rfl
  have hrow := hasSum_prod_pi_ite (fun j' => M.countPMF g j') (countPMF_nonneg hM g)
    (hasSum_countPMF hM g) j (· = k) hb
  have h := hasSum_prod_pi_ite (fun g' (y : J → ℕ) => ∏ j', M.countPMF g' j' (y j'))
    (fun g' y => prod_nonneg fun j' _ => countPMF_nonneg hM g' j' (y j')) (hasSum_row hM) g
    (fun y => y j = k) hrow
  exact h

/-- **Entry marginals**, `tsum` form. -/
theorem tsum_likelihood_entry [Fintype G] [Fintype J] (hM : M.Valid) (g : G) (j : J) (k : ℕ) :
    ∑' Y : G → J → ℕ, (if Y g j = k then M.likelihood Y else 0) = M.countPMF g j k :=
  (hasSum_likelihood_entry hM g j k).tsum_eq

/-! ### Joint identifiability -/

/-- The joint law of the count matrix determines the law of every entry. -/
theorem countPMF_eq_of_likelihood_eq [Fintype G] [Fintype J] (hM : M.Valid) (hM' : M'.Valid)
    (h : M.likelihood = M'.likelihood) (g : G) (j : J) : M.countPMF g j = M'.countPMF g j := by
  funext k
  refine (hasSum_likelihood_entry hM g j k).unique ?_
  simpa [h] using hasSum_likelihood_entry hM' g j k

/-- **Rates are identified by the joint law.** If two valid models have the same likelihood on
count matrices and sample `j` has the same nonzero library size in both, then every gene has the
same rate in the condition of `j`. -/
theorem rate_eq_of_likelihood_eq [Fintype G] [Fintype J] (hM : M.Valid) (hM' : M'.Valid)
    (h : M.likelihood = M'.likelihood) (g : G) {j : J}
    (hs : M.librarySize j = M'.librarySize j) (hj : M.librarySize j ≠ 0) :
    M.rate g (M.condition j) = M'.rate g (M'.condition j) :=
  rate_eq_of_countPMF_eq hM hM' g hs hj (countPMF_eq_of_likelihood_eq hM hM' h g j)

/-- **The law of an entry with positive mean determines the unit’s count law.** For two valid
count-matrix models, if sample $j$ has positive exposure in the first and unit $g$ has the same
count law in sample $j$ in both, then $g$ has the same count law (Poisson, or negative binomial with
the same shape) in both. -/
theorem law_eq_of_countPMF_eq (hM : M.Valid) (hM' : M'.Valid) (g : G) {j : J}
    (hj : 0 < M.librarySize j) (h : M.countPMF g j = M'.countPMF g j) :
    M.law g = M'.law g := by
  have hmean : M.mean g j = M'.mean g j := by
    have h1 := hasSum_mul_countPMF hM g j
    rw [h] at h1
    exact h1.unique (hasSum_mul_countPMF hM' g j)
  have hvar := variance_countPMF hM g j
  rw [h, variance_countPMF hM' g j, ← hmean] at hvar
  have hm := mean_pos hM g hj
  have hα : (M.law g).dispersion * M.mean g j ^ 2 = (M'.law g).dispersion * M.mean g j ^ 2 := by
    linarith
  exact CountLaw.eq_of_dispersion_eq (hM.law_valid g) (hM'.law_valid g)
    (mul_right_cancel₀ (pow_ne_zero 2 hm.ne') hα)

/-- **Laws are identified by the joint law**: Poisson versus negative binomial, and the
negative binomial shape, from any sample with positive library size. -/
theorem law_eq_of_likelihood_eq [Fintype G] [Fintype J] (hM : M.Valid) (hM' : M'.Valid)
    (h : M.likelihood = M'.likelihood) (g : G) {j : J} (hj : 0 < M.librarySize j) :
    M.law g = M'.law g :=
  law_eq_of_countPMF_eq hM hM' g hj (countPMF_eq_of_likelihood_eq hM hM' h g j)

/-- **Joint identifiability of count-matrix models.** For two valid count-matrix models with
finitely many units and samples, at least one sample, the same exposures and all exposures positive,
the likelihoods on count matrices (see `CountModel.likelihood`) agree if and only if every unit has
the same count law in both and the same rate in the condition of every sample. -/
theorem likelihood_eq_iff [Fintype G] [Fintype J] [Nonempty J] (hM : M.Valid) (hM' : M'.Valid)
    (hs : M.librarySize = M'.librarySize) (hpos : ∀ j, 0 < M.librarySize j) :
    M.likelihood = M'.likelihood ↔
      M.law = M'.law ∧ ∀ g j, M.rate g (M.condition j) = M'.rate g (M'.condition j) := by
  constructor
  · intro h
    obtain ⟨j⟩ := ‹Nonempty J›
    exact ⟨funext fun g => law_eq_of_likelihood_eq hM hM' h g (hpos j),
      fun g j => rate_eq_of_likelihood_eq hM hM' h g (congrFun hs j) (hpos j).ne'⟩
  · rintro ⟨hlaw, hrate⟩
    funext Y
    simp only [likelihood, countPMF, mean, hlaw, hrate, hs]

/-- **Parameter identifiability of count-matrix models with a known design.** For two valid
count-matrix models with finitely many units and samples, at least one sample, the same condition
map (every condition having a sample) and the same positive exposures, equal likelihoods (see
`CountModel.likelihood`) force equal models: count laws and rates are identified. -/
theorem eq_of_likelihood_eq [Fintype G] [Fintype J] [Nonempty J] (hM : M.Valid)
    (hM' : M'.Valid) (hc : M.condition = M'.condition) (hsurj : Function.Surjective M.condition)
    (hs : M.librarySize = M'.librarySize) (hpos : ∀ j, 0 < M.librarySize j)
    (h : M.likelihood = M'.likelihood) : M = M' := by
  obtain ⟨hlaw, hrate⟩ := (likelihood_eq_iff hM hM' hs hpos).1 h
  have hrate' : M.rate = M'.rate := by
    funext g c
    obtain ⟨j, rfl⟩ := hsurj c
    rw [hrate g j, hc]
  cases M
  cases M'
  simp_all

/-! ### Library sizes are not identified: a common rescaling -/

/-- The model with library sizes multiplied by `t` and rates divided by `t`. -/
noncomputable def rescale (M : CountModel G J C) (t : ℝ) : CountModel G J C where
  law := M.law
  condition := M.condition
  librarySize j := M.librarySize j * t
  rate g c := M.rate g c / t

/-- Rescaling by `t > 0` stays in the parameter domain. -/
theorem valid_rescale (hM : M.Valid) {t : ℝ} (ht : 0 < t) : (M.rescale t).Valid where
  law_valid := hM.law_valid
  librarySize_nonneg j := mul_nonneg (hM.librarySize_nonneg j) ht.le
  rate_pos g c := div_pos (hM.rate_pos g c) ht

/-- Rescaling by `t ≠ 0` leaves every entry mean unchanged. -/
theorem mean_rescale (M : CountModel G J C) {t : ℝ} (ht : t ≠ 0) (g : G) (j : J) :
    (M.rescale t).mean g j = M.mean g j := by
  simp only [mean, rescale]
  field_simp

/-- **Rescaling leaves the likelihood unchanged.** For a count-matrix model with finitely many units
and samples and $t \ne 0$, the model with exposures multiplied by $t$ and rates divided by $t$ has
the same likelihood function (see `CountModel.likelihood`). -/
theorem likelihood_rescale [Fintype G] [Fintype J] (M : CountModel G J C) {t : ℝ} (ht : t ≠ 0) :
    (M.rescale t).likelihood = M.likelihood := by
  funext Y
  simp only [likelihood, countPMF, mean_rescale M ht]
  rfl

end CountModel

end MathlibExt.Probability.Statistics.GLM.CountData
