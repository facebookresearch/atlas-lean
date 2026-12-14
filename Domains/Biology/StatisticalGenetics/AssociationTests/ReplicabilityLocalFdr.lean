/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.PoissonBinomial
public import MathlibExt.Probability.Statistics.TwoGroupsTesting
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Fintype.Powerset

/-! # At-least-$k$-of-$m$ replicability local fdr

A gene is measured in $m$ studies, giving z-scores $z = (z_1, \dots, z_m)$. Study $j$ follows a
two-groups model with null proportion $\pi_0^j$, null and non-null densities $f_0^j, f_1^j$ and
mixture density $f^j = \pi_0^j f_0^j + (1 - \pi_0^j) f_1^j$. The unknown configuration of the gene
is the set $h \subseteq \{1, \dots, m\}$ of studies in which it is non-null, with a prior $\pi(h)$,
and the z-scores are independent given the configuration, with likelihood
$P(z \mid h) = \prod_{j \in h} f_1^j(z_j) \prod_{j \notin h} f_0^j(z_j)$. The gene is replicated
when it is non-null in at least $k$ studies, and its replicability local fdr is the posterior
probability that it is not:
$\mathrm{fdr}_k(z) = \sum_{|h| < k} P(z \mid h)\pi(h) / \sum_h P(z \mid h)\pi(h)$.

## Main definitions

- `replicabilityLocalFdr`: the replicability local fdr $\mathrm{fdr}_k$.

## Main results

- `replicabilityLocalFdr_of_indep`: under the factorized prior, $\mathrm{fdr}_k$ is a sum of
  products of per-study posterior probabilities, and it is the probability that a
  Poisson-binomial count with the per-study posterior non-null probabilities is below $k$.
- `replicabilityLocalFdr_of_clusters`: when the prior is a product of priors on the
  configurations within clusters of studies, $\mathrm{fdr}_k$ is the mass below $k$ of the
  convolution of the clusters' posterior distributions of their numbers of non-null studies.

## Notes

The per-study local fdr is `TwoGroupsModel.localFdr` and the Poisson-binomial mass function is
`ProbabilityTheory.poissonBinomialPMF`, whose recursion `poissonBinomialPMF_cons_succ` is the
source's dynamic program over studies; the source's dynamic program over clusters computes the
convolution in `replicabilityLocalFdr_of_clusters`. With every inverse or quotient of $0$ read
as $0$, the cluster formula needs no hypothesis: a cluster whose posterior is undefined makes
both sides $0$.

The source writes both dynamic programs with a count shifted by one ($k^* - 1$ non-null studies
in entry $k^*$) and sums the last column up to $k^* = k - 1$, which counts fewer than $k - 1$
non-null studies; $\mathrm{fdr}_k$ needs the entries up to $k^* = k$. Its final sum over clusters
reads "$V[i, m, k^*]$" for the entry of the last of the $M$ clusters.

Not stated here: the running times $O(mk)$ and $O(nmk)$ of the dynamic program over studies and
$O(k^2M)$ per gene of the dynamic program over clusters, the estimation of the within-cluster
priors by EM, and the control of the Bayes false discovery rate by thresholding
$\mathrm{fdr}_k$.

## References

- D. Amar, R. Shamir and D. Yekutieli, "Extracting replicable associations across multiple
  studies: empirical Bayes algorithms for controlling the false discovery rate", PLOS
  Computational Biology 13(8) (2017), e1005700, doi:10.1371/journal.pcbi.1005700 (not read).
- D. Amar, R. Shamir and D. Yekutieli, "Extracting replicable associations across multiple
  studies: algorithms for controlling the false discovery rate", arXiv:1609.01118v1 (2016),
  whose numbering the docstrings use: Results, "Preliminaries and notations" (pp. 4–5), "An
  $O(mnk)$ algorithm under independence assumption" (pp. 5–6) and "An algorithm for combining
  study clusters" (pp. 9–10).
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.ReplicabilityLocalFdr

open Finset ProbabilityTheory
open MathlibExt.Probability.Statistics.TwoGroupsTesting

variable {m : ℕ}

/-- **At-least-$k$-of-$m$ replicability local fdr.** Let $m$ studies have null and non-null
densities $f_0^j$ and $f_1^j$, let $z_1, \dots, z_m$ be real (a gene's z-scores), let $\pi$ be a
real function on the sets $h \subseteq \{1, \dots, m\}$ of studies (the configurations: the
studies in which the gene is non-null), and let $k \in \mathbb{N}$. With the likelihood
$P(z \mid h) = \prod_{j \in h} f_1^j(z_j) \prod_{j \notin h} f_0^j(z_j)$, the replicability local
fdr is
$\mathrm{fdr}_k(z) = \sum_{|h| < k} P(z \mid h)\pi(h) / \sum_h P(z \mid h)\pi(h)$, the first
sum running over the configurations with fewer than $k$ studies and the second over all
configurations; it is $0$ when the denominator is $0$.

Source: D. Amar, R. Shamir and D. Yekutieli, *Extracting replicable associations across multiple
studies: algorithms for controlling the false discovery rate*, arXiv:1609.01118v1 (2016), Results,
"Preliminaries and notations", pp. 4–5: the configurations, the conditionally independent
z-scores, the replicated configurations $\{h : |h| \ge k\}$ and $\mathrm{fdr}_k$. -/
noncomputable def replicabilityLocalFdr (D : Fin m → TwoGroupsModel) (π : Finset (Fin m) → ℝ)
    (k : ℕ) (z : Fin m → ℝ) : ℝ :=
  (∑ h ∈ univ.filter (fun h : Finset (Fin m) => h.card < k),
      (∏ j, if j ∈ h then (D j).f₁ (z j) else (D j).f₀ (z j)) * π h) /
    ∑ h : Finset (Fin m), (∏ j, if j ∈ h then (D j).f₁ (z j) else (D j).f₀ (z j)) * π h

/-- Summing a product of per-study factors over all configurations. -/
private theorem sum_prod_ite (a b : Fin m → ℝ) :
    ∑ h : Finset (Fin m), ∏ j, (if j ∈ h then a j else b j) = ∏ j, (a j + b j) := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun h _ => ?_
  rw [prod_ite]
  congr 1
  · congr 1; ext j; simp
  · congr 1; ext j; simp

/-- Summing over the configurations with fewer than `k` non-null studies, grouped by their
number of non-null studies. -/
private theorem sum_filter_card_lt (F : Finset (Fin m) → ℝ) (k : ℕ) :
    ∑ h ∈ univ.filter (fun h : Finset (Fin m) => h.card < k), F h =
      ∑ s ∈ range k, ∑ h ∈ (univ : Finset (Fin m)).powersetCard s, F h := by
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range k)
    (fun h hh => by simpa using (mem_filter.1 hh).2)]
  refine sum_congr rfl fun s hs => ?_
  congr 1
  ext h
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  constructor
  · rintro ⟨-, rfl⟩; rfl
  · rintro rfl; exact ⟨by simpa using hs, rfl⟩

/-- **Replicability local fdr for independent studies.** Let $m$ studies have null
proportions $\pi_0^j$, null and non-null densities $f_0^j, f_1^j$ and mixture densities
$f^j = \pi_0^j f_0^j + (1 - \pi_0^j) f_1^j$, let $z_1, \dots, z_m$ be real with $f^j(z_j) \ne 0$
for every $j$, let $k \in \mathbb{N}$, and let the prior on the sets $h \subseteq \{1, \dots, m\}$
of non-null studies factorize,
$\pi(h) = \prod_{j \in h}(1 - \pi_0^j) \prod_{j \notin h} \pi_0^j$. Let
$\mathrm{fdr}_k(z) = \sum_{|h| < k} P(z \mid h)\pi(h) / \sum_h P(z \mid h)\pi(h)$ be the
replicability local fdr, with the likelihood
$P(z \mid h) = \prod_{j \in h} f_1^j(z_j) \prod_{j \notin h} f_0^j(z_j)$. Then
$\mathrm{fdr}_k(z) = \sum_{|h| < k} \prod_{j \in h} \frac{(1 - \pi_0^j)f_1^j(z_j)}{f^j(z_j)}
\prod_{j \notin h} \frac{\pi_0^j f_0^j(z_j)}{f^j(z_j)}$, and
$\mathrm{fdr}_k(z) = \sum_{s < k} P(S = s)$ for a Poisson-binomial count $S$ with the success
probabilities $1 - \mathrm{fdr}^j(z_j)$, where $\mathrm{fdr}^j = \pi_0^j f_0^j / f^j$ is the local
fdr of study $j$.

Source: D. Amar, R. Shamir and D. Yekutieli, *Extracting replicable associations across multiple
studies: algorithms for controlling the false discovery rate*, arXiv:1609.01118v1 (2016), Results,
"An $O(mnk)$ algorithm under independence assumption", pp. 5–6: the Lemma and the formula with
which the proof of the Proposition starts. The reading as a Poisson-binomial lower tail is
derived here. -/
theorem replicabilityLocalFdr_of_indep (D : Fin m → TwoGroupsModel) {π : Finset (Fin m) → ℝ}
    (hπ : ∀ h, π h = ∏ j, if j ∈ h then 1 - (D j).π₀ else (D j).π₀) (k : ℕ) (z : Fin m → ℝ)
    (hf : ∀ j, (D j).mixtureDensity (z j) ≠ 0) :
    replicabilityLocalFdr D π k z =
        ∑ h ∈ univ.filter (fun h : Finset (Fin m) => h.card < k),
          ∏ j, (if j ∈ h then (1 - (D j).π₀) * (D j).f₁ (z j) else (D j).π₀ * (D j).f₀ (z j)) /
            (D j).mixtureDensity (z j) ∧
      replicabilityLocalFdr D π k z =
        ∑ s ∈ range k, poissonBinomialPMF (fun j => 1 - (D j).localFdr (z j)) s := by
  set g : Finset (Fin m) → Fin m → ℝ := fun h j =>
    if j ∈ h then (1 - (D j).π₀) * (D j).f₁ (z j) else (D j).π₀ * (D j).f₀ (z j) with hg
  have hterm : ∀ h, (∏ j, if j ∈ h then (D j).f₁ (z j) else (D j).f₀ (z j)) * π h =
      ∏ j, g h j := by
    intro h
    rw [hπ h, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    simp only [g]
    split_ifs <;> ring
  have hden : ∑ h : Finset (Fin m), (∏ j, if j ∈ h then (D j).f₁ (z j) else (D j).f₀ (z j)) *
      π h = ∏ j, (D j).mixtureDensity (z j) := by
    simp_rw [hterm, g]
    rw [sum_prod_ite]
    refine prod_congr rfl fun j _ => ?_
    simp only [TwoGroupsModel.mixtureDensity]
    ring
  have hfirst : replicabilityLocalFdr D π k z =
      ∑ h ∈ univ.filter (fun h : Finset (Fin m) => h.card < k),
        ∏ j, g h j / (D j).mixtureDensity (z j) := by
    unfold replicabilityLocalFdr
    rw [hden, sum_div]
    refine sum_congr rfl fun h _ => ?_
    rw [hterm, prod_div_distrib]
  refine ⟨hfirst, ?_⟩
  rw [hfirst, sum_filter_card_lt]
  refine sum_congr rfl fun s _ => ?_
  unfold poissonBinomialPMF
  refine sum_congr rfl fun h _ => ?_
  have hpt : ∀ j, g h j / (D j).mixtureDensity (z j) =
      if j ∈ h then 1 - (D j).localFdr (z j) else 1 - (1 - (D j).localFdr (z j)) := by
    intro j
    have hfj := hf j
    simp only [g, TwoGroupsModel.localFdr]
    split_ifs
    · field_simp
      simp only [TwoGroupsModel.mixtureDensity]
      ring
    · field_simp
      ring
  simp_rw [hpt]
  rw [prod_ite]
  congr 1
  · congr 1; ext j; simp
  · congr 1; ext j; simp

section Clusters

variable {M : ℕ} (c : Fin m → Fin M)

/-- Rebuilding a configuration from its parts on the clusters. -/
private theorem filter_filter_mem_eq {x : Fin M → Finset (Fin m)}
    (hx : ∀ l, x l ⊆ univ.filter (fun j => c j = l)) (l : Fin M) :
    (univ.filter (fun j => j ∈ x (c j))).filter (fun j => c j = l) = x l := by
  ext j
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hj, rfl⟩; exact hj
  · intro hj
    have hcj : c j = l := by simpa using hx l hj
    exact ⟨hcj ▸ hj, hcj⟩

private theorem filter_mem_filter_eq (h : Finset (Fin m)) :
    univ.filter (fun j => j ∈ h.filter (fun i => c i = c j)) = h := by
  ext j; simp

/-- Summing a product of per-cluster factors over all configurations. -/
private theorem sum_prod_filter (F : Fin M → Finset (Fin m) → ℝ) :
    ∑ h : Finset (Fin m), ∏ l, F l (h.filter (fun j => c j = l)) =
      ∏ l, ∑ g ∈ (univ.filter (fun j => c j = l)).powerset, F l g := by
  rw [prod_univ_sum]
  refine sum_nbij' (fun h l => h.filter (fun j => c j = l))
    (fun x => univ.filter (fun j => j ∈ x (c j))) ?_ ?_ ?_ ?_ ?_
  · intro h _
    simp only [Fintype.mem_piFinset, mem_powerset]
    exact fun l => filter_subset_filter _ (subset_univ h)
  · intro x _; exact mem_univ _
  · intro h _; exact filter_mem_filter_eq c h
  · intro x hx
    simp only [Fintype.mem_piFinset, mem_powerset] at hx
    funext l
    exact filter_filter_mem_eq c hx l
  · intro h _; rfl

/-- Summing a product of per-cluster factors over the configurations with `s` non-null studies,
grouped by the numbers of non-null studies in the clusters. -/
private theorem sum_card_eq_prod_filter (F : Fin M → Finset (Fin m) → ℝ) (s : ℕ) :
    ∑ h ∈ univ.filter (fun h : Finset (Fin m) => h.card = s),
        ∏ l, F l (h.filter (fun j => c j = l)) =
      ∑ t ∈ Finset.Nat.antidiagonalTuple M s,
        ∏ l, ∑ g ∈ (univ.filter (fun j => c j = l)).powersetCard (t l), F l g := by
  simp_rw [prod_univ_sum]
  rw [sum_sigma']
  refine sum_nbij' (fun h => ⟨fun l => (h.filter (fun j => c j = l)).card,
      fun l => h.filter (fun j => c j = l)⟩)
    (fun p => univ.filter (fun j => j ∈ p.2 (c j))) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    have hs : h.card = s := by simpa using hh
    simp only [mem_sigma, Finset.Nat.mem_antidiagonalTuple, Fintype.mem_piFinset,
      mem_powersetCard]
    refine ⟨?_, fun l => ⟨filter_subset_filter _ (subset_univ h), by simp⟩⟩
    rw [← hs, card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ => mem_univ _)]
  · intro p hp
    simp only [mem_sigma, Finset.Nat.mem_antidiagonalTuple, Fintype.mem_piFinset,
      mem_powersetCard] at hp
    simp only [mem_filter, mem_univ, true_and]
    rw [card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ => mem_univ _), ← hp.1]
    refine sum_congr rfl fun l _ => ?_
    rw [filter_filter_mem_eq c (fun l => (hp.2 l).1) l, (hp.2 l).2]
  · intro h _; exact filter_mem_filter_eq c h
  · intro p hp
    simp only [mem_sigma, Finset.Nat.mem_antidiagonalTuple, Fintype.mem_piFinset,
      mem_powersetCard] at hp
    have hx := filter_filter_mem_eq c (fun l => (hp.2 l).1)
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · funext l; simp only; rw [hx l, (hp.2 l).2]
    · funext l; exact hx l
  · intro h _; rfl

/-- **Replicability local fdr for independent study clusters.** Let $m$ studies have null and
non-null densities $f_0^j$ and $f_1^j$, let $z_1, \dots, z_m$ be real, let $k \in \mathbb{N}$, let
the studies fall into clusters $C_1, \dots, C_M$, each study in exactly one, and let the prior
on the sets $h \subseteq \{1, \dots, m\}$ of non-null studies be a product of real functions
$P_l$ of the configurations within the clusters, $\pi(h) = \prod_l P_l(h \cap C_l)$. Let
$\mathrm{fdr}_k(z) = \sum_{|h| < k} P(z \mid h)\pi(h) / \sum_h P(z \mid h)\pi(h)$ be the
replicability local fdr, with the likelihood
$P(z \mid h) = \prod_{j \in h} f_1^j(z_j) \prod_{j \notin h} f_0^j(z_j)$ ($0$ when its
denominator is $0$). For each cluster $C_l$ and $s \in \mathbb{N}$, let
$V_l(s) = \sum_{g \subseteq C_l,\, |g| = s} P(z_{C_l} \mid g) P_l(g) \big/
\sum_{g \subseteq C_l} P(z_{C_l} \mid g) P_l(g)$, with
$P(z_{C_l} \mid g) = \prod_{j \in g} f_1^j(z_j) \prod_{j \in C_l \setminus g} f_0^j(z_j)$, be the
posterior probability under $P_l$ that exactly $s$ studies of $C_l$ are non-null ($0$ when the
denominator is $0$). Then
$\mathrm{fdr}_k(z) = \sum_{s < k} \sum_{t_1 + \dots + t_M = s} \prod_l V_l(t_l)$, the inner sum
running over $t \in \mathbb{N}^M$: the mass below $k$ of the convolution of $V_1, \dots, V_M$.

Source: D. Amar, R. Shamir and D. Yekutieli, *Extracting replicable associations across multiple
studies: algorithms for controlling the false discovery rate*, arXiv:1609.01118v1 (2016), Results,
"An algorithm for combining study clusters", pp. 9–10: the product prior over independent clusters,
the form of $\mathrm{fdr}_k$ as a sum of products of within-cluster posteriors, the probabilities
$V_{C_j}$ of numbers of non-null studies within the clusters, and their merging across the
clusters. -/
theorem replicabilityLocalFdr_of_clusters (D : Fin m → TwoGroupsModel)
    (P : Fin M → Finset (Fin m) → ℝ) {π : Finset (Fin m) → ℝ}
    (hπ : ∀ h, π h = ∏ l, P l (h.filter (fun j => c j = l))) (k : ℕ) (z : Fin m → ℝ) :
    let L : Fin M → Finset (Fin m) → ℝ := fun l g =>
      ∏ j ∈ univ.filter (fun j => c j = l), if j ∈ g then (D j).f₁ (z j) else (D j).f₀ (z j)
    let V : Fin M → ℕ → ℝ := fun l s =>
      (∑ g ∈ (univ.filter (fun j => c j = l)).powersetCard s, L l g * P l g) /
        ∑ g ∈ (univ.filter (fun j => c j = l)).powerset, L l g * P l g
    replicabilityLocalFdr D π k z =
      ∑ s ∈ range k, ∑ t ∈ Finset.Nat.antidiagonalTuple M s, ∏ l, V l (t l) := by
  intro L V
  have hterm : ∀ h : Finset (Fin m),
      (∏ j, if j ∈ h then (D j).f₁ (z j) else (D j).f₀ (z j)) * π h =
        ∏ l, L l (h.filter (fun j => c j = l)) * P l (h.filter (fun j => c j = l)) := by
    intro h
    rw [hπ h, prod_mul_distrib]
    congr 1
    rw [← prod_fiberwise_of_maps_to (g := c) (t := univ) (fun _ _ => mem_univ _)]
    refine prod_congr rfl fun l _ => prod_congr rfl fun j hj => ?_
    have hcj : c j = l := (mem_filter.1 hj).2
    simp [hcj]
  unfold replicabilityLocalFdr
  simp_rw [hterm]
  rw [sum_prod_filter c (fun l g => L l g * P l g), sum_filter_card_lt]
  simp_rw [powersetCard_eq_filter, powerset_univ]
  simp_rw [sum_card_eq_prod_filter c (fun l g => L l g * P l g)]
  rw [sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [← prod_div_distrib]

end Clusters

end Domains.Biology.StatisticalGenetics.ReplicabilityLocalFdr
