/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TaxonDeletion

/-!
# Retaining only one quartet topology

The unrooted topology of a retained gene is constant when retention selects a single split.
If completely deleted genes are recorded, however, their frequency is also an observable.
The two balanced species quartets below give different probabilities to an empty observation
under the same selection rule. This distinguishes the proposed witness from the existential
nonidentifiability theorem `exists_deletion_not_isConsistent`.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TaxonDeletionQuartet

open Finset MeasureTheory
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Domains.Biology.PopulationGenetics.TaxonDeletion

/-- Keep all four taxa of a gene precisely when its unrooted topology displays `01|23`;
otherwise keep none.

Sources: Nute, Chou, Molloy and Warnow (2018), Results, “Results under an adversary model”,
proof of Theorem 3, https://doi.org/10.1186/s12864-018-4619-8. -/
def retainSplit01 : Deletion 4 where
  prob G Y := if DisplaysSplit 0 1 G then (if Y = univ then 1 else 0) else (if Y = ∅ then 1 else 0)
  nonneg G Y := by split_ifs <;> norm_num
  sum_eq_one G := by by_cases h : DisplaysSplit 0 1 G <;> simp [h]

/-- When only gene quartets displaying `01|23` are retained, the probability of observing no
clusters is one minus the probability of that split under the multispecies coalescent. The
identity of weights also holds for arbitrary branch lengths.

Sources: Derived here from the selection rule in Nute et al. (2018), proof of Theorem 3,
https://doi.org/10.1186/s12864-018-4619-8. -/
theorem obsProb_empty_retainSplit01 (T : SpeciesTree 4) :
    obsProb T retainSplit01 ∅ = 1 - geneTreeProb T (DisplaysSplit 0 1) := by
  calc
    _ = ∑ G, geneTreeProb T (· = G) * (1 - if DisplaysSplit 0 1 G then 1 else 0) := by
      apply sum_congr rfl
      intro G _
      congr 1
      by_cases h : DisplaysSplit 0 1 G
      · have hex : ∃ s ∈ G, s ≠ ∅ := by
          rcases h with h | h
          · exact ⟨_, h, by decide⟩
          · exact ⟨_, h, by decide⟩
        obtain ⟨s, hs, hne⟩ := hex
        have hm : s ∈ restrictClusters univ G := by simp [restrictClusters, hne, hs]
        have hn := Finset.ne_empty_of_mem hm
        rw [sum_eq_single univ]
        · simp [retainSplit01, h, hn]
        · intro Y _ hY
          simp [retainSplit01, h, hY]
        · simp
      · have he : restrictClusters ∅ G = ∅ := by
          ext s
          simp only [restrictClusters, mem_erase, mem_image, inter_empty, notMem_empty, iff_false,
            not_and]
          rintro hs ⟨t, -, rfl⟩
          exact hs rfl
        rw [sum_eq_single ∅]
        · simp [retainSplit01, h, he]
        · intro Y _ hY
          simp [retainSplit01, h, hY]
        · simp
    _ = _ := by
      simp only [mul_sub, mul_one, sum_sub_distrib, sum_geneTreeProb_eq_one,
        sum_geneTreeProb_mul_ite]

/-- The balanced species quartet `02|13` with both internal branches of length `log 2`.

Sources: Constructed here for the deletion rule of Nute et al. (2018), proof of Theorem 3,
https://doi.org/10.1186/s12864-018-4619-8. -/
noncomputable def discordantQuartet : SpeciesTree 4 :=
  .node (.node (.leaf 0) (.leaf 2) (Real.log 2)) (.node (.leaf 1) (.leaf 3) (Real.log 2)) 0

private theorem discordantQuartet_prob :
    geneTreeProb discordantQuartet (DisplaysSplit 0 1) = 1 / 12 := by
  have hsum (f : ℕ → ℝ) : ∑ j ∈ Icc 1 2, f j = f 1 + f 2 := by
    rw [show Icc 1 2 = {1, 2} by decide, sum_pair (by decide)]
  have h1 : MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting.tavareProb
      2 1 (Real.log 2) = ((1 / 2 : ℚ) : ℝ) := by
    rw [tavareProb_two_one, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have h2 : MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting.tavareProb
      2 2 (Real.log 2) = ((1 / 2 : ℚ) : ℝ) := by
    rw [tavareProb_two_two, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have indicator (p : Prop) [Decidable p] :
      (if p then (1 : ℝ) else 0) = ((if p then 1 else 0 : ℚ) : ℝ) := by split <;> norm_num
  calc
    _ = ((1 / 12 : ℚ) : ℝ) := by
      simp only [discordantQuartet, geneTreeProb, exitLaw, branchStep, Nat.reduceAdd, hsum, h1,
        h2, indicator, integral_randomJoining_ratCast, ← Rat.cast_mul, ← Rat.cast_add]
      exact congrArg ((↑) : ℚ → ℝ) (by decide +kernel)
    _ = _ := by norm_num

/-- For the balanced `01|23` and `02|13` species quartets with both internal branches of
length `log 2`, retaining exactly the gene quartets displaying `01|23` gives empty observations
with probabilities `1/6` and `11/12`, respectively. Both trees are admissible and their
unrooted topologies differ.

Sources: Counterexample derived here to the equality-of-laws inference in the proof of Nute
et al. (2018), Theorem 3, when all attempted genes are recorded;
https://doi.org/10.1186/s12864-018-4619-8. -/
theorem fixedSplit_distinguishes_quartets :
    let T := balanced (Real.log 2) (Real.log 2)
    Admissible T ∧ Admissible discordantQuartet ∧
      unrootedTopology T.clusters ≠ unrootedTopology discordantQuartet.clusters ∧
      obsProb T retainSplit01 ∅ = 1 / 6 ∧ obsProb discordantQuartet retainSplit01 ∅ = 11 / 12 := by
  dsimp only
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨⟨by decide, ⟨trivial, trivial, ht⟩, trivial, trivial, ht⟩,
    ⟨by decide, ⟨trivial, trivial, ht⟩, trivial, trivial, ht⟩, ?_, ?_, ?_⟩
  · simp only [balanced, discordantQuartet, SpeciesTree.clusters, SpeciesTree.taxa,
      unrootedTopology]
    decide
  · rw [obsProb_empty_retainSplit01, geneTreeProb_balanced_split_01, neg_add, Real.exp_add,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  · rw [obsProb_empty_retainSplit01, discordantQuartet_prob]
    norm_num

end Domains.Biology.Phylogenetics.TaxonDeletionQuartet
