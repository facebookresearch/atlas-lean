/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Compatible mutation patterns as a minimum-weight vertex cover

A pattern is the set of tumour samples in which a variant is present. The normal sample is
ancestrally absent. Thus the forbidden configuration is a pair of overlapping patterns with
neither contained in the other. The conflict graph has **all** patterns as vertices, including
absence everywhere and presence in every tumour sample.

## Reference

J. G. Reiter, A. P. Makohon-Moore, J. M. Gerold, I. Bozic, K. Chatterjee,
C. A. Iacobuzio-Donahue, B. Vogelstein and M. A. Nowak,
*Reconstructing metastatic seeding patterns of human cancers*, Nature Communications 8,
14114 (2017), <https://doi.org/10.1038/ncomms14114>. Methods: “Bayesian inference model”
and “Identifying evolutionarily compatible mutation patterns”.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CompatibleMutationPatterns

open Finset
open Cslib.Bioinformatics.Phylogenetics

/-- Two rooted presence patterns are compatible if they are nested or disjoint. -/
def Compatible {S : Type*} (v u : Finset S) : Prop :=
  v ⊆ u ∨ u ⊆ v ∨ Disjoint v u

instance {S : Type*} [DecidableEq S] : DecidableRel (Compatible (S := S)) :=
  fun v u => inferInstanceAs (Decidable (v ⊆ u ∨ u ⊆ v ∨ Disjoint v u))

/-- The evolutionary conflict graph on mutation patterns has one edge per incompatible pair. -/
def incompatGraph (S : Type*) : SimpleGraph (Finset S) where
  Adj v u := ¬ Compatible v u
  symm := ⟨fun v u h hc => h (by
    rcases hc with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm))⟩
  loopless := ⟨fun _ h => h (Or.inl le_rfl)⟩

/-- An edge records exactly one conflict, not merely inequality of the patterns. -/
theorem adj_iff_not_compatible {S : Type*} {v u : Finset S} :
    (incompatGraph S).Adj v u ↔ ¬ Compatible v u := Iff.rfl

instance {S : Type*} [DecidableEq S] : DecidableRel (incompatGraph S).Adj :=
  fun v u => inferInstanceAs (Decidable (¬ Compatible v u))

/-- When the normal sample belongs to neither side, rooted pattern compatibility agrees with
unrooted split compatibility on the sample set including the normal sample. -/
theorem compatible_iff_splitCompatible {S : Type} [Fintype S] [DecidableEq S]
    {normal : S} {v u : Finset S} (hv : normal ∉ v) (hu : normal ∉ u) :
    Compatible v u ↔ Splits.Compatible v u :=
  (Splits.compatible_iff_nested_or_disjoint hv hu).symm

/-- With an all-absent normal sample and at least two taxa, the columns of a presence matrix
have a perfect phylogeny exactly when their rooted presence patterns are compatible. Constant
columns need no tree edge; the witness may be a binary refinement. -/
theorem exists_perfectPhylogeny_iff_compatible {S J : Type} [Fintype S] [DecidableEq S]
    (hS : 1 < Fintype.card S) (normal : S) (M : S → J → Bool) (hM : ∀ j, M normal j = false) :
    (∃ T, Splits.IsPerfectPhylogeny T M) ↔
      ∀ j k, Compatible (Splits.charSplit (M · j)) (Splits.charSplit (M · k)) := by
  have hn (j : J) : normal ∉ Splits.charSplit (M · j) := by simp [Splits.charSplit, hM]
  simp only [Splits.exists_perfectPhylogeny_iff hS, compatible_iff_splitCompatible (hn _) (hn _),
    Splits.compatible_iff_not_fourGametes]

/-- An independent set of the conflict graph is exactly a pairwise compatible family. -/
theorem isIndepSet_iff_pairwise {S : Type*} (I : Set (Finset S)) :
    (incompatGraph S).IsIndepSet I ↔ I.Pairwise Compatible := by
  simp only [SimpleGraph.IsIndepSet, adj_iff_not_compatible, not_not]

/-- Removing a vertex cover leaves a pairwise compatible family, and every such family is
obtained this way. The complement is among all patterns, not among samples. -/
theorem isVertexCover_compl_iff_pairwise {S : Type*} [Fintype S] [DecidableEq S]
    (I : Finset (Finset S)) :
    (incompatGraph S).IsVertexCover (Iᶜ : Finset (Finset S)) ↔ (I : Set (Finset S)).Pairwise
      Compatible := by
  rw [Finset.coe_compl, SimpleGraph.isVertexCover_compl, isIndepSet_iff_pairwise]

section Likelihood

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For one variant with posterior presence probabilities `p`, multiply presence factors on
`v` and absence factors on its complement (independence across tumour samples). -/
def patternLikelihood {R : Type*} [CommRing R] (p : S → R) (v : Finset S) : R :=
  (∏ s ∈ v, p s) * ∏ s ∈ vᶜ, (1 - p s)

/-- Summing over all possible presence patterns gives exactly one, including for zero samples. -/
theorem sum_patternLikelihood {R : Type*} [CommRing R] (p : S → R) :
    ∑ v, patternLikelihood p v = 1 := by
  simpa [patternLikelihood, Finset.compl_eq_univ_sdiff] using
    (Finset.prod_add p (fun s => 1 - p s) univ).symm

/-- Valid sample probabilities give a pattern probability in the unit interval. -/
theorem patternLikelihood_mem_Icc {p : S → ℝ} (hp : ∀ s, p s ∈ Set.Icc 0 1) (v : Finset S) :
    patternLikelihood p v ∈ Set.Icc 0 1 := by
  have hn (u : Finset S) : 0 ≤ patternLikelihood p u :=
    mul_nonneg (prod_nonneg fun s _ => (hp s).1)
      (prod_nonneg fun s _ => sub_nonneg.mpr (hp s).2)
  exact ⟨hn v, sum_patternLikelihood p ▸ single_le_sum (fun u _ => hn u) (mem_univ v)⟩

variable {M : Type*} [Fintype M]

/-- The probability that none of the independent variants exhibits `v`. -/
def noVariantProbability {R : Type*} [CommRing R] (p : M → S → R) (v : Finset S) : R :=
  ∏ μ, (1 - patternLikelihood (p μ) v)

/-- The negative log probability of *no* supporting variant, before normalization. We use the
logarithm on positive inputs: a certain pattern has no finite score. -/
noncomputable def rawReliability (p : M → S → ℝ) (v : Finset S)
    (h : ∀ μ, patternLikelihood (p μ) v < 1) : ℝ :=
  -(Set.Ioi (0 : ℝ)).domRestrict Real.log
    ⟨noVariantProbability p v, prod_pos fun μ _ => sub_pos.mpr (h μ)⟩

/-- Reiter et al., equation (5): divide the negative log probability of no supporting variant
by the number of variants. This normalized score is the vertex weight in the conflict graph. -/
noncomputable def reliabilityWeight [Nonempty M] (p : M → S → ℝ) (v : Finset S)
    (h : ∀ μ, patternLikelihood (p μ) v < 1) : ℝ :=
  rawReliability p v h / ((Fintype.card M).toPNat Fintype.card_pos : ℕ)

/-- Valid posterior probabilities give nonnegative finite reliability whenever no variant is
certain to have the specified pattern. -/
theorem reliabilityWeight_nonneg [Nonempty M] {p : M → S → ℝ} (hp : ∀ μ s, p μ s ∈ Set.Icc 0 1)
    (v : Finset S) (h : ∀ μ, patternLikelihood (p μ) v < 1) : 0 ≤ reliabilityWeight p v h := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply neg_nonneg.mpr
  apply Real.log_nonpos (Finset.prod_nonneg fun μ _ => sub_nonneg.mpr (h μ).le)
  exact prod_le_one₀ (fun μ _ => sub_nonneg.mpr (h μ).le)
    fun μ _ => sub_le_self _ (patternLikelihood_mem_Icc (hp μ) v).1

end Likelihood

section Optimization

variable (S : Type*) [Fintype S] [DecidableEq S]

/-- All feasible retained families in the conflict graph. -/
def compatibleFamilies : Finset (Finset (Finset S)) :=
  univ.filter fun I => (I : Set (Finset S)).Pairwise Compatible

/-- All feasible deletions: each conflict has at least one endpoint in the deletion set. -/
def vertexCovers : Finset (Finset (Finset S)) :=
  univ.filter fun C => ∀ v u : Finset S, (incompatGraph S).Adj v u → v ∈ C ∨ u ∈ C

variable {S}

@[simp] theorem mem_compatibleFamilies {I : Finset (Finset S)} :
    I ∈ compatibleFamilies S ↔ (I : Set (Finset S)).Pairwise Compatible := by
  simp [compatibleFamilies]

@[simp] theorem mem_vertexCovers {C : Finset (Finset S)} :
    C ∈ vertexCovers S ↔ (incompatGraph S).IsVertexCover (C : Set (Finset S)) := by
  simp [vertexCovers, SimpleGraph.IsVertexCover]

variable {W : Type*} [AddCommGroup W] [LinearOrder W]

/-- Maximum total weight among the pairwise compatible families. The empty family is feasible. -/
def maxCompatibleWeight (w : Finset S → W) : W :=
  (compatibleFamilies S).sup' ⟨∅, by simp⟩ (fun I => ∑ v ∈ I, w v)

/-- Minimum total weight among the vertex covers. Deleting all patterns is feasible. -/
def minCoverWeight (w : Finset S → W) : W :=
  (vertexCovers S).inf' ⟨univ, by simp [SimpleGraph.isVertexCover_univ]⟩ (fun C => ∑ v ∈ C, w v)

private theorem compl_mem_vertexCovers_iff (I : Finset (Finset S)) :
    Iᶜ ∈ vertexCovers S ↔ I ∈ compatibleFamilies S := by
  rw [mem_vertexCovers, mem_compatibleFamilies, isVertexCover_compl_iff_pairwise]

/-- **Minimum-weight vertex-cover duality.** The most weight a compatible family can retain
is the weight of all patterns minus the least weight of a cover. Both optima are taken over
nonempty finite collections; in particular both are attained. -/
theorem maxCompatibleWeight_eq_total_sub_minCoverWeight [IsOrderedAddMonoid W]
    (w : Finset S → W) : maxCompatibleWeight w = (∑ v, w v) - minCoverWeight w := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro I hI
    have hc := Finset.inf'_le (fun C => ∑ v ∈ C, w v) ((compl_mem_vertexCovers_iff I).2 hI)
    rw [le_sub_iff_add_le, ← I.sum_add_sum_compl w]
    exact add_le_add_right hc _
  · obtain ⟨C, hC, hmin⟩ := Finset.exists_mem_eq_inf'
      (show (vertexCovers S).Nonempty from ⟨univ, by simp [SimpleGraph.isVertexCover_univ]⟩)
      (fun C => ∑ v ∈ C, w v)
    have hI : Cᶜ ∈ compatibleFamilies S := (compl_mem_vertexCovers_iff Cᶜ).1 (by
      rwa [compl_compl])
    rw [minCoverWeight, hmin, ← eq_sub_of_add_eq (C.sum_compl_add_sum w)]
    exact Finset.le_sup' (fun I => ∑ v ∈ I, w v) hI

/-- Complementation pairs the optimizing families themselves, even when there are tied optima. -/
theorem optimal_iff_compl_optimal [IsOrderedAddMonoid W] (w : Finset S → W)
    (I : Finset (Finset S)) :
    (I ∈ compatibleFamilies S ∧ ∑ v ∈ I, w v = maxCompatibleWeight w) ↔
      Iᶜ ∈ vertexCovers S ∧ ∑ v ∈ Iᶜ, w v = minCoverWeight w := by
  rw [compl_mem_vertexCovers_iff, maxCompatibleWeight_eq_total_sub_minCoverWeight,
    eq_sub_of_add_eq (I.sum_add_sum_compl w), sub_right_inj]

end Optimization

end Domains.Biology.CancerGenomics.CompatibleMutationPatterns
