/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.CompactCoalescentHistories
import Mathlib.Data.Fin.VecNotation

open Finset
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting
open MathlibExt.Biology.Phylogenetics.TreeCount
open Domains.Biology.PopulationGenetics.CompactCoalescentHistories

namespace CompactCoalescentHistoriesTest

/-! ### Wu (2016), Figure 1 and Table 1 -/

-- The species tree `((A, B), C)` of Wu's Figure 1, with species `A = 0`, `B = 1`, `C = 2`; its
-- branches are `A = {0}`, `B = {1}`, `C = {2}`, `D = {0, 1}` and the root branch `E`.
noncomputable abbrev wuT : SpeciesTree 3 := .node (.node (.leaf 0) (.leaf 1) 1) (.leaf 2) 0

-- The lineages `a₁, a₂, a₃, b₁, b₂, c₁` are `0, …, 5`.
def wuPop : Fin 6 → Fin 3 := ![0, 0, 0, 1, 1, 2]

-- The gene tree `r = (h, q)`, `h = (g, b₁)`, `g = (a₁, a₂)`, `q = (p, c₁)`, `p = (a₃, b₂)`.
def wuG : PlaneTree (Fin 6) :=
  .node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 3)) (.node (.node (.leaf 2) (.leaf 4)) (.leaf 5))

-- The upper lineage counts of the branches `A, B, C, D` recorded by a compact history.
def wuRow (ch : Finset (Fin 3) → ℕ) : ℕ × ℕ × ℕ × ℕ := (ch {0}, ch {1}, ch {2}, ch {0, 1})

-- Each species labels one leaf.
example : wuT.shape.leaves.Nodup := by decide

example : wuT.clusters = {{0}, {1}, {2}, {0, 1}, univ} := by decide

-- Ten coalescent histories and the seven compact histories of Table 1, each with the number of
-- histories it combines.
example : (histories wuT wuPop wuG).card = 10 := by decide

example : (compactHistories wuT wuPop wuG).card = 7 := by decide

example : (histories wuT wuPop wuG).val.map (fun h => wuRow (compact wuT wuPop h)) =
    {(3, 2, 1, 5), (3, 2, 1, 4), (3, 2, 1, 4), (3, 2, 1, 3), (3, 2, 1, 3), (3, 2, 1, 2),
      (2, 2, 1, 4), (2, 2, 1, 3), (2, 2, 1, 3), (2, 2, 1, 2)} := by decide

-- The history of Figure 1a: `g` on `A`, `p` on `D`, and `h`, `q`, `r` on the root branch.
def wuH₁ : History (Fin 6) 3 :=
  .node univ (.node univ (.node {0} (.leaf 0) (.leaf 1)) (.leaf 3))
    (.node univ (.node {0, 1} (.leaf 2) (.leaf 4)) (.leaf 5))

-- The other history with compact history `{2, 2, 1, 3}`: `h` on `D` and `p` on the root branch.
def wuH₂ : History (Fin 6) 3 :=
  .node univ (.node {0, 1} (.node {0} (.leaf 0) (.leaf 1)) (.leaf 3))
    (.node univ (.node univ (.leaf 2) (.leaf 4)) (.leaf 5))

example : wuH₁ ∈ histories wuT wuPop wuG ∧ wuH₁.geneTree = wuG := by decide

-- Wu's lineage counts for this history: `u_A = 3`, `v_A = 2`, `u_E = 4`, `v_E = 1`; three
-- coalescences on the root branch, `n_r = 3` and `n_h = n_q = 1`.
example : lowerCount wuPop {0} wuH₁ = 3 ∧ upperCount wuPop {0} wuH₁ = 2 ∧
    lowerCount wuPop univ wuH₁ = 4 ∧ upperCount wuPop univ wuH₁ = 1 ∧
    coalCount univ wuH₁ = 3 := by decide

-- `w_E(h) = 3! · (1/3) · 1 · 1 = 2`.
example : mergeWeight univ wuH₁ = 2 := by
  simp (config := { decide := true }) [mergeWeight, invCoalProd, coalCount, wuH₁, Nat.factorial]
  norm_num

-- Its compact history `{2, 2, 1, 3}`, and the counts it determines (Lemma 3.1).
def wuCh : Finset (Fin 3) → ℕ := fun b =>
  if b = {0} then 2 else if b = {1} then 2 else if b = {2} then 1 else if b = {0, 1} then 3 else 0

example : compact wuT wuPop wuH₁ = wuCh ∧ wuCh ∈ compactHistories wuT wuPop wuG := by decide

example : lowerOf wuT wuPop wuG wuCh {0} = 3 ∧ lowerOf wuT wuPop wuG wuCh {0, 1} = 4 ∧
    lowerOf wuT wuPop wuG wuCh univ = 4 ∧ upperOf wuT wuCh univ = 1 ∧
    (coalOf wuT wuPop wuG wuCh {0}, coalOf wuT wuPop wuG wuCh {1}, coalOf wuT wuPop wuG wuCh {2},
      coalOf wuT wuPop wuG wuCh {0, 1}, coalOf wuT wuPop wuG wuCh univ) = (1, 0, 0, 1, 3) := by
  decide

example : (histories wuT wuPop wuG).filter (compact wuT wuPop · = wuCh) = {wuH₁, wuH₂} := by
  decide

-- The coalescent coefficient of `{2, 2, 1, 3}`: `∏_b c_b! = 1! 0! 0! 1! 3! = 6` times
-- `C₁ = 1/3 + 1/6 = 1/2`.
theorem coalescentCoeff_wuCh : coalescentCoeff wuT wuPop wuG wuCh = 3 := by
  have hf : (histories wuT wuPop wuG).filter (compact wuT wuPop · = wuCh) = {wuH₁, wuH₂} := by
    decide
  have hc : wuT.clusters = {{0}, {1}, {2}, {0, 1}, univ} := by decide
  have h₁ : ∏ b ∈ wuT.clusters, invCoalProd b wuH₁ = 1 / 3 := by
    rw [hc]
    simp (config := { decide := true }) [invCoalProd, coalCount, wuH₁]
    norm_num
  have h₂ : ∏ b ∈ wuT.clusters, invCoalProd b wuH₂ = 1 / 6 := by
    rw [hc]
    simp (config := { decide := true }) [invCoalProd, coalCount, wuH₂]
    norm_num
  have h₃ : ∏ b ∈ wuT.clusters, ((coalOf wuT wuPop wuG wuCh b).factorial : ℝ) = 6 := by
    have e₁ : coalOf wuT wuPop wuG wuCh {0} = 1 := by decide
    have e₂ : coalOf wuT wuPop wuG wuCh {1} = 0 := by decide
    have e₃ : coalOf wuT wuPop wuG wuCh {2} = 0 := by decide
    have e₄ : coalOf wuT wuPop wuG wuCh {0, 1} = 1 := by decide
    have e₅ : coalOf wuT wuPop wuG wuCh univ = 3 := by decide
    rw [hc, prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
      prod_insert (by decide), prod_singleton, e₁, e₂, e₃, e₄, e₅]
    norm_num [Nat.factorial]
  rw [coalescentCoeff, hf, sum_pair (by decide), h₁, h₂, h₃]
  norm_num

-- Wu's worked example of the recurrence: `C₂(r, E, (1, 0, 0, 1, 3)) = 1/2`, from eq. (7) (every
-- species is sampled).
example : restrictedCoeff wuT wuPop wuG univ (coalCounts wuT wuPop wuG wuCh) = 1 / 2 := by
  have hT : wuT.shape.leaves.Nodup := by decide
  have hg : ∀ i ∈ wuT.taxa, ∃ a ∈ wuG.leaves, wuPop a = i := by decide
  have hch : wuCh ∈ compactHistories wuT wuPop wuG := by decide
  have hc : wuT.clusters = {{0}, {1}, {2}, {0, 1}, univ} := by decide
  have h := coalescentCoeff_eq_restrictedCoeff_taxa hT hg hch
  have h₃ : ∏ b ∈ wuT.clusters, ((coalOf wuT wuPop wuG wuCh b).factorial : ℝ) = 6 := by
    have e₁ : coalOf wuT wuPop wuG wuCh {0} = 1 := by decide
    have e₂ : coalOf wuT wuPop wuG wuCh {1} = 0 := by decide
    have e₃ : coalOf wuT wuPop wuG wuCh {2} = 0 := by decide
    have e₄ : coalOf wuT wuPop wuG wuCh {0, 1} = 1 := by decide
    have e₅ : coalOf wuT wuPop wuG wuCh univ = 3 := by decide
    rw [hc, prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
      prod_insert (by decide), prod_singleton, e₁, e₂, e₃, e₄, e₅]
    norm_num [Nat.factorial]
  have htaxa : wuT.taxa = univ := by decide
  rw [coalescentCoeff_wuCh, h₃, htaxa] at h
  linarith

-- The hypotheses of the main theorem hold here, and its count bound: `7 ≤ 6^(5 - 1)`.
example (leafLength : Fin 3 → ℝ) :
    ∑ h ∈ histories wuT wuPop wuG, historyTerm wuT leafLength wuPop h =
      ∑ ch ∈ compactHistories wuT wuPop wuG,
        (∏ b ∈ wuT.clusters,
          branchProb wuT leafLength b (lowerOf wuT wuPop wuG ch b) (upperOf wuT ch b) /
            (numMergeSeqs (lowerOf wuT wuPop wuG ch b) (upperOf wuT ch b) : ℝ)) *
          coalescentCoeff wuT wuPop wuG ch :=
  (sum_histories_eq_sum_compactHistories (by decide) leafLength wuPop wuG).2.1

example : (compactHistories wuT wuPop wuG).card ≤ 6 ^ 4 := by
  have h := card_compactHistories_le (T := wuT) (pop := wuPop) wuG
  have h₁ : Multiset.card wuG.leaves = 6 := by decide
  have h₂ : wuT.clusters.card = 5 := by decide
  rwa [h₁, h₂] at h

-- Not histories: `g = (a₁, a₂)` on the branch `B`, which is not ancestral to `A`, and `h` on
-- `A`, below its child `g` on `D`.
example : History.node univ (.node univ (.node {1} (.leaf 0) (.leaf 1)) (.leaf 3))
    (.node univ (.node {0, 1} (.leaf 2) (.leaf 4)) (.leaf 5)) ∉ histories wuT wuPop wuG := by
  decide

example : History.node univ (.node {0} (.node {0, 1} (.leaf 0) (.leaf 1)) (.leaf 3))
    (.node univ (.node {0, 1} (.leaf 2) (.leaf 4)) (.leaf 5)) ∉ histories wuT wuPop wuG := by
  decide

-- A gene tree sampling a species outside the species tree has no history.
example : histories (.leaf 0 : SpeciesTree 2) id (.node (.leaf 0) (.leaf 1)) = ∅ := by decide

/-! ### One lineage per species: agreement with `geneTreeProb` -/

private theorem tavareProb_one_one (x : ℝ) : tavareProb 1 1 x = 1 := by
  simp [tavareProb]
  norm_num

private theorem prod_choose_one_three : ∏ i ∈ Ioc 1 3, ((i.choose 2 : ℕ) : ℝ) = 3 := by
  rw [show Ioc 1 3 = {2, 3} by decide, prod_pair (by decide)]
  norm_num [Nat.choose]

private theorem clusters_triple' (t : ℝ) :
    (triple t).clusters = {{0}, {1}, {2}, {0, 1}, univ} := by
  have h : (triple 0).clusters = {{0}, {1}, {2}, {0, 1}, univ} := by decide
  exact h

-- On the three-species tree `((0, 1), 2)` with one lineage per species, the gene tree
-- `((0, 1), 2)` has two histories (the cherry on the branch `{0, 1}` or on the root branch), and
-- the coalescent-history sum is `(1 - e^{-t}) + e^{-t} / 3`, the matching probability
-- `geneTreeProb_triple_matching`.
def tripleG : PlaneTree (Fin 3) := .node (.node (.leaf 0) (.leaf 1)) (.leaf 2)

private theorem histories_triple (t : ℝ) :
    histories (triple t) id tripleG =
      {.node univ (.node {0, 1} (.leaf 0) (.leaf 1)) (.leaf 2),
        .node univ (.node univ (.leaf 0) (.leaf 1)) (.leaf 2)} := by
  have h : histories (triple 0) id tripleG =
      {.node univ (.node {0, 1} (.leaf 0) (.leaf 1)) (.leaf 2),
        .node univ (.node univ (.leaf 0) (.leaf 1)) (.leaf 2)} := by decide
  exact h

example (t : ℝ) (leafLength : Fin 3 → ℝ) :
    ∑ h ∈ histories (triple t) id tripleG, historyTerm (triple t) leafLength id h =
      geneTreeProb (triple t) (· = tripleTree {0, 1}) := by
  rw [geneTreeProb_triple_matching, histories_triple, sum_pair (by decide)]
  simp only [historyTerm, clusters_triple']
  rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
    prod_insert (by decide), prod_singleton, prod_insert (by decide), prod_insert (by decide),
    prod_insert (by decide), prod_insert (by decide), prod_singleton]
  simp (config := { decide := true }) [mergeWeight, invCoalProd, coalCount, lowerCount,
    upperCount, numMergeSeqs, branchProb, branchLength, subtreeOf, triple, SpeciesTree.taxa]
  rw [prod_choose_one_three, tavareProb_one_one, tavareProb_one_one, tavareProb_one_one,
    tavareProb_two_one, tavareProb_two_two]
  ring

-- The discordant gene tree `((0, 2), 1)` has one history, both coalescences on the root branch,
-- and the coalescent-history sum is `e^{-t} / 3`, as `geneTreeProb_triple_cherry_02`.
def tripleG₀₂ : PlaneTree (Fin 3) := .node (.node (.leaf 0) (.leaf 2)) (.leaf 1)

private theorem histories_triple₀₂ (t : ℝ) :
    histories (triple t) id tripleG₀₂ =
      {.node univ (.node univ (.leaf 0) (.leaf 2)) (.leaf 1)} := by
  have h : histories (triple 0) id tripleG₀₂ =
      {.node univ (.node univ (.leaf 0) (.leaf 2)) (.leaf 1)} := by decide
  exact h

example (t : ℝ) (leafLength : Fin 3 → ℝ) :
    ∑ h ∈ histories (triple t) id tripleG₀₂, historyTerm (triple t) leafLength id h =
      geneTreeProb (triple t) (· = tripleTree {0, 2}) := by
  rw [geneTreeProb_triple_cherry_02, histories_triple₀₂, sum_singleton]
  simp only [historyTerm, clusters_triple']
  rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
    prod_insert (by decide), prod_singleton]
  simp (config := { decide := true }) [mergeWeight, invCoalProd, coalCount, lowerCount,
    upperCount, numMergeSeqs, branchProb, branchLength, subtreeOf, triple, SpeciesTree.taxa]
  rw [prod_choose_one_three, tavareProb_one_one, tavareProb_one_one, tavareProb_one_one,
    tavareProb_two_two]
  norm_num [Nat.factorial]
  ring

/-! ### A species with no sampled lineage -/

-- One lineage from each of `A = 0` and `B = 1` on `((A, B), C)`: no lineage enters the branch
-- `{2}` of `C`, and the root of the gene tree may sit below the root branch.
def unsampledPop : Fin 2 → Fin 3 := ![0, 1]

def unsampledG : PlaneTree (Fin 2) := .node (.leaf 0) (.leaf 1)

-- Two histories: the coalescence on the branch `{0, 1}` or on the root branch.
private theorem histories_unsampled (t : ℝ) :
    histories (triple t) unsampledPop unsampledG =
      {.node {0, 1} (.leaf 0) (.leaf 1), .node univ (.leaf 0) (.leaf 1)} := by
  have h : histories (triple 0) unsampledPop unsampledG =
      {.node {0, 1} (.leaf 0) (.leaf 1), .node univ (.leaf 0) (.leaf 1)} := by decide
  exact h

example (t : ℝ) : (histories (triple t) unsampledPop unsampledG).card = 2 := by
  rw [histories_unsampled]
  decide

example (t : ℝ) : History.node {0, 1} (.leaf 0) (.leaf 1) ∈
    histories (triple t) unsampledPop unsampledG ∧
      ({0, 1} : Finset (Fin 3)) ≠ (triple t).taxa := by
  have h : (triple t).taxa = univ := by
    have h : (triple 0).taxa = univ := by decide
    exact h
  rw [histories_unsampled, h]
  decide

-- The coalescent-history sum is `(1 - e^{-t}) + e^{-t} = 1`: the branch `{2}`, which no lineage
-- enters, contributes `p₀₀ = 1` (Tavaré's closed form would give `tavareProb 0 0 = -1`).
example (t : ℝ) (leafLength : Fin 3 → ℝ) :
    ∑ h ∈ histories (triple t) unsampledPop unsampledG,
      historyTerm (triple t) leafLength unsampledPop h = 1 := by
  rw [histories_unsampled, sum_pair (by decide)]
  simp only [historyTerm, clusters_triple']
  rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
    prod_insert (by decide), prod_singleton, prod_insert (by decide), prod_insert (by decide),
    prod_insert (by decide), prod_insert (by decide), prod_singleton]
  simp (config := { decide := true }) [mergeWeight, invCoalProd, coalCount, lowerCount,
    upperCount, numMergeSeqs, branchProb, branchLength, subtreeOf, triple, SpeciesTree.taxa]
  simp only [tavareProb_one_one, tavareProb_two_one, tavareProb_two_two]
  ring

-- Part 3 of the main theorem off eq. (7), on the species tree with branch length `0` (the
-- coefficients do not involve lengths). The history with its coalescence on `{0, 1}` has compact
-- history `(1, 1, 0, 1)` on `A, B, C, {0, 1}`, which it alone gives, with one coalescence, on
-- `{0, 1}`, and coalescent coefficient `1`.
def unsampledH₁ : History (Fin 2) 3 := .node {0, 1} (.leaf 0) (.leaf 1)

def unsampledCh : Finset (Fin 3) → ℕ := fun b => if b = {0} ∨ b = {1} ∨ b = {0, 1} then 1 else 0

def unsampledC : Finset (Fin 3) → ℕ := fun b => if b = {0, 1} then 1 else 0

example : compact (triple 0) unsampledPop unsampledH₁ = unsampledCh ∧
    unsampledCh ∈ compactHistories (triple 0) unsampledPop unsampledG ∧
    coalCounts (triple 0) unsampledPop unsampledG unsampledCh = unsampledC := by decide

private theorem coalescentCoeff_unsampled :
    coalescentCoeff (triple 0) unsampledPop unsampledG unsampledCh = 1 := by
  have hf : (histories (triple 0) unsampledPop unsampledG).filter
      (compact (triple 0) unsampledPop · = unsampledCh) = {unsampledH₁} := by decide
  have hc : ∀ b ∈ (triple 0).clusters,
      coalOf (triple 0) unsampledPop unsampledG unsampledCh b ≤ 1 := by decide
  have h₁ : ∏ b ∈ (triple 0).clusters,
      ((coalOf (triple 0) unsampledPop unsampledG unsampledCh b).factorial : ℝ) = 1 :=
    prod_eq_one fun b hb => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hc b hb) with h | h <;> simp [h]
  have h₂ : ∏ b ∈ (triple 0).clusters, invCoalProd b unsampledH₁ = 1 := by
    rw [clusters_triple']
    simp (config := { decide := true }) [invCoalProd, coalCount, unsampledH₁]
  rw [coalescentCoeff, hf, sum_singleton, h₁, h₂, one_mul]

-- The recurrence, evaluated from its definition: `C₂(g, b, c(ch))` is `1` for `b = {0, 1}`,
-- where the root of the gene tree sits, and `0` on every other branch, the root branch included.
private theorem restrictedCoeff_unsampled (b : Finset (Fin 3)) :
    restrictedCoeff (triple 0) unsampledPop unsampledG b unsampledC =
      if b = {0, 1} then 1 else 0 := by
  by_cases hb : b = {0, 1}
  · subst hb
    have hp : Fintype.piFinset (fun x => range (Function.update unsampledC {0, 1}
        (unsampledC {0, 1} - 1) x + 1)) = {0} := by decide
    simp only [unsampledG, restrictedCoeff, hp, sum_singleton]
    simp (config := { decide := true }) [unsampledC, triple, unsampledPop]
  · have h0 : unsampledC b = 0 := by simp [unsampledC, hb]
    simp [unsampledG, restrictedCoeff, h0, hb]

example : restrictedCoeff (triple 0) unsampledPop unsampledG (triple 0).taxa unsampledC = 0 := by
  rw [restrictedCoeff_unsampled, ite_eq_right (by decide)]

-- So `∏_b c_b! ∑_b C₂(g, b, c(ch)) = 1 · 1 = C(ch)`, the sum taking its value off the root branch.
example : (∏ b ∈ (triple 0).clusters,
      ((coalOf (triple 0) unsampledPop unsampledG unsampledCh b).factorial : ℝ)) *
      ∑ b ∈ (triple 0).clusters, restrictedCoeff (triple 0) unsampledPop unsampledG b unsampledC =
    coalescentCoeff (triple 0) unsampledPop unsampledG unsampledCh := by
  have hc : ∀ b ∈ (triple 0).clusters,
      coalOf (triple 0) unsampledPop unsampledG unsampledCh b ≤ 1 := by decide
  have h₁ : ∏ b ∈ (triple 0).clusters,
      ((coalOf (triple 0) unsampledPop unsampledG unsampledCh b).factorial : ℝ) = 1 :=
    prod_eq_one fun b hb => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hc b hb) with h | h <;> simp [h]
  simp only [restrictedCoeff_unsampled, sum_ite_eq', h₁, coalescentCoeff_unsampled]
  rw [ite_eq_left (by decide)]
  norm_num

-- The count bound: `2 ≤ 2^(5 - 1)` compact histories.
example : (compactHistories (triple 0) unsampledPop unsampledG).card = 2 ∧
    (compactHistories (triple 0) unsampledPop unsampledG).card ≤ 2 ^ 4 := by
  refine ⟨by decide, ?_⟩
  have h := card_compactHistories_le (T := triple 0) (pop := unsampledPop) unsampledG
  have h₁ : Multiset.card unsampledG.leaves = 2 := by decide
  have h₂ : (triple 0).clusters.card = 5 := by decide
  rwa [h₁, h₂] at h

/-! ### Counts off the branches -/

-- `restrictedCoeff` reads its counts on every set of species: on the one-leaf species tree with
-- one sampled lineage, the zero counts give `1` on the leaf branch, while counts that are zero
-- on the branch `{0}` but `1` on the empty set, which is not a branch, give `0`.
example : restrictedCoeff (.leaf 0 : SpeciesTree 1) id (.leaf 0) {0} 0 = 1 := by
  simp (config := { decide := true }) [restrictedCoeff]

example : restrictedCoeff (.leaf 0 : SpeciesTree 1) id (.leaf 0) {0}
    (fun x => if x = ∅ then 1 else 0) = 0 :=
  restrictedCoeff_eq_zero_of_notMem_clusters (x := ∅) _ _ (by decide) (by simp)

/-! ### Leaf branches -/

-- The factor of a leaf branch reads its length from `leafLength`: on Wu's species tree, three
-- lineages entering the branch `A = {0}` and two leaving it.
example (leafLength : Fin 3 → ℝ) :
    branchProb wuT leafLength {0} 3 2 = tavareProb 3 2 (leafLength 0) := by
  simp (config := { decide := true }) [branchProb, branchLength, subtreeOf]

-- Two species `0, 1` with lineages `a₁, a₂` from `0` and `b₁` from `1`: the gene tree
-- `((a₁, a₂), b₁)` has two histories, the cherry on the leaf branch `{0}` or on the root branch,
-- and the coalescent-history sum is `(1 - e^{-ℓ₀}) + e^{-ℓ₀} / 3 = 1 - (2/3) e^{-ℓ₀}`, with `ℓ₀`
-- the length of the leaf branch of `0`.
noncomputable abbrev pairT : SpeciesTree 2 := .node (.leaf 0) (.leaf 1) 0

def pairPop : Fin 3 → Fin 2 := ![0, 0, 1]

def pairG : PlaneTree (Fin 3) := .node (.node (.leaf 0) (.leaf 1)) (.leaf 2)

example : histories pairT pairPop pairG =
    {.node univ (.node {0} (.leaf 0) (.leaf 1)) (.leaf 2),
      .node univ (.node univ (.leaf 0) (.leaf 1)) (.leaf 2)} := by decide

example (leafLength : Fin 2 → ℝ) :
    ∑ h ∈ histories pairT pairPop pairG, historyTerm pairT leafLength pairPop h =
      1 - 2 / 3 * Real.exp (-leafLength 0) := by
  have hH : histories pairT pairPop pairG =
      {.node univ (.node {0} (.leaf 0) (.leaf 1)) (.leaf 2),
        .node univ (.node univ (.leaf 0) (.leaf 1)) (.leaf 2)} := by decide
  have hc : pairT.clusters = {{0}, {1}, univ} := by decide
  have hd : ∏ i ∈ Ioc 1 3, ((i.choose 2 : ℕ) : ℝ) = 3 := by
    rw [show Ioc 1 3 = {2, 3} by decide, prod_pair (by decide)]
    norm_num [Nat.choose]
  rw [hH, sum_pair (by decide)]
  simp only [historyTerm, hc]
  rw [prod_insert (by decide), prod_insert (by decide), prod_singleton, prod_insert (by decide),
    prod_insert (by decide), prod_singleton]
  simp (config := { decide := true }) [mergeWeight, invCoalProd, coalCount, lowerCount,
    upperCount, numMergeSeqs, branchProb, branchLength, subtreeOf]
  rw [hd, tavareProb_one_one, tavareProb_two_one, tavareProb_two_two]
  ring

end CompactCoalescentHistoriesTest
