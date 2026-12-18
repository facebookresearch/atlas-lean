/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TaxonDeletion
import MathlibExt.Analysis.Normed.Algebra.MatrixExponentialIntertwining
import Mathlib.Data.List.GetD

/-!
# Independent taxon deletion commutes with the multispecies coalescent

Nute, Chou, Molloy and Warnow (2018, Lemma 2) show that when the set of taxa present for a gene
is independent of its gene tree, the observed gene tree (the gene tree restricted to the present
taxa) has the law of the multispecies coalescent on the species tree restricted to the present
taxa, whichever of the gene tree and the set of present taxa is generated first. Given the set
`Y` of present taxa, this is the statement below for that `Y`.

Source: M. Nute, J. Chou, E. K. Molloy and T. Warnow, "The performance of coalescent-based species
tree estimation methods under models of missing data", BMC Genomics 19 (Suppl. 5) (2018) 286,
Lemma 2.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.TaxonDeletionWanted

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Domains.Biology.PopulationGenetics.TaxonDeletion

open Finset MeasureTheory Matrix
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting

noncomputable section

/-! ### Lineage states and mergers -/

private abbrev Block (n : ℕ) := Finset (Fin n)
private abbrev Clusters (n : ℕ) := Finset (Block n)

/-- The current nonempty, disjoint lineages and the clusters seen so far. -/
private abbrev State (n : ℕ) :=
  {s : Clusters n × Clusters n // ∅ ∉ s.1 ∧ (s.1 : Set (Block n)).PairwiseDisjoint id ∧ s.1 ⊆ s.2}

private instance (n : ℕ) : Fintype (State n) := by
  classical
  unfold State
  infer_instance

private instance (n : ℕ) : DecidableEq (State n) := Classical.decEq _

private abbrev blocks {n : ℕ} (s : State n) : Clusters n := s.val.1
private abbrev seen {n : ℕ} (s : State n) : Clusters n := s.val.2

private theorem state_ext {n : ℕ} {s u : State n} (hb : blocks s = blocks u)
    (hc : seen s = seen u) : s = u :=
  Subtype.ext (Prod.ext hb hc)

private theorem mem_restrict {n : ℕ} {Y : Block n} {G : Clusters n} {B : Block n} :
    B ∈ restrictClusters Y G ↔ B ≠ ∅ ∧ ∃ A ∈ G, A ∩ Y = B := by
  simp [restrictClusters]

private theorem restrict_union {n : ℕ} (Y : Block n) (G H : Clusters n) :
    restrictClusters Y (G ∪ H) = restrictClusters Y G ∪ restrictClusters Y H := by
  ext B
  simp only [mem_restrict, mem_union]
  aesop

private theorem restrict_insert {n : ℕ} (Y A : Block n) (G : Clusters n) :
    restrictClusters Y (insert A G) =
      if A ∩ Y = ∅ then restrictClusters Y G else insert (A ∩ Y) (restrictClusters Y G) := by
  by_cases h : A ∩ Y = ∅ <;> simp [restrictClusters, h, erase_insert_of_ne]

private def restrictState {n : ℕ} (Y : Block n) (s : State n) : State n :=
  ⟨(restrictClusters Y (blocks s), restrictClusters Y (seen s)), by
    refine ⟨fun h => (mem_restrict.mp h).1 rfl, ?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨_, A, hA, rfl⟩ := mem_restrict.mp ha
      obtain ⟨_, B, hB, rfl⟩ := mem_restrict.mp hb
      exact (s.2.2.1 hA hB (fun h => hab (congrArg (· ∩ Y) h))).mono
        inter_subset_left inter_subset_left
    · intro a ha
      obtain ⟨h0, A, hA, h⟩ := mem_restrict.mp ha
      exact mem_restrict.mpr ⟨h0, A, s.2.2.2 hA, h⟩⟩

@[simp] private theorem restrictState_blocks {n : ℕ} (Y : Block n) (s : State n) :
    blocks (restrictState Y s) = restrictClusters Y (blocks s) := rfl

@[simp] private theorem restrictState_seen {n : ℕ} (Y : Block n) (s : State n) :
    seen (restrictState Y s) = restrictClusters Y (seen s) := rfl

/-- The union of the blocks participating in a merger. -/
private def merged {n : ℕ} (q : Clusters n) : Block n := q.biUnion id

private theorem merged_pair {n : ℕ} (a b : Block n) : merged {a, b} = a ∪ b := by
  simp [merged]

private theorem merged_nonempty {n : ℕ} (s : State n) {q : Clusters n}
    (hq : q ∈ (blocks s).powersetCard 2) : (merged q).Nonempty := by
  have ⟨hsub, hcard⟩ := mem_powersetCard.mp hq
  obtain ⟨a, ha⟩ : q.Nonempty := card_pos.mp (by omega)
  have hne : a.Nonempty := nonempty_iff_ne_empty.mpr (fun h => s.2.1 (h ▸ hsub ha))
  exact hne.mono (subset_biUnion_of_mem id ha)

private theorem disjoint_merged {n : ℕ} (s : State n) {q : Clusters n}
    (hq : q ⊆ blocks s) {a : Block n} (ha : a ∈ blocks s \ q) :
    Disjoint (merged q) a := by
  rw [merged, disjoint_biUnion_left]
  exact fun b hb => s.2.2.1 (hq hb) (mem_sdiff.mp ha).1
    (fun h => (mem_sdiff.mp ha).2 (h ▸ hb))

private theorem merged_not_mem {n : ℕ} (s : State n) {q : Clusters n}
    (hq : q ∈ (blocks s).powersetCard 2) : merged q ∉ blocks s \ q :=
  fun h => (merged_nonempty s hq).ne_empty
    (disjoint_self.mp (disjoint_merged s (mem_powersetCard.mp hq).1 h))

/-- Apply one merger and record its cluster. -/
private def mergeState {n : ℕ} (s : State n) (q : Clusters n) : State n :=
  if hq : q ∈ (blocks s).powersetCard 2 then
    ⟨(insert (merged q) (blocks s \ q), insert (merged q) (seen s)), by
      refine ⟨?_, ?_, ?_⟩
      · simp only [mem_insert, mem_sdiff, not_or]
        exact ⟨(merged_nonempty s hq).ne_empty.symm, fun h => s.2.1 h.1⟩
      · intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | ha
        · exact disjoint_merged s (mem_powersetCard.mp hq).1
            ((mem_insert.mp hb).resolve_left (Ne.symm hab))
        · rcases mem_insert.mp hb with rfl | hb
          · exact (disjoint_merged s (mem_powersetCard.mp hq).1 ha).symm
          · exact s.2.2.1 (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 hab
      · intro a ha
        exact (mem_insert.mp ha).elim (fun h => mem_insert.mpr (.inl h))
          (fun h => mem_insert.mpr (.inr (s.2.2.2 (mem_sdiff.mp h).1)))⟩
  else s

private theorem mergeState_blocks {n : ℕ} (s : State n) {q : Clusters n}
    (hq : q ∈ (blocks s).powersetCard 2) :
    blocks (mergeState s q) = insert (merged q) (blocks s \ q) := by
  simp [mergeState, hq]

private theorem mergeState_seen {n : ℕ} (s : State n) {q : Clusters n}
    (hq : q ∈ (blocks s).powersetCard 2) :
    seen (mergeState s q) = insert (merged q) (seen s) := by
  simp [mergeState, hq]

private theorem mergeState_invalid {n : ℕ} (s : State n) {q : Clusters n}
    (hq : q ∉ (blocks s).powersetCard 2) : mergeState s q = s := by
  unfold mergeState
  rw [dite_eq_right hq]

private theorem mergeState_card {n : ℕ} (s : State n) {q : Clusters n}
    (hq : q ∈ (blocks s).powersetCard 2) : #(blocks (mergeState s q)) = #(blocks s) - 1 := by
  rw [mergeState_blocks s hq, card_insert_of_notMem (merged_not_mem s hq),
    card_sdiff_of_subset (mem_powersetCard.mp hq).1, (mem_powersetCard.mp hq).2]
  have := card_le_card (mem_powersetCard.mp hq).1
  rw [(mem_powersetCard.mp hq).2] at this
  omega

/-- The generator assigns rate one to each unordered pair of current lineages. -/
private def generator {n : ℕ} : (State n → ℝ) →ₗ[ℝ] State n → ℝ where
  toFun f s := ∑ q ∈ (blocks s).powersetCard 2, (f (mergeState s q) - f s)
  map_add' f g := by
    funext s
    simp only [Pi.add_apply, add_sub_add_comm, sum_add_distrib]
  map_smul' c f := by
    funext s
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sub, mul_sum]

/-- The jump chain, with the zero- and one-lineage states absorbing. -/
private def jump {n : ℕ} : Module.End ℝ (State n → ℝ) where
  toFun f s := if #(blocks s) < 2 then f s else
    (∑ q ∈ (blocks s).powersetCard 2, f (mergeState s q)) / ((#(blocks s)).choose 2 : ℝ)
  map_add' f g := by
    funext s
    by_cases hs : #(blocks s) < 2
    · simp only [hs, ite_true, Pi.add_apply]
    · simp only [hs, ite_false, Pi.add_apply, sum_add_distrib, add_div]
  map_smul' c f := by
    funext s
    by_cases hs : #(blocks s) < 2
    · simp only [hs, ite_true, RingHom.id_apply, Pi.smul_apply]
    · simp only [hs, ite_false, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
      rw [← mul_sum, mul_div_assoc]

private theorem generator_eq_jump {n : ℕ} (f : State n → ℝ) (s : State n) :
    generator f s = ((#(blocks s)).choose 2 : ℝ) * (jump f s - f s) := by
  simp only [generator, jump, LinearMap.coe_mk, AddHom.coe_mk, sum_sub_distrib,
    sum_const, card_powersetCard, nsmul_eq_mul]
  by_cases hs : #(blocks s) < 2
  · simp [Nat.choose_eq_zero_of_lt hs, hs, powersetCard_eq_empty.mpr hs]
  · have hp : (0 : ℝ) < ((#(blocks s)).choose 2 : ℕ) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 ≤ #(blocks s))
    rw [ite_eq_right hs, mul_sub, mul_div_cancel₀ _ hp.ne']

/-! ### Restriction of the generator

A merger changes the restricted state exactly when both lineages meet the retained taxa.
Disjointness gives a bijection between such pairs and the pairs in the restricted state.
-/

private theorem restrict_inj {n : ℕ} (Y : Block n) (s : State n) {a b : Block n}
    (ha : a ∈ blocks s) (hb : b ∈ blocks s) (hne : a ∩ Y ≠ ∅) (he : a ∩ Y = b ∩ Y) : a = b := by
  by_contra hn
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
  have hx' : x ∈ b ∩ Y := he ▸ hx
  exact disjoint_left.mp (s.2.2.1 ha hb hn) (mem_inter.mp hx).1 (mem_inter.mp hx').1

private theorem restrict_subset {n : ℕ} (Y : Block n) {G H : Clusters n} (h : G ⊆ H) :
    restrictClusters Y G ⊆ restrictClusters Y H := by
  intro b hb
  obtain ⟨hne, a, ha, he⟩ := mem_restrict.mp hb
  exact mem_restrict.mpr ⟨hne, a, h ha, he⟩

private theorem restrict_sdiff {n : ℕ} (Y : Block n) (s : State n) {q : Clusters n}
    (hq : q ⊆ blocks s) :
    restrictClusters Y (blocks s \ q) = restrictClusters Y (blocks s) \ restrictClusters Y q := by
  ext b
  rw [mem_sdiff]
  constructor
  · intro h
    obtain ⟨hne, a, ha, rfl⟩ := mem_restrict.mp h
    obtain ⟨ha, haq⟩ := mem_sdiff.mp ha
    refine ⟨mem_restrict.mpr ⟨hne, a, ha, rfl⟩, ?_⟩
    intro hb
    obtain ⟨_, a', ha', he⟩ := mem_restrict.mp hb
    exact haq (restrict_inj Y s (hq ha') ha (he ▸ hne) he ▸ ha')
  · rintro ⟨hb, hnot⟩
    obtain ⟨hne, a, ha, rfl⟩ := mem_restrict.mp hb
    exact mem_restrict.mpr ⟨hne, a, mem_sdiff.mpr ⟨ha, fun h =>
      hnot (mem_restrict.mpr ⟨hne, a, h, rfl⟩)⟩, rfl⟩

private theorem merged_restrict {n : ℕ} (Y : Block n) (q : Clusters n) :
    merged (restrictClusters Y q) = merged q ∩ Y := by
  ext x
  simp only [merged, mem_inter, mem_biUnion, id_eq, mem_restrict]
  constructor
  · rintro ⟨_, ⟨_, a, ha, rfl⟩, hx⟩
    exact ⟨⟨a, ha, (mem_inter.mp hx).1⟩, (mem_inter.mp hx).2⟩
  · rintro ⟨⟨a, ha, hxa⟩, hxY⟩
    have hx := mem_inter.mpr ⟨hxa, hxY⟩
    exact ⟨a ∩ Y, ⟨(Finset.Nonempty.ne_empty ⟨x, hx⟩), a, ha, rfl⟩, hx⟩

private theorem card_restrict_le {n : ℕ} (Y : Block n) (G : Clusters n) :
    #(restrictClusters Y G) ≤ #G :=
  (card_erase_le).trans card_image_le

private theorem restrict_mergeState {n : ℕ} (Y : Block n) (s : State n) {q : Clusters n}
    (hq : q ∈ (blocks s).powersetCard 2) :
    restrictState Y (mergeState s q) = mergeState (restrictState Y s) (restrictClusters Y q) := by
  have hsub : restrictClusters Y q ⊆ restrictClusters Y (blocks s) :=
    restrict_subset Y (mem_powersetCard.mp hq).1
  have hcard : #(restrictClusters Y q) ≤ 2 :=
    (card_restrict_le Y q).trans (mem_powersetCard.mp hq).2.le
  have hb : blocks (restrictState Y (mergeState s q)) =
      if merged (restrictClusters Y q) = ∅ then restrictClusters Y (blocks s) \ restrictClusters Y q
      else insert (merged (restrictClusters Y q))
        (restrictClusters Y (blocks s) \ restrictClusters Y q) := by
    change restrictClusters Y (blocks (mergeState s q)) = _
    rw [mergeState_blocks s hq, restrict_insert, restrict_sdiff Y s (mem_powersetCard.mp hq).1,
      merged_restrict]
  have hc : seen (restrictState Y (mergeState s q)) =
      if merged (restrictClusters Y q) = ∅ then restrictClusters Y (seen s)
      else insert (merged (restrictClusters Y q)) (restrictClusters Y (seen s)) := by
    change restrictClusters Y (seen (mergeState s q)) = _
    rw [mergeState_seen s hq, restrict_insert, merged_restrict]
  by_cases h2 : #(restrictClusters Y q) = 2
  · have hq' : restrictClusters Y q ∈ (blocks (restrictState Y s)).powersetCard 2 :=
      mem_powersetCard.mpr ⟨hsub, h2⟩
    have hne := (merged_nonempty (restrictState Y s) hq').ne_empty
    apply state_ext
    · rw [hb, ite_eq_right hne, mergeState_blocks _ hq', restrictState_blocks]
    · rw [hc, ite_eq_right hne, mergeState_seen _ hq', restrictState_seen]
  · have hinv : restrictClusters Y q ∉ (blocks (restrictState Y s)).powersetCard 2 := fun h =>
      h2 (mem_powersetCard.mp h).2
    rw [mergeState_invalid _ hinv]
    have h01 : #(restrictClusters Y q) = 0 ∨ #(restrictClusters Y q) = 1 := by omega
    rcases h01 with h0 | h1
    · have he := card_eq_zero.mp h0
      apply state_ext
      · simpa [he, merged] using hb
      · simpa [he, merged] using hc
    · obtain ⟨a, ha⟩ := card_eq_one.mp h1
      have ham : a ∈ restrictClusters Y q := by rw [ha]; simp
      have hne := (mem_restrict.mp ham).1
      have ham' := hsub ham
      have hseen : a ∈ restrictClusters Y (seen s) := (restrictState Y s).2.2.2 ham'
      apply state_ext
      · rw [hb, ha]
        simp [merged, hne, sdiff_singleton_eq_erase, insert_erase ham']
      · rw [hc, ha]
        simp [merged, hne, insert_eq_of_mem hseen]

private theorem generator_restrict {n : ℕ} (Y : Block n) (f : State n → ℝ) :
    generator (f ∘ restrictState Y) = generator f ∘ restrictState Y := by
  classical
  funext s
  let R := restrictClusters Y
  let S := (blocks s).powersetCard 2
  let U := (R (blocks s)).powersetCard 2
  let V := S.filter fun q => R q ∈ U
  have hz (q : Clusters n) (hq : q ∈ S) (hv : q ∉ V) :
      f (restrictState Y (mergeState s q)) - f (restrictState Y s) = 0 := by
    have hqu : R q ∉ U := fun h => hv (mem_filter.mpr ⟨hq, h⟩)
    rw [restrict_mergeState Y s hq]
    have hh : restrictClusters Y q ∉ (blocks (restrictState Y s)).powersetCard 2 := hqu
    rw [mergeState_invalid _ hh, sub_self]
  change (∑ q ∈ S, (f (restrictState Y (mergeState s q)) - f (restrictState Y s))) =
    ∑ q ∈ U, (f (mergeState (restrictState Y s) q) - f (restrictState Y s))
  rw [← sum_subset (filter_subset _ _) hz]
  refine sum_bij (fun q _ => R q) (fun q h => (mem_filter.mp h).2) ?_ ?_ ?_
  · intro q hq q' hq' he
    have hsub := (mem_powersetCard.mp (mem_filter.mp hq).1).1
    have hsub' := (mem_powersetCard.mp (mem_filter.mp hq').1).1
    have halive {v : Clusters n} (hv : v ∈ V) {a : Block n} (ha : a ∈ v) : a ∩ Y ≠ ∅ := by
      intro h
      have hs : #(restrictClusters Y v) = 2 := (mem_powersetCard.mp (mem_filter.mp hv).2).2
      have hr : restrictClusters Y v = restrictClusters Y (v.erase a) := by
        conv_lhs => rw [← insert_erase ha, restrict_insert, ite_eq_left h]
      have hle := card_restrict_le Y (v.erase a)
      rw [← hr, hs, card_erase_of_mem ha, (mem_powersetCard.mp (mem_filter.mp hv).1).2] at hle
      omega
    apply Subset.antisymm
    · intro a ha
      have hne := halive hq ha
      have hmem : a ∩ Y ∈ R q' := he ▸ mem_restrict.mpr ⟨hne, a, ha, rfl⟩
      obtain ⟨_, b, hb, hab⟩ := mem_restrict.mp hmem
      exact restrict_inj Y s (hsub' hb) (hsub ha) (hab ▸ hne) hab ▸ hb
    · intro a ha
      have hne := halive hq' ha
      have hmem : a ∩ Y ∈ R q := he.symm ▸ mem_restrict.mpr ⟨hne, a, ha, rfl⟩
      obtain ⟨_, b, hb, hab⟩ := mem_restrict.mp hmem
      exact restrict_inj Y s (hsub hb) (hsub' ha) (hab ▸ hne) hab ▸ hb
  · intro u hu
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hu
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
    obtain ⟨ha0, A, hA, hAY⟩ := mem_restrict.mp (hsub (mem_insert_self a {b}))
    obtain ⟨hb0, B, hB, hBY⟩ := mem_restrict.mp (hsub (mem_insert_of_mem (mem_singleton_self b)))
    have hAB : A ≠ B := fun e => hab (hAY.symm.trans ((congrArg (· ∩ Y) e).trans hBY))
    have hR : R {A, B} = {a, b} := by
      change restrictClusters Y (insert A (insert B ∅)) = _
      simp only [restrict_insert, hAY, hBY, ha0, hb0, ite_false]
      simp [restrictClusters]
    refine ⟨{A, B}, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hAB⟩, hR ▸ hu⟩, hR⟩
    exact insert_subset hA (singleton_subset_iff.mpr hB)
  · intro q hq
    rw [restrict_mergeState Y s (mem_filter.mp hq).1]

/-! ### The lineage-count semigroup

Averaging a continuation over the jump chain down to each possible count intertwines the
full generator with the block-counting generator.
-/

private theorem jump_apply {n : ℕ} (f : State n → ℝ) (s : State n) (hs : 2 ≤ #(blocks s)) :
    jump f s = (∑ q ∈ (blocks s).powersetCard 2, f (mergeState s q)) /
      ((#(blocks s)).choose 2 : ℝ) := by
  simp only [jump, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_right (not_lt_of_ge hs)]

private theorem jump_pow_congr {n : ℕ} {s : State n} {k : ℕ} (hk : k < #(blocks s))
    {f g : State n → ℝ} (h : ∀ u, #(blocks u) = #(blocks s) - k → f u = g u) :
    (jump ^ k) f s = (jump ^ k) g s := by
  induction k generalizing s with
  | zero => simpa using h s (by omega)
  | succ k ih =>
    have hs : 2 ≤ #(blocks s) := by omega
    simp only [pow_succ', mul_apply_eq_comp, jump_apply _ _ hs]
    congr 1
    refine sum_congr rfl fun q hq => ih (s := mergeState s q) (by rw [mergeState_card s hq]; omega)
      fun u hu => h u (by rw [mergeState_card s hq] at hu; omega)

private theorem jump_pow_generator {n : ℕ} (s : State n) {k : ℕ} (hk : k < #(blocks s))
    (f : State n → ℝ) :
    (jump ^ k) (generator f) s = ((#(blocks s) - k).choose 2 : ℝ) *
      ((jump ^ (k + 1)) f s - (jump ^ k) f s) := by
  let c : ℝ := ((#(blocks s) - k).choose 2 : ℕ)
  calc
    _ = (jump ^ k) (c • (jump f - f)) s := by
      refine jump_pow_congr hk fun u hu => ?_
      rw [generator_eq_jump, hu]
      rfl
    _ = _ := by simp [c, pow_succ, smul_eq_mul]

/-- The expectation at a specified smaller lineage count, starting from one fixed state. -/
private def atCount {n : ℕ} (s : State n) :
    (State n → ℝ) →ₗ[ℝ] Fin (#(blocks s) + 1) → ℝ where
  toFun f i := if (i : ℕ) = 0 then 0 else (jump ^ (#(blocks s) - (i : ℕ))) f s
  map_add' f g := by
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  map_smul' c f := by
    funext i
    by_cases hi : i = 0 <;> simp [hi]

private theorem count_generator_apply {m : ℕ} (v : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (blockCountingGenerator m *ᵥ v) i =
      if hi : 2 ≤ (i : ℕ) then ((i.val.choose 2 : ℕ) : ℝ) *
        (v ⟨i.val - 1, by omega⟩ - v i) else 0 := by
  classical
  unfold Matrix.mulVec dotProduct
  simp only [blockCountingGenerator, Matrix.of_apply]
  by_cases hi : 2 ≤ (i : ℕ)
  · rw [dite_eq_left hi]
    let j : Fin (m + 1) := ⟨i.val - 1, by omega⟩
    have hji : j ≠ i := fun h => by
      have hh := congrArg Fin.val h
      change i.val - 1 = i.val at hh
      omega
    rw [Fintype.sum_eq_add j i hji]
    · simp [j, show i.val - 1 + 1 = i.val by omega, mul_sub]
      ring
    · intro k hk
      have hki : ¬ k.val + 1 = i.val := fun h => hk.1 (Fin.ext (by change k.val = i.val - 1; omega))
      simp [hki, hk.2]
  · simp [hi, Nat.choose_eq_zero_of_lt (show i.val < 2 by omega)]

private theorem atCount_generator {n : ℕ} (s : State n) (f : State n → ℝ) :
    atCount s (generator f) = blockCountingGenerator (#(blocks s)) *ᵥ (atCount s f) := by
  funext i
  have hi := i.isLt
  rw [count_generator_apply]
  change (if (i : ℕ) = 0 then 0 else _) = _
  by_cases h0 : (i : ℕ) = 0
  · simp [h0]
  · rw [ite_eq_right h0, jump_pow_generator s (by omega)]
    have he : #(blocks s) - (#(blocks s) - i.val) = i.val := by omega
    rw [he]
    by_cases h2 : 2 ≤ i.val
    · rw [dite_eq_left h2]
      have h1 : i.val - 1 ≠ 0 := by omega
      have hsub : #(blocks s) - i.val + 1 = #(blocks s) - (i.val - 1) := by omega
      simp only [atCount, LinearMap.coe_mk, AddHom.coe_mk, h0, ite_false, h1, hsub]
    · simp [h2, Nat.choose_eq_zero_of_lt (show i.val < 2 by omega)]

private theorem exp_intertwine {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (L : (ι → ℝ) →ₗ[ℝ] κ → ℝ)
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (h : ∀ f, L (A *ᵥ f) = B *ᵥ L f) (t : ℝ) (f : ι → ℝ) :
    L (NormedSpace.exp (t • A) *ᵥ f) = NormedSpace.exp (t • B) *ᵥ L f := by
  have hmat : B * LinearMap.toMatrix' L = LinearMap.toMatrix' L * A := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_mul_apply, Matrix.toLin'_mul_apply, Matrix.toLin'_toMatrix']
    exact (h v).symm
  have htm : (t • B) * LinearMap.toMatrix' L = LinearMap.toMatrix' L * (t • A) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hmat]
  have he := Matrix.exp_mul_eq_mul_exp_of_mul_eq htm
  rw [← LinearMap.toMatrix'_mulVec, Matrix.mulVec_mulVec, ← he, ← Matrix.mulVec_mulVec,
    LinearMap.toMatrix'_mulVec]

/-- The expectation after running the branch generator for length `t`. -/
private def evolve {n : ℕ} (t : ℝ) (f : State n → ℝ) : State n → ℝ :=
  NormedSpace.exp (t • LinearMap.toMatrix' (generator (n := n))) *ᵥ f

private theorem evolve_add {n : ℕ} (t u : ℝ) (f : State n → ℝ) :
    evolve (t + u) f = evolve t (evolve u f) := by
  let A := LinearMap.toMatrix' (generator (n := n))
  have h : Commute (t • A) (u • A) := by
    unfold Commute SemiconjBy
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, mul_comm t u]
  change NormedSpace.exp ((t + u) • A) *ᵥ f = _
  rw [add_smul, Matrix.exp_add_of_commute _ _ h, ← Matrix.mulVec_mulVec]
  rfl

private theorem evolve_restrict {n : ℕ} (Y : Block n) (t : ℝ) (f : State n → ℝ) :
    evolve t (f ∘ restrictState Y) = evolve t f ∘ restrictState Y := by
  let L : (State n → ℝ) →ₗ[ℝ] State n → ℝ :=
    { toFun := fun f => f ∘ restrictState Y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (exp_intertwine L _ _ (fun g => by
    simp only [LinearMap.toMatrix'_mulVec]
    exact (generator_restrict Y g).symm) t f).symm

private theorem evolve_count {n : ℕ} (s : State n) (hs : 1 ≤ #(blocks s)) (t : ℝ)
    (f : State n → ℝ) :
    evolve t f s = ∑ j ∈ Icc 1 #(blocks s), tavareProb #(blocks s) j t *
      (jump ^ (#(blocks s) - j)) f s := by
  have he := congrFun
    (exp_intertwine (atCount s) (LinearMap.toMatrix' generator)
      (blockCountingGenerator (#(blocks s)))
      (fun f => by rw [LinearMap.toMatrix'_mulVec, atCount_generator]) t f)
    (Fin.last (#(blocks s)))
  change atCount s (evolve t f) _ = _ at he
  let m := #(blocks s)
  have hm0 : m ≠ 0 := by change 1 ≤ m at hs; omega
  have hl : atCount s (evolve t f) (Fin.last m) = evolve t f s := by
    change (if m = 0 then 0 else (jump ^ (m - m)) (evolve t f) s) = _
    simp [hm0]
  rw [hl] at he
  rw [he]
  let g : ℕ → ℝ := fun j => if hj : j < m + 1 then
    (NormedSpace.exp (t • blockCountingGenerator m) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      (Fin.last m) ⟨j, hj⟩ * atCount s f ⟨j, hj⟩ else 0
  have hg : (NormedSpace.exp (t • blockCountingGenerator m) *ᵥ atCount s f) (Fin.last m) =
      ∑ j ∈ range (m + 1), g j := by
    rw [← Fin.sum_univ_eq_sum_range g]
    unfold Matrix.mulVec dotProduct
    exact Fintype.sum_congr _ _ fun (j : Fin (m + 1)) => by
      simp only [g, dite_eq_left j.isLt]
      rfl
  rw [hg]
  calc
    _ = ∑ j ∈ Icc 1 m, g j := by
      symm
      refine sum_subset (fun j hj => mem_range.mpr (by have := (mem_Icc.mp hj).2; omega)) ?_
      intro j hj hn
      have hj0 : j = 0 := by have := mem_range.mp hj; by_contra h; exact hn (mem_Icc.mpr (by omega))
      subst j
      simp [g, atCount]
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨hj1, hjm⟩ := mem_Icc.mp hj
      have hlt : j < m + 1 := by omega
      dsimp only [g]
      rw [dite_eq_left hlt, exp_blockCountingGenerator_apply _ _ _ _ hj1 hjm]
      change tavareProb m j t * (if j = 0 then 0 else (jump ^ (m - j)) f s) = _
      rw [ite_eq_right (show j ≠ 0 by omega)]

/-! ### Ranked histories and the jump chain -/

/-- Merging two blocks `a < b` replaces them by their union. -/
private theorem mergeBlocks_perm {n : ℕ} {bs : List (Finset (Fin n))} {a b : ℕ} (hab : a < b)
    (hb : b < bs.length) :
    ∃ R : List (Finset (Fin n)), bs.Perm (bs[a] :: bs[b] :: R) ∧
      (mergeBlocks bs a b).Perm ((bs[a] ∪ bs[b]) :: R) := by
  have ha : a < bs.length := hab.trans hb
  have hlen : b - 1 < (bs.eraseIdx a).length := by
    rw [List.length_eraseIdx_of_lt ha]; omega
  have hget : (bs.eraseIdx a)[b - 1] = bs[b] := by
    rw [List.getElem_eraseIdx_of_ge hlen (by omega)]
    congr 1; omega
  refine ⟨(bs.eraseIdx a).eraseIdx (b - 1), ?_, ?_⟩
  · refine (List.getElem_cons_eraseIdx_perm ha).symm.trans (List.Perm.cons _ ?_)
    rw [← hget]
    exact (List.getElem_cons_eraseIdx_perm hlen).symm
  · set U := bs[a] ∪ bs[b]
    have hU : bs.getD a ∅ ∪ bs.getD b ∅ = U := by
      rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
    unfold mergeBlocks
    rw [hU]
    have hb' : b < (bs.set a U).length := by simpa using hb
    have h1 := List.getElem_cons_eraseIdx_perm hb'
    have h2 := List.set_perm_cons_eraseIdx ha U
    have h3 : (bs.set a U)[b] = bs[b] := by
      rw [List.getElem_set_ne (by omega)]
    rw [h3] at h1
    have h4 : (bs[b] :: ((bs.set a U).eraseIdx b)).Perm (bs[b] :: U ::
        (bs.eraseIdx a).eraseIdx (b - 1)) := by
      refine h1.trans (h2.trans ?_)
      refine (List.Perm.cons _ ?_).trans (List.Perm.swap _ _ _)
      rw [← hget]
      exact (List.getElem_cons_eraseIdx_perm hlen).symm
    exact (List.perm_cons _).1 h4

/-- The two lineages of a pair, in increasing order. -/
private theorem pair_min_max {k : ℕ} (q : LineagePair k) :
    ∃ x y : Fin k, x < y ∧ q.1 = {x, y} ∧
      (q.1.map Fin.valEmbedding).min.getD 0 = x ∧
      (q.1.map Fin.valEmbedding).max.getD 0 = y := by
  obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.1 q.2
  have key : ∀ x y : Fin k, x < y → q.1 = {x, y} →
      (q.1.map Fin.valEmbedding).min.getD 0 = x ∧
      (q.1.map Fin.valEmbedding).max.getD 0 = y := by
    intro x y h he
    have hm : q.1.map Fin.valEmbedding = {(x : ℕ), (y : ℕ)} := by rw [he]; simp
    have h' : (x : ℕ) ≤ y := h.le
    rw [hm, Finset.min_insert, Finset.min_singleton, Finset.max_insert, Finset.max_singleton,
      min_eq_left (WithTop.coe_le_coe.2 h'), max_eq_right (WithBot.coe_le_coe.2 h')]
    exact ⟨rfl, rfl⟩
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, h, he, key x y h he⟩
  · have he' : q.1 = {y, x} := by rw [he, Finset.pair_comm]
    exact ⟨y, x, h, he', key y x h he'⟩

/-- Relabel a pair of lineages along an equality of lineage counts. -/
private def castPair {a b : ℕ} (e : a = b) (q : LineagePair a) : LineagePair b :=
  ⟨q.1.map (finCongr e).toEmbedding, by rw [card_map, q.2]⟩

private theorem castPair_val {a b : ℕ} (e : a = b) (q : LineagePair a) :
    (castPair e q).1.map Fin.valEmbedding = q.1.map Fin.valEmbedding := by
  subst e
  simp [castPair]

private theorem castPair_rfl {a : ℕ} (e : a = a) (q : LineagePair a) : castPair e q = q := by
  apply Subtype.ext
  simp [castPair]

private theorem castPair_castPair {a b c : ℕ} (e : a = b) (e' : b = c) (q : LineagePair a) :
    castPair e' (castPair e q) = castPair (e.trans e') q := by
  subst e e'
  simp only [castPair_rfl]

/-- The history of the lineages left after the first event. -/
private def tailH {L : ℕ} (h : RankedHistory (L + 2)) : RankedHistory (L + 1) :=
  fun i => castPair (by simp) (h (Fin.cast (by simp) i.succ))

/-- A first event followed by a history of the remaining lineages. -/
private def consH {L : ℕ} (q : LineagePair (L + 2)) (g : RankedHistory (L + 1)) :
    RankedHistory (L + 2) :=
  fun i => if hi : (i : ℕ) = 0 then castPair (by omega) q
    else castPair (by simp; omega) (g ⟨i - 1, by omega⟩)

private theorem history_congr {L : ℕ} (h : RankedHistory L) {i j : Fin (L - 1)} (hij : i = j)
    (e : L - i = L - j) : castPair e (h i) = h j := by
  subst hij
  exact castPair_rfl _ _

/-- A history of `L + 2` lineages is its first event and the history of the rest. -/
private def historyEquiv (L : ℕ) :
    RankedHistory (L + 2) ≃ LineagePair (L + 2) × RankedHistory (L + 1) where
  toFun h := (h ⟨0, by omega⟩, tailH h)
  invFun x := consH x.1 x.2
  left_inv h := by
    funext ⟨i, hi⟩
    rcases i with _ | i
    · simp only [consH, ↓reduceDIte]
      exact history_congr h rfl _
    · simp only [consH, Nat.add_one_ne_zero, ↓reduceDIte, tailH, castPair_castPair]
      refine history_congr h (j := ⟨i + 1, hi⟩) ?_ _
      ext
      simp
  right_inv x := by
    obtain ⟨q, g⟩ := x
    refine Prod.ext ?_ ?_
    · simp only [consH, ↓reduceDIte]
      exact castPair_rfl _ _
    · funext ⟨i, hi⟩
      simp only [tailH, consH, Fin.val_cast, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceDIte,
        castPair_castPair]
      refine history_congr g (i := ⟨i + 1 - 1, by omega⟩) (j := ⟨i, hi⟩) ?_ _
      ext
      simp

/-- The first event of a history, as positions `a < b` of the merged lineages. -/
private def firstMerge {L : ℕ} (h : RankedHistory (L + 2)) {n : ℕ} (bs : List (Finset (Fin n))) :
    List (Finset (Fin n)) :=
  mergeBlocks bs (((h ⟨0, by omega⟩).1.map Fin.valEmbedding).min.getD 0)
    (((h ⟨0, by omega⟩).1.map Fin.valEmbedding).max.getD 0)

private theorem mergeAlong_zero {n m : ℕ} (bs : List (Finset (Fin n))) (h : RankedHistory m) :
    mergeAlong bs h 0 = bs := by
  simp [mergeAlong]

private theorem mergeAlong_succ {n L : ℕ} (bs : List (Finset (Fin n))) (h : RankedHistory (L + 2))
    (t : ℕ) : mergeAlong bs h (t + 1) = mergeAlong (firstMerge h bs) (tailH h) t := by
  unfold mergeAlong
  change ((List.finRange (L + 1)).take (t + 1)).foldl _ bs =
    ((List.finRange L).take t).foldl _ (firstMerge h bs)
  rw [List.finRange_succ, List.take_succ_cons, List.foldl_cons, ← List.map_take, List.foldl_map]
  congr 1
  funext bs' i
  simp only [tailH, castPair_val]
  rfl

private theorem integral_history_succ {L : ℕ} (f : RankedHistory (L + 2) → ℝ) :
    ∫ h, f h ∂randomJoining (L + 2) =
      (∑ q : LineagePair (L + 2), ∫ g, f (consH q g) ∂randomJoining (L + 1)) /
        ((L + 2).choose 2 : ℝ) := by
  simp only [integral_randomJoining, ← sum_div, div_div]
  have hcard := Fintype.card_congr (historyEquiv L)
  rw [Fintype.card_prod, card_lineagePair, card_rankedHistory, card_rankedHistory] at hcard
  have hcast := congrArg (fun m : ℕ => (m : ℝ)) hcard
  push_cast at hcast
  rw [hcast, mul_comm ((L + 2).choose 2 : ℝ)]
  congr 1
  calc
    _ = ∑ p : LineagePair (L + 2) × RankedHistory (L + 1), f (consH p.1 p.2) :=
      Fintype.sum_equiv (historyEquiv L) f _ fun h =>
        congrArg f ((historyEquiv L).left_inv h).symm
    _ = _ := Fintype.sum_prod_type _

private def mergeQ {n m : ℕ} (q : LineagePair m) (bs : List (Block n)) : List (Block n) :=
  mergeBlocks bs ((q.1.map Fin.valEmbedding).min.getD 0) ((q.1.map Fin.valEmbedding).max.getD 0)

private theorem firstMerge_cons {n L : ℕ} (q : LineagePair (L + 2)) (g : RankedHistory (L + 1))
    (bs : List (Block n)) : firstMerge (consH q g) bs = mergeQ q bs := by
  simp [firstMerge, mergeQ, consH, castPair_val]

private theorem tail_cons {L : ℕ} (q : LineagePair (L + 2)) (g : RankedHistory (L + 1)) :
    tailH (consH q g) = g :=
  congrArg Prod.snd ((historyEquiv L).right_inv (q, g))

private theorem cladesAlong_zero {n m : ℕ} (bs : List (Block n)) (h : RankedHistory m) :
    cladesAlong bs h 0 = bs.toFinset := by
  simp [cladesAlong, mergeAlong_zero]

private theorem subset_cladesAlong {n m : ℕ} (bs : List (Block n)) (h : RankedHistory m) (k : ℕ) :
    bs.toFinset ⊆ cladesAlong bs h k := by
  intro b hb
  apply mem_biUnion.mpr
  exact ⟨0, mem_range.mpr (Nat.zero_lt_succ k), by simpa [mergeAlong_zero] using hb⟩

private theorem cladesAlong_succ {n L : ℕ} (bs : List (Block n)) (h : RankedHistory (L + 2))
    (k : ℕ) : cladesAlong bs h (k + 1) =
      bs.toFinset ∪ cladesAlong (firstMerge h bs) (tailH h) k := by
  ext b
  simp only [cladesAlong, mem_biUnion, mem_range, mem_union]
  constructor
  · rintro ⟨_ | j, hj, hb⟩
    · exact .inl (by simpa [mergeAlong_zero] using hb)
    · exact .inr ⟨j, by omega, by simpa [mergeAlong_succ] using hb⟩
  · rintro (hb | ⟨j, hj, hb⟩)
    · exact ⟨0, by omega, by simpa [mergeAlong_zero] using hb⟩
    · exact ⟨j + 1, by omega, by simpa [mergeAlong_succ] using hb⟩

private def Represents {n : ℕ} (bs : List (Block n)) (s : State n) : Prop :=
  bs.Nodup ∧ bs.toFinset = blocks s

private theorem Represents.length_eq {n : ℕ} {bs : List (Block n)} {s : State n}
    (h : Represents bs s) : bs.length = #(blocks s) := by
  rw [← h.2, List.toFinset_card_of_nodup h.1]

private def BoundedBy {n : ℕ} (X : Block n) (s : State n) : Prop :=
  ∀ b ∈ seen s, b ⊆ X

private theorem mergeState_bounded {n : ℕ} {s : State n} {q : Clusters n}
    (hq : q ∈ (blocks s).powersetCard 2) {X : Block n} (hX : BoundedBy X s) :
    BoundedBy X (mergeState s q) := by
  intro b hb
  rw [mergeState_seen s hq, mem_insert] at hb
  rcases hb with rfl | hb
  · exact biUnion_subset.mpr (fun a ha => hX a (s.2.2.2 ((mem_powersetCard.mp hq).1 ha)))
  · exact hX b hb

private def blockAt {n m : ℕ} {bs : List (Block n)} {s : State n}
    (h : Represents bs s) (hm : bs.length = m) : Fin m ↪ Block n :=
  (finCongr hm.symm).toEmbedding.trans ⟨bs.get, h.1.injective_get⟩

private theorem mem_blocks_iff {n m : ℕ} {bs : List (Block n)} {s : State n}
    (h : Represents bs s) (hm : bs.length = m) {b : Block n} :
    b ∈ blocks s ↔ ∃ i, blockAt h hm i = b := by
  rw [← h.2, List.mem_toFinset]
  constructor
  · intro hb
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hb
    exact ⟨⟨i, by omega⟩, he⟩
  · rintro ⟨i, rfl⟩
    exact List.get_mem _ _

private theorem pairs_map_mem {n m : ℕ} {bs : List (Block n)} {s : State n}
    (h : Represents bs s) (hm : bs.length = m) (q : LineagePair m) :
    q.1.map (blockAt h hm) ∈ (blocks s).powersetCard 2 :=
  mem_powersetCard.mpr ⟨fun _ ha => by
    obtain ⟨i, _, hi⟩ := mem_map.mp ha
    exact (mem_blocks_iff h hm).mpr ⟨i, hi⟩,
    (card_map _).trans q.2⟩

private theorem sum_pairs {n m : ℕ} {bs : List (Block n)} {s : State n}
    (h : Represents bs s) (hm : bs.length = m) (f : Clusters n → ℝ) :
    (∑ q : LineagePair m, f (q.1.map (blockAt h hm))) =
      ∑ q ∈ (blocks s).powersetCard 2, f q := by
  classical
  refine sum_bij (fun q _ => q.1.map (blockAt h hm)) (fun q _ => pairs_map_mem h hm q)
    (fun q _ r _ he => Subtype.ext (map_injective _ he)) ?_ (fun _ _ => rfl)
  intro q hq
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hq
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
  obtain ⟨i, hi⟩ := (mem_blocks_iff h hm).mp (hs (mem_insert_self a {b}))
  obtain ⟨j, hj⟩ := (mem_blocks_iff h hm).mp (hs (mem_insert_of_mem (mem_singleton_self b)))
  have hij : i ≠ j := fun e => hab (hi.symm.trans (e ▸ hj))
  exact ⟨⟨{i, j}, card_pair hij⟩, mem_univ _, by simp [hi, hj]⟩

private theorem mergeQ_rep {n m : ℕ} {bs : List (Block n)} {s : State n}
    (h : Represents bs s) (hm : bs.length = m) (q : LineagePair m) :
    Represents (mergeQ q bs) (mergeState s (q.1.map (blockAt h hm))) := by
  obtain ⟨i, j, hij, he, hmin, hmax⟩ := pair_min_max q
  have hlt : (i : ℕ) < j := hij
  have hj : (j : ℕ) < bs.length := by rw [hm]; exact j.isLt
  obtain ⟨R, hR, hM⟩ := mergeBlocks_perm (bs := bs) hlt hj
  let a := bs[(i : ℕ)]
  let b := bs[(j : ℕ)]
  let Q := q.1.map (blockAt h hm)
  have hQ : Q = {a, b} := by simp [Q, he, blockAt, a, b, List.get_eq_getElem]
  have hq := pairs_map_mem h hm q
  have hU : merged Q = a ∪ b := by rw [hQ, merged_pair]
  have hN := hR.nodup_iff.mp h.1
  have ha : a ∉ R := fun ha => (List.nodup_cons.mp hN).1 (List.mem_cons_of_mem _ ha)
  have hb := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hR' : R.toFinset = blocks s \ Q := by
    rw [← h.2, List.toFinset_eq_of_perm _ _ hR, hQ]
    ext x
    simp only [mem_sdiff, List.mem_toFinset, List.mem_cons, mem_insert, mem_singleton]
    constructor
    · intro hx
      refine ⟨Or.inr (Or.inr hx), ?_⟩
      rintro (rfl | rfl)
      · exact ha hx
      · exact hb hx
    · tauto
  have hM' : (mergeQ q bs).Perm ((a ∪ b) :: R) := by
    simpa only [mergeQ, hmin, hmax] using hM
  refine ⟨hM'.nodup_iff.mpr (List.nodup_cons.mpr ⟨?_, (List.nodup_cons.mp
    (List.nodup_cons.mp hN).2).2⟩), ?_⟩
  · intro hmem
    apply merged_not_mem s hq
    rw [hU, ← hR', List.mem_toFinset]
    exact hmem
  · rw [mergeState_blocks s hq, List.toFinset_eq_of_perm _ _ hM', ← hR', hU, List.toFinset_cons]

private theorem mergeQ_seen {n m : ℕ} {bs : List (Block n)} {s : State n}
    (h : Represents bs s) (hm : bs.length = m) (q : LineagePair m) :
    seen (mergeState s (q.1.map (blockAt h hm))) = seen s ∪ (mergeQ q bs).toFinset := by
  have hq := pairs_map_mem h hm q
  rw [(mergeQ_rep h hm q).2, mergeState_blocks s hq, mergeState_seen s hq]
  ext a
  simp only [mem_insert, mem_union, mem_sdiff]
  exact ⟨fun h => h.elim (fun h => Or.inr (Or.inl h)) Or.inl,
    fun h => h.elim Or.inr (fun h => h.elim Or.inl (fun h => Or.inr (s.2.2.2 h.1)))⟩

private theorem jump_history {n m : ℕ} (bs : List (Block n)) (s : State n)
    (hbs : Represents bs s) (hm : bs.length = m) {X : Block n} (hX : BoundedBy X s)
    {k : ℕ} (hk : k < m) (K : ℕ → List (Block n) → Clusters n → ℝ) (f : State n → ℝ)
    (hf : ∀ l u, Represents l u → BoundedBy X u → 1 ≤ l.length → K l.length l (seen u) = f u) :
    (∫ h, K (m - k) (mergeAlong bs h k) (seen s ∪ cladesAlong bs h k) ∂randomJoining m) =
      (jump ^ k) f s := by
  induction k generalizing m bs s with
  | zero =>
    simp only [Nat.sub_zero, mergeAlong_zero, cladesAlong_zero,
      union_eq_left.mpr (hbs.2 ▸ s.2.2.2 : bs.toFinset ⊆ seen s), integral_const,
      probReal_univ, one_smul, pow_zero, one_apply_eq_self]
    exact hm ▸ hf bs s hbs hX (by omega)
  | succ k ih =>
    obtain ⟨L, rfl⟩ : ∃ L, m = L + 2 := ⟨m - 2, by omega⟩
    have hs : #(blocks s) = L + 2 := hbs.length_eq.symm.trans hm
    rw [integral_history_succ, pow_succ', mul_apply_eq_comp, jump_apply _ _ (by omega), hs]
    congr 1
    conv_rhs => rw [← sum_pairs hbs hm]
    apply Fintype.sum_congr
    intro q
    let u := mergeState s (q.1.map (blockAt hbs hm))
    have hu := mergeQ_rep hbs hm q
    have hq := pairs_map_mem hbs hm q
    have hlen : (mergeQ q bs).length = L + 1 := by
      rw [hu.length_eq, mergeState_card s hq, hs]
      omega
    have he (g : RankedHistory (L + 1)) :
        seen s ∪ cladesAlong bs (consH q g) (k + 1) =
          seen u ∪ cladesAlong (mergeQ q bs) g k := by
      rw [cladesAlong_succ, firstMerge_cons, tail_cons,
        ← union_assoc, union_eq_left.mpr (hbs.2 ▸ s.2.2.2 : bs.toFinset ⊆ seen s),
        mergeQ_seen hbs hm q, union_assoc, union_eq_right.mpr (subset_cladesAlong _ _ _)]
    simp only [he, mergeAlong_succ, firstMerge_cons, tail_cons,
      show L + 2 - (k + 1) = L + 1 - k by omega]
    exact ih _ u hu hlen (mergeState_bounded hq hX) (by omega)

private theorem branchStep_evolve {n : ℕ} (t : ℝ) (bs : List (Block n)) (s : State n)
    (hbs : Represents bs s) {m : ℕ} (hm : bs.length = m) (hm0 : 1 ≤ m)
    {X : Block n} (hX : BoundedBy X s) (K : ℕ → List (Block n) → Clusters n → ℝ) (f : State n → ℝ)
    (hf : ∀ l u, Represents l u → BoundedBy X u → 1 ≤ l.length → K l.length l (seen u) = f u) :
    branchStep t m bs (seen s) K = evolve t f s := by
  have hcount : #(blocks s) = m := hbs.length_eq.symm.trans hm
  rw [branchStep, evolve_count s (by omega), hcount]
  refine sum_congr rfl fun j hj => congrArg (tavareProb m j t * ·) ?_
  have hj' := mem_Icc.mp hj
  simpa only [show m - (m - j) = j by omega] using
    jump_history bs s hbs hm hX (k := m - j) (by omega) K f hf

/-! ### Completing the coalescent in the root population -/

private theorem evolve_fixed {n : ℕ} (t : ℝ) (f : State n → ℝ) (hf : generator f = 0) :
    evolve t f = f := by
  let L : (Unit → ℝ) →ₗ[ℝ] State n → ℝ :=
    { toFun := fun g => g () • f
      map_add' := fun _ _ => add_smul _ _ _
      map_smul' := fun c g => by
        change (c * g ()) • f = c • g () • f
        exact (smul_smul _ _ _).symm }
  have he := exp_intertwine L 0 (LinearMap.toMatrix' generator) (fun g => by
    simp [L, hf, LinearMap.toMatrix'_mulVec]) t (fun _ => 1)
  simpa [L, evolve, NormedSpace.exp_zero] using he.symm

private theorem evolve_absorbing {n : ℕ} (t : ℝ) (f : State n → ℝ) (s : State n)
    (hs : #(blocks s) < 2) : evolve t f s = f s := by
  let L : (State n → ℝ) →ₗ[ℝ] Unit → ℝ :=
    { toFun := fun g _ => g s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he := congrFun (exp_intertwine L (LinearMap.toMatrix' generator) 0 (fun g => by
    funext u
    simp [L, LinearMap.toMatrix'_mulVec, generator_eq_jump, Nat.choose_eq_zero_of_lt hs])
    t f) ()
  simpa [L, evolve, NormedSpace.exp_zero] using he

private def root {n : ℕ} (f : State n → ℝ) (s : State n) : ℝ :=
  (jump ^ (#(blocks s) - 1)) f s

private theorem root_absorbing {n : ℕ} (f : State n → ℝ) (s : State n) (hs : #(blocks s) < 2) :
    root f s = f s := by
  simp [root, show #(blocks s) - 1 = 0 by omega]

private theorem jump_root {n : ℕ} (f : State n → ℝ) : jump (root f) = root f := by
  funext s
  by_cases hs : #(blocks s) < 2
  · simp only [jump, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_left hs]
  · have he : #(blocks s) - 1 = (#(blocks s) - 2) + 1 := by omega
    rw [jump_apply _ _ (by omega), root, he, pow_succ', mul_apply_eq_comp,
      jump_apply _ _ (by omega)]
    congr 1
    apply sum_congr rfl
    intro q hq
    simp only [root, mergeState_card s hq, show #(blocks s) - 1 - 1 = #(blocks s) - 2 by omega]

private theorem generator_root {n : ℕ} (f : State n → ℝ) : generator (root f) = 0 := by
  funext s
  simp [generator_eq_jump, jump_root]

private theorem jump_pow_fixed {n : ℕ} {f : State n → ℝ} (hf : generator f = 0) (k : ℕ) :
    (jump ^ k) f = f := by
  have hj : jump f = f := by
    funext s
    by_cases hs : #(blocks s) < 2
    · simp only [jump, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_left hs]
    · have hpos : (0 : ℝ) < ((#(blocks s)).choose 2 : ℕ) := by
        exact_mod_cast Nat.choose_pos (by omega : 2 ≤ #(blocks s))
      have he := congrFun hf s
      rw [generator_eq_jump] at he
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hpos.ne')
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, mul_apply_eq_comp, hj, ih]

private theorem root_restrict {n : ℕ} (Y : Block n) (f : State n → ℝ) :
    root (f ∘ restrictState Y) = root f ∘ restrictState Y := by
  have hg : generator (root f ∘ restrictState Y) = 0 := by
    rw [generator_restrict, generator_root]
    rfl
  funext s
  by_cases hs : #(blocks s) = 0
  · have hle : #(blocks (restrictState Y s)) ≤ #(blocks s) := card_restrict_le Y (blocks s)
    rw [root_absorbing _ s (by omega)]
    exact (root_absorbing f (restrictState Y s) (by omega)).symm
  · have hk : #(blocks s) - 1 < #(blocks s) := by omega
    change (jump ^ (#(blocks s) - 1)) (f ∘ restrictState Y) s = _
    calc
      _ = (jump ^ (#(blocks s) - 1)) (root f ∘ restrictState Y) s := by
        apply jump_pow_congr hk
        intro u hu
        have hle : #(blocks (restrictState Y u)) ≤ #(blocks u) :=
          card_restrict_le Y (blocks u)
        exact (root_absorbing f _ (by omega)).symm
      _ = _ := congrFun (jump_pow_fixed hg _) s

/-! ### Assembling branch populations -/

private def emptyState (n : ℕ) : State n :=
  ⟨(∅, ∅), by simp⟩

private def leafState {n : ℕ} (i : Fin n) : State n :=
  ⟨({{i}}, {{i}}), by simp⟩

@[simp] private theorem empty_blocks (n : ℕ) : blocks (emptyState n) = ∅ := rfl

@[simp] private theorem empty_seen (n : ℕ) : seen (emptyState n) = ∅ := rfl

@[simp] private theorem leaf_blocks {n : ℕ} (i : Fin n) : blocks (leafState i) = {{i}} := rfl

@[simp] private theorem leaf_seen {n : ℕ} (i : Fin n) : seen (leafState i) = {{i}} := rfl

private theorem restrict_empty {n : ℕ} (Y : Block n) :
    restrictState Y (emptyState n) = emptyState n := by
  apply state_ext <;> simp [restrictClusters]

private theorem restrict_leaf {n : ℕ} (Y : Block n) (i : Fin n) :
    restrictState Y (leafState i) = if i ∈ Y then leafState i else emptyState n := by
  by_cases hi : i ∈ Y
  · rw [ite_eq_left hi]
    have h : ({i} : Block n) ∩ Y = {i} := inter_eq_left.mpr (singleton_subset_iff.mpr hi)
    apply state_ext <;> simp [restrictClusters, h]
  · rw [ite_eq_right hi]
    have h : ({i} : Block n) ∩ Y = ∅ := by simp [hi]
    apply state_ext <;> simp [restrictClusters, h]

private def Separate {n : ℕ} (s u : State n) : Prop :=
  ∀ a ∈ blocks s, ∀ b ∈ blocks u, Disjoint a b

private theorem separate_of_bounded {n : ℕ} {s u : State n} {X Z : Block n}
    (hs : BoundedBy X s) (hu : BoundedBy Z u) (hXZ : Disjoint X Z) : Separate s u :=
  fun a ha b hb => hXZ.mono (hs a (s.2.2.2 ha)) (hu b (u.2.2.2 hb))

private theorem separate_restrict {n : ℕ} (Y : Block n) {s u : State n} (h : Separate s u) :
    Separate (restrictState Y s) (restrictState Y u) := by
  intro a ha b hb
  obtain ⟨_, A, hA, rfl⟩ := mem_restrict.mp ha
  obtain ⟨_, B, hB, rfl⟩ := mem_restrict.mp hb
  exact (h A hA B hB).mono inter_subset_left inter_subset_left

/-- Combine the lineage pools of two daughter populations. -/
private def combine {n : ℕ} (s u : State n) : State n := by
  classical
  by_cases h : Separate s u
  · refine ⟨(blocks s ∪ blocks u, seen s ∪ seen u), ?_⟩
    refine ⟨fun ha => (mem_union.mp ha).elim s.2.1 u.2.1, ?_, ?_⟩
    · intro a ha b hb hab
      rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · exact s.2.2.1 ha hb hab
      · exact h a ha b hb
      · exact (h b hb a ha).symm
      · exact u.2.2.1 ha hb hab
    · exact union_subset_union s.2.2.2 u.2.2.2
  · exact emptyState n

private theorem combine_blocks {n : ℕ} {s u : State n} (h : Separate s u) :
    blocks (combine s u) = blocks s ∪ blocks u := by simp [combine, h]

private theorem combine_seen {n : ℕ} {s u : State n} (h : Separate s u) :
    seen (combine s u) = seen s ∪ seen u := by simp [combine, h]

private theorem combine_bounded {n : ℕ} {s u : State n} {X Z : Block n}
    (hs : BoundedBy X s) (hu : BoundedBy Z u) (h : Separate s u) :
    BoundedBy (X ∪ Z) (combine s u) := by
  intro a ha
  rw [combine_seen h, mem_union] at ha
  exact ha.elim (fun ha => (hs a ha).trans subset_union_left)
    (fun ha => (hu a ha).trans subset_union_right)

private theorem combine_rep {n : ℕ} {s u : State n} {bs cs : List (Block n)}
    (hs : Represents bs s) (hu : Represents cs u) (h : Separate s u) :
    Represents (bs ++ cs) (combine s u) := by
  refine ⟨List.nodup_append'.mpr ⟨hs.1, hu.1, ?_⟩, ?_⟩
  · rw [List.disjoint_iff_ne]
    intro a ha b hb he
    subst b
    have ha' : a ∈ blocks s := hs.2 ▸ List.mem_toFinset.mpr ha
    have hb' : a ∈ blocks u := hu.2 ▸ List.mem_toFinset.mpr hb
    have he : a = ∅ := disjoint_self.mp (h a ha' a hb')
    exact s.2.1 (he ▸ ha')
  · rw [combine_blocks h, List.toFinset_append, hs.2, hu.2]

private theorem combine_empty_left {n : ℕ} (s : State n) : combine (emptyState n) s = s := by
  have h : Separate (emptyState n) s := by simp [Separate]
  exact state_ext (by simp [combine_blocks h]) (by simp [combine_seen h])

private theorem combine_empty_right {n : ℕ} (s : State n) : combine s (emptyState n) = s := by
  have h : Separate s (emptyState n) := by simp [Separate]
  exact state_ext (by simp [combine_blocks h]) (by simp [combine_seen h])

private theorem combine_restrict {n : ℕ} (Y : Block n) {s u : State n} (h : Separate s u) :
    restrictState Y (combine s u) = combine (restrictState Y s) (restrictState Y u) := by
  have hr := separate_restrict Y h
  apply state_ext
  · rw [combine_blocks hr]
    change restrictClusters Y (blocks (combine s u)) = _
    rw [combine_blocks h, restrict_union, restrictState_blocks, restrictState_blocks]
  · rw [combine_seen hr]
    change restrictClusters Y (seen (combine s u)) = _
    rw [combine_seen h, restrict_union, restrictState_seen, restrictState_seen]

private theorem mem_leaves {n : ℕ} (T : SpeciesTree n) (x : Fin n) :
    x ∈ T.shape.leaves ↔ x ∈ T.taxa := by
  induction T with
  | leaf i => simp [SpeciesTree.shape, SpeciesTree.taxa,
      MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves]
  | node l r t ihl ihr =>
    simp [SpeciesTree.shape, SpeciesTree.taxa,
      MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves, ihl, ihr]

private theorem nodup_node {n : ℕ} {l r : SpeciesTree n} {t : ℝ}
    (h : (SpeciesTree.node l r t).shape.leaves.Nodup) :
    l.shape.leaves.Nodup ∧ r.shape.leaves.Nodup ∧ Disjoint l.taxa r.taxa := by
  have ⟨hl, hr, hd⟩ := Multiset.nodup_add.mp h
  refine ⟨hl, hr, Finset.disjoint_left.mpr ?_⟩
  intro x hxL hxR
  exact Multiset.disjoint_left.mp hd ((mem_leaves l x).mpr hxL) ((mem_leaves r x).mpr hxR)

private theorem shape_addRootLength {n : ℕ} (t : ℝ) (T : SpeciesTree n) :
    (addRootLength t T).shape = T.shape := by
  cases T <;> rfl

private theorem restrict_leaves_le {n : ℕ} (Y : Block n) (T : SpeciesTree n) {U : SpeciesTree n}
    (h : restrictTree Y T = some U) : U.shape.leaves ≤ T.shape.leaves := by
  induction T generalizing U with
  | leaf i =>
    by_cases hi : i ∈ Y
    · simp only [restrictTree, ite_eq_left hi, Option.some.injEq] at h
      subst U
      exact le_rfl
    · simp [restrictTree, hi] at h
  | node l r t ihl ihr =>
    simp only [restrictTree] at h
    cases hL : restrictTree Y l with
    | none =>
      cases hR : restrictTree Y r with
      | none => simp [hL, hR] at h
      | some r' =>
        simp only [hL, hR, Option.some.injEq] at h
        subst U
        rw [shape_addRootLength]
        exact (ihr hR).trans (Multiset.le_add_left _ _)
    | some l' =>
      cases hR : restrictTree Y r with
      | none =>
        simp only [hL, hR, Option.some.injEq] at h
        subst U
        rw [shape_addRootLength]
        exact (ihl hL).trans (Multiset.le_add_right _ _)
      | some r' =>
        simp only [hL, hR, Option.some.injEq] at h
        subst U
        exact add_le_add (ihl hL) (ihr hR)

private theorem jump_pow_bounded_congr {n : ℕ} {s : State n} {X : Block n}
    (hX : BoundedBy X s) {k : ℕ} (hk : k < #(blocks s)) {f g : State n → ℝ}
    (h : ∀ u, BoundedBy X u → 1 ≤ #(blocks u) → f u = g u) :
    (jump ^ k) f s = (jump ^ k) g s := by
  induction k generalizing s with
  | zero => simpa using h s hX (by omega)
  | succ k ih =>
    have hs : 2 ≤ #(blocks s) := by omega
    simp only [pow_succ', mul_apply_eq_comp, jump_apply _ _ hs]
    congr 1
    refine sum_congr rfl fun q hq => ih (mergeState_bounded hq hX) ?_
    rw [mergeState_card s hq]
    omega

private theorem evolve_bounded_congr {n : ℕ} (t : ℝ) {s : State n} {X : Block n}
    (hX : BoundedBy X s) (hs : 1 ≤ #(blocks s)) {f g : State n → ℝ}
    (h : ∀ u, BoundedBy X u → 1 ≤ #(blocks u) → f u = g u) : evolve t f s = evolve t g s := by
  rw [evolve_count s hs, evolve_count s hs]
  refine sum_congr rfl fun j hj => congrArg (tavareProb #(blocks s) j t * ·) ?_
  have hj' := mem_Icc.mp hj
  exact jump_pow_bounded_congr hX (by omega) h

private theorem leaf_rep {n : ℕ} (i : Fin n) : Represents [{i}] (leafState i) := by
  simp [Represents]

private theorem leaf_bounded {n : ℕ} (i : Fin n) : BoundedBy {i} (leafState i) := by
  simp [BoundedBy]

private theorem combine_pos {n : ℕ} {s u : State n} (h : Separate s u)
    (hs : 1 ≤ #(blocks s)) : 1 ≤ #(blocks (combine s u)) := by
  rw [combine_blocks h]
  exact hs.trans (card_le_card subset_union_left)

private def popLaw {n : ℕ} : SpeciesTree n → (State n → ℝ) → ℝ
  | .leaf i, f => f (leafState i)
  | .node l r t, f => popLaw l fun s => popLaw r fun u => evolve t f (combine s u)

private theorem popLaw_congr {n : ℕ} (T : SpeciesTree n) (hT : T.shape.leaves.Nodup)
    (f g : State n → ℝ)
    (h : ∀ s, BoundedBy T.taxa s → 1 ≤ #(blocks s) → f s = g s) :
    popLaw T f = popLaw T g := by
  induction T generalizing f g with
  | leaf i => exact h _ (leaf_bounded i) (by simp)
  | node l r t ihl ihr =>
    have ⟨hl, hr, hd⟩ := nodup_node hT
    simp only [popLaw]
    apply ihl hl
    intro s hs hm
    apply ihr hr
    intro u hu _
    have hc := separate_of_bounded hs hu hd
    exact evolve_bounded_congr t (combine_bounded hs hu hc) (combine_pos hc hm) h

private theorem exitLaw_popLaw {n : ℕ} (T : SpeciesTree n) (hT : T.shape.leaves.Nodup)
    (K : ℕ → List (Block n) → Clusters n → ℝ) (f : State n → ℝ)
    (h : ∀ bs s, Represents bs s → BoundedBy T.taxa s → 1 ≤ bs.length →
      K bs.length bs (seen s) = f s) : exitLaw T K = popLaw T f := by
  induction T generalizing K f with
  | leaf i => exact h _ _ (leaf_rep i) (leaf_bounded i) (by simp)
  | node l r t ihl ihr =>
    have ⟨hl, hr, hd⟩ := nodup_node hT
    simp only [exitLaw, popLaw]
    apply ihl hl
    intro bs s hbs hs hlen
    apply ihr hr
    intro cs u hcs hu hlen'
    have hc := separate_of_bounded hs hu hd
    have hpos : 1 ≤ bs.length + cs.length := by omega
    rw [← combine_seen hc]
    exact branchStep_evolve t (bs ++ cs) (combine s u) (combine_rep hbs hcs hc)
      List.length_append hpos (combine_bounded hs hu hc) K f h

private theorem popLaw_addRootLength {n : ℕ} (t : ℝ) (T : SpeciesTree n) (f : State n → ℝ) :
    popLaw (addRootLength t T) f = popLaw T (evolve t f) := by
  cases T with
  | leaf i => exact (evolve_absorbing t f (leafState i) (by simp)).symm
  | node l r u => simp only [addRootLength, popLaw, evolve_add]

private def optionLaw {n : ℕ} (T : Option (SpeciesTree n)) (f : State n → ℝ) : ℝ :=
  T.elim (f (emptyState n)) (fun U => popLaw U f)

private theorem popLaw_restrict {n : ℕ} (Y : Block n) (T : SpeciesTree n)
    (hT : T.shape.leaves.Nodup) (f : State n → ℝ) :
    popLaw T (f ∘ restrictState Y) = optionLaw (restrictTree Y T) f := by
  induction T generalizing f with
  | leaf i =>
    simp only [popLaw, Function.comp_apply, restrict_leaf, restrictTree]
    by_cases h : i ∈ Y <;> simp [h, optionLaw, popLaw]
  | node l r t ihl ihr =>
    have ⟨hl, hr, hd⟩ := nodup_node hT
    let F : State n → State n → ℝ := fun s u => evolve t f (combine s u)
    have H : popLaw (.node l r t) (f ∘ restrictState Y) =
        popLaw l (fun s => popLaw r (fun u => F (restrictState Y s) (restrictState Y u))) := by
      simp only [popLaw]
      apply popLaw_congr l hl
      intro s hs _
      apply popLaw_congr r hr
      intro u hu _
      rw [evolve_restrict]
      exact congrArg (evolve t f) (combine_restrict Y (separate_of_bounded hs hu hd))
    rw [H]
    have Hr (s : State n) : popLaw r (fun u => F (restrictState Y s) (restrictState Y u)) =
        optionLaw (restrictTree Y r) (F (restrictState Y s)) := ihr hr (F (restrictState Y s))
    simp only [Hr]
    have Hl := ihl hl (fun s => optionLaw (restrictTree Y r) (F s))
    change popLaw l (fun s => optionLaw (restrictTree Y r) (F (restrictState Y s))) = _ at Hl
    rw [Hl]
    cases hL : restrictTree Y l <;> cases hR : restrictTree Y r <;>
      simp [restrictTree, hL, hR, optionLaw, F, combine_empty_left, combine_empty_right,
        popLaw_addRootLength, popLaw, evolve_absorbing t f (emptyState n) (by simp)]

private theorem geneTreeProb_popLaw {n : ℕ} (T : SpeciesTree n) (hT : T.shape.leaves.Nodup)
    (E : Clusters n → Prop) [DecidablePred E] :
    geneTreeProb T E = popLaw T (root fun s => if E (seen s) then 1 else 0) := by
  cases T with
  | leaf i =>
    simp only [geneTreeProb, popLaw, root_absorbing _ (leafState i) (by simp), leaf_seen]
    by_cases hE : E {{i}} <;> simp [hE]
  | node l r t =>
    have ⟨hl, hr, hd⟩ := nodup_node hT
    simp only [geneTreeProb, popLaw, evolve_fixed t _ (generator_root _)]
    apply exitLaw_popLaw l hl
    intro bs s hbs hs hlen
    apply exitLaw_popLaw r hr
    intro cs u hcs hu hlen'
    have hc := separate_of_bounded hs hu hd
    let v := combine s u
    have hv := combine_rep hbs hcs hc
    have hm : (bs ++ cs).length = bs.length + cs.length := List.length_append
    have hcount := hv.length_eq
    have hj : bs.length + cs.length - 1 < bs.length + cs.length := by omega
    rw [← combine_seen hc]
    have ha := jump_history (bs ++ cs) v hv hm (combine_bounded hs hu hc) hj
      (fun _ _ G => if E G then 1 else 0) (fun w => if E (seen w) then 1 else 0)
      (fun _ _ _ _ _ => rfl)
    rw [root, ← hcount, hm]
    exact ha

end

/-- **Independent taxon deletion commutes with the multispecies coalescent** (Nute, Chou, Molloy
and Warnow 2018, Lemma 2). Let `T` be a model species tree on the taxa `Fin n` (`Admissible`:
each taxon labels exactly one leaf and every internal branch has positive length), and let `Y` be
a set of taxa such that `T` restricted to `Y` (`restrictTree`) is the species tree `T'`. Then for
every event `E` of gene trees, the probability under the multispecies coalescent on `T` that the
gene tree restricted to `Y` (`restrictClusters`) lies in `E` is the probability of `E` under the
multispecies coalescent on `T'`. -/
public theorem geneTreeProb_restrictClusters {n : ℕ} {T : SpeciesTree n}
    (hT : Admissible T) {Y : Finset (Fin n)} {T' : SpeciesTree n}
    (hY : restrictTree Y T = some T') (E : Finset (Finset (Fin n)) → Prop) [DecidablePred E] :
    geneTreeProb T (fun G => E (restrictClusters Y G)) = geneTreeProb T' E
    := by
  have hN : T.shape.leaves.Nodup := by
    rw [hT.1]
    exact Finset.nodup _
  have hN' := Multiset.nodup_of_le (restrict_leaves_le Y T hY) hN
  rw [geneTreeProb_popLaw T hN, geneTreeProb_popLaw T' hN']
  change popLaw T (root ((fun s => if E (seen s) then 1 else 0) ∘ restrictState Y)) = _
  rw [root_restrict, popLaw_restrict Y T hN, hY]
  rfl

end WantedExt.Biology.PopulationGenetics.TaxonDeletionWanted
