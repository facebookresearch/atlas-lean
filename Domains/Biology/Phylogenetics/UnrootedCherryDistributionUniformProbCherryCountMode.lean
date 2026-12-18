/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.CherryDistribution
import all MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount
import all Domains.Biology.ComputationalBiology.CherryDistribution
import Batteries.Tactic.OpenPrivate

@[expose] public section

/-!
# The mode of the PDA cherry law

Under the PDA model a random unrooted binary phylogenetic tree on `n` labeled taxa is uniform
over the `(2 n - 5)‼` isomorphism classes, and `uniformProb n (· = k)` is the probability that it
has `k` cherries. This file proves `uniformProb_cherryCount_mode` (Choi, Thompson and Wu,
Theorem 7): for `n > 8` these probabilities strictly increase for `2 ≤ k ≤ ⌈n/4⌉` and strictly
decrease for `⌈n/4⌉ ≤ k ≤ n/2`, so `⌈n/4⌉` is the unique mode.

## Proof

Seen from the leaf of the taxon `0`, the isomorphism classes are the binary hierarchies on the
other taxa (`quotEquivHierarchy`), and the cherries of a tree are the two-element clusters
together with the clusters missing a single taxon. Attaching a new leaf on an edge, that is
above a member of the hierarchy, is a bijection onto the hierarchies with one more taxon, and
it raises the number of cherries by zero or one. Counting the edges of each kind gives, for the
number `N(n, k)` of classes with `k` cherries and `n ≥ 4`,
`N(n + 1, k) = (n - 3 + 2 k) N(n, k) + (n - 2 k + 2) N(n, k - 1)`. By induction,
`N(n, k) · 4 ^ (k - 1) (n - 2 k)! k! (k - 2)! = n! (n - 4)!` for `2 ≤ k ≤ n / 2` and
`N(n, k) = 0` otherwise, so
`4 k (k - 2) N(n, k) = (n - 2 k + 2) (n - 2 k + 1) N(n, k - 1)` for `k ≥ 3`, and the mode follows
by comparing the two coefficients.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork distributions of random
rooted and unrooted phylogenetic trees", Theor. Popul. Biol. 132 (2020), 1-15,
https://doi.org/10.1016/j.tpb.2020.02.001; arXiv:2002.12643v1, Theorem 7.
-/

open private eq_union_or_subset_of_subset_union cluster_mem degree_label adj_unique_of_degree_one
  no_child_of_leaf two_children cluster_root label_ne_root cluster_label exists_root_nbr
  cluster_mono cluster_child_ne cluster_injective beyond_of_adj_succ beyond_of_child
  exists_child_toward ancestor_unique exists_label
  from MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount
open private cherry_iff_cluster classesWith_eq classCherryCount
  from Domains.Biology.ComputationalBiology.CherryDistribution

namespace WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open WantedExt.Biology.ComputationalBiology.CherryDistributionWanted
open scoped Nat

section Hierarchy

variable {α : Type} [DecidableEq α]

/-- The members of a binary hierarchy inside a member `C` number `2 |C| - 1`. -/
private theorem card_filter_subset {S : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) (C : Finset α) (hC : C ∈ H) :
    (H.filter (· ⊆ C)).card + 1 = 2 * C.card := by
  suffices h : ∀ m, ∀ C ∈ H, C.card = m → (H.filter (· ⊆ C)).card + 1 = 2 * C.card from
    h _ C hC rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro C hC hm
  have hne := (hH.2.1 C hC).1
  by_cases h1 : 1 < C.card
  · obtain ⟨D₁, h₁, D₂, h₂, hd, hu⟩ := hH.2.2.2.2 C hC h1
    have hne₁ := (hH.2.1 D₁ h₁).1
    have hne₂ := (hH.2.1 D₂ h₂).1
    have hp₁ := hne₁.card_pos
    have hp₂ := hne₂.card_pos
    have hc : C.card = D₁.card + D₂.card := by rw [← hu, Finset.card_union_of_disjoint hd]
    have e1 := ih _ (by omega) D₁ h₁ rfl
    have e2 := ih _ (by omega) D₂ h₂ rfl
    have heq : H.filter (· ⊆ C) = insert C (H.filter (· ⊆ D₁) ∪ H.filter (· ⊆ D₂)) := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨hX, hXC⟩
        rw [← hu] at hXC
        rcases eq_union_or_subset_of_subset_union hH hX h₁ h₂ hd hXC with h | h | h
        · exact Or.inl (h.trans hu)
        · exact Or.inr (Or.inl ⟨hX, h⟩)
        · exact Or.inr (Or.inr ⟨hX, h⟩)
      · rintro (h | ⟨hX, h⟩ | ⟨hX, h⟩)
        · rw [h]; exact ⟨hC, subset_rfl⟩
        · exact ⟨hX, h.trans (hu ▸ Finset.subset_union_left)⟩
        · exact ⟨hX, h.trans (hu ▸ Finset.subset_union_right)⟩
    have hCnot : C ∉ H.filter (· ⊆ D₁) ∪ H.filter (· ⊆ D₂) := by
      simp only [Finset.mem_union, Finset.mem_filter]
      rintro (⟨-, h⟩ | ⟨-, h⟩)
      · have := Finset.card_le_card h; omega
      · have := Finset.card_le_card h; omega
    have hdisj : Disjoint (H.filter (· ⊆ D₁)) (H.filter (· ⊆ D₂)) := by
      rw [Finset.disjoint_left]
      intro X hX1 hX2
      simp only [Finset.mem_filter] at hX1 hX2
      obtain ⟨x, hx⟩ := (hH.2.1 X hX1.1).1
      exact Finset.disjoint_left.mp hd (hX1.2 hx) (hX2.2 hx)
    rw [heq, Finset.card_insert_of_notMem hCnot, Finset.card_union_of_disjoint hdisj]
    omega
  · have hc1 : C.card = 1 := by have := hne.card_pos; omega
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
    have : H.filter (· ⊆ {x}) = {{x}} := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hX, h⟩
        rcases Finset.subset_singleton_iff.mp h with h | h
        · exact absurd h (hH.2.1 X hX).1.ne_empty
        · exact h
      · rintro rfl
        exact ⟨hC, subset_rfl⟩
    rw [this]
    simp

/-- A binary hierarchy on `S` has `2 |S| - 1` members. -/
private theorem card_hierarchy {S : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) : H.card + 1 = 2 * S.card := by
  have h := card_filter_subset hH S hH.1
  rwa [Finset.filter_true_of_mem fun C hC => (hH.2.1 C hC).2] at h

/-- The members outside a member `C` number `2 |S| - 2 |C|`. -/
private theorem card_filter_not_subset {S : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) (C : Finset α) (hC : C ∈ H) :
    (H.filter (fun D => ¬ D ⊆ C)).card + 2 * C.card = 2 * S.card := by
  have h1 := card_filter_subset hH C hC
  have h2 := card_hierarchy hH
  have h3 := Finset.card_filter_add_card_filter_not (s := H) (· ⊆ C)
  omega

/-- The one-element members of a binary hierarchy on `S` are the singletons of `S`. -/
private theorem card_filter_card_one {S : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) : (H.filter (fun C => C.card = 1)).card = S.card := by
  have : H.filter (fun C => C.card = 1) = S.image (fun x => {x}) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hC, h1⟩
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨x, (hH.2.1 _ hC).2 (Finset.mem_singleton_self x), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hH.2.2.1 x hx, Finset.card_singleton x⟩
  rw [this, Finset.card_image_of_injective _ Finset.singleton_injective]

/-- The only member of a binary hierarchy on `S` with `|S|` elements is `S`. -/
private theorem filter_card_eq_card {S : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) : H.filter (fun C => C.card = S.card) = {S} := by
  ext C
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hC, h⟩
    exact Finset.eq_of_subset_of_card_le (hH.2.1 C hC).2 h.ge
  · rintro rfl
    exact ⟨hH.1, rfl⟩

/-! ### Inserting a new leaf above a member -/

/-- The image of a member `C` when the new leaf `y` is attached above the member `D`. -/
private def insF (y : α) (D C : Finset α) : Finset α := if D ⊆ C then insert y C else C

/-- The hierarchy obtained by attaching the new leaf `y` on the edge above the member `D`. -/
private def ins (y : α) (H : Finset (Finset α)) (D : Finset α) : Finset (Finset α) :=
  insert D (insert {y} (H.image (insF y D)))

private theorem mem_ins {y : α} {H : Finset (Finset α)} {D X : Finset α} :
    X ∈ ins y H D ↔ X = D ∨ X = {y} ∨ ∃ C ∈ H, insF y D C = X := by
  simp [ins]

private theorem insF_erase {y : α} {D C : Finset α} (hy : y ∉ C) :
    (insF y D C).erase y = C := by
  unfold insF
  split_ifs
  · exact Finset.erase_insert hy
  · exact Finset.erase_eq_of_notMem hy

private theorem card_insF {y : α} {D C : Finset α} (hy : y ∉ C) :
    (insF y D C).card = C.card + if D ⊆ C then 1 else 0 := by
  unfold insF
  split_ifs
  · exact Finset.card_insert_of_notMem hy
  · rfl

/-- Attaching a new leaf to a binary hierarchy gives a binary hierarchy. -/
private theorem ins_valid {S : Finset α} {H : Finset (Finset α)} {y : α} {D : Finset α}
    (hH : IsBinaryHierarchy S H) (hy : y ∉ S) (hD : D ∈ H) :
    IsBinaryHierarchy (insert y S) (ins y H D) := by
  have hH' := hH
  obtain ⟨hS, hsub, hsing, hlam, hsplit⟩ := hH'
  have hDne := (hsub D hD).1
  have hDS := (hsub D hD).2
  have hyC : ∀ C ∈ H, y ∉ C := fun C hC h => hy ((hsub C hC).2 h)
  have hyD : y ∉ D := hyC D hD
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_ins]
    exact Or.inr (Or.inr ⟨S, hS, by simp [insF, hDS]⟩)
  · intro X hX
    rcases mem_ins.mp hX with h | h | ⟨C, hC, h⟩
    · rw [h]; exact ⟨hDne, hDS.trans (Finset.subset_insert _ _)⟩
    · rw [h]; exact ⟨Finset.singleton_nonempty _, by simp⟩
    · rw [← h]
      unfold insF
      split_ifs
      · exact ⟨Finset.insert_nonempty _ _, Finset.insert_subset_insert _ (hsub C hC).2⟩
      · exact ⟨(hsub C hC).1, (hsub C hC).2.trans (Finset.subset_insert _ _)⟩
  · intro x hx
    rw [mem_ins]
    rcases Finset.mem_insert.mp hx with h | hx
    · exact Or.inr (Or.inl (by rw [h]))
    · by_cases h : D ⊆ {x}
      · left
        rcases Finset.subset_singleton_iff.mp h with h | h
        · exact absurd h hDne.ne_empty
        · exact h.symm
      · exact Or.inr (Or.inr ⟨{x}, hsing x hx, by simp [insF, h]⟩)
  · have hR : ∀ X Y : Finset α, (X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y) →
        (Y ⊆ X ∨ X ⊆ Y ∨ Disjoint Y X) := by
      intro X Y h
      rcases h with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h.symm)
    have hDy : Disjoint D {y} := Finset.disjoint_singleton_right.mpr hyD
    have hDf : ∀ C ∈ H, D ⊆ insF y D C ∨ insF y D C ⊆ D ∨ Disjoint D (insF y D C) := by
      intro C hC
      unfold insF
      split_ifs with h
      · exact Or.inl (h.trans (Finset.subset_insert _ _))
      · exact hlam D hD C hC
    have hyf : ∀ C ∈ H, {y} ⊆ insF y D C ∨ insF y D C ⊆ {y} ∨
        Disjoint {y} (insF y D C) := by
      intro C hC
      unfold insF
      split_ifs with h
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr (hyC C hC)))
    have hff : ∀ C ∈ H, ∀ C' ∈ H, insF y D C ⊆ insF y D C' ∨ insF y D C' ⊆ insF y D C ∨
        Disjoint (insF y D C) (insF y D C') := by
      intro C hC C' hC'
      unfold insF
      split_ifs with h h' h'
      · rcases hlam C hC C' hC' with h2 | h2 | h2
        · exact Or.inl (Finset.insert_subset_insert _ h2)
        · exact Or.inr (Or.inl (Finset.insert_subset_insert _ h2))
        · obtain ⟨x, hx⟩ := hDne
          exact absurd (h' hx) (Finset.disjoint_left.mp h2 (h hx))
      · rcases hlam C hC C' hC' with h2 | h2 | h2
        · exact absurd (h.trans h2) h'
        · exact Or.inr (Or.inl (h2.trans (Finset.subset_insert _ _)))
        · exact Or.inr (Or.inr (Finset.disjoint_insert_left.mpr ⟨hyC C' hC', h2⟩))
      · rcases hlam C hC C' hC' with h2 | h2 | h2
        · exact Or.inl (h2.trans (Finset.subset_insert _ _))
        · exact absurd (h'.trans h2) h
        · exact Or.inr (Or.inr (Finset.disjoint_insert_right.mpr ⟨hyC C hC, h2⟩))
      · exact hlam C hC C' hC'
    intro X hX Y hY
    rcases mem_ins.mp hX with hX | hX | ⟨C, hC, hX⟩ <;>
      rcases mem_ins.mp hY with hY | hY | ⟨C', hC', hY⟩
    · rw [hX, hY]; exact Or.inl subset_rfl
    · rw [hX, hY]; exact Or.inr (Or.inr hDy)
    · rw [hX, ← hY]; exact hDf C' hC'
    · rw [hX, hY]; exact Or.inr (Or.inr hDy.symm)
    · rw [hX, hY]; exact Or.inl subset_rfl
    · rw [hX, ← hY]; exact hyf C' hC'
    · rw [← hX, hY]; exact hR _ _ (hDf C hC)
    · rw [← hX, hY]; exact hR _ _ (hyf C hC)
    · rw [← hX, ← hY]; exact hff C hC C' hC'
  · have hnot : ∀ E ∈ H, ∀ F ∈ H, Disjoint E F → E ∪ F = D → ¬ D ⊆ E := by
      intro E _ F hF hEF hu hDE
      obtain ⟨z, hz⟩ := (hsub F hF).1
      exact Finset.disjoint_left.mp hEF (hDE (hu ▸ Finset.mem_union_right _ hz)) hz
    have hmemF : ∀ C ∈ H, ¬ D ⊆ C → C ∈ ins y H D := fun C hC h =>
      mem_ins.mpr (Or.inr (Or.inr ⟨C, hC, by simp [insF, h]⟩))
    intro X hX hcard
    rcases mem_ins.mp hX with hX | hX | ⟨C, hC, hX⟩
    · rw [hX] at hcard ⊢
      obtain ⟨D₁, h₁, D₂, h₂, hd, hu⟩ := hsplit D hD hcard
      have hu' : D₂ ∪ D₁ = D := by rw [Finset.union_comm]; exact hu
      exact ⟨D₁, hmemF D₁ h₁ (hnot D₁ h₁ D₂ h₂ hd hu), D₂,
        hmemF D₂ h₂ (hnot D₂ h₂ D₁ h₁ hd.symm hu'), hd, hu⟩
    · rw [hX] at hcard
      simp at hcard
    · rw [← hX] at hcard ⊢
      by_cases h : D ⊆ C
      · by_cases hCD : C = D
        · rw [hCD]
          refine ⟨D, mem_ins.mpr (Or.inl rfl), {y}, mem_ins.mpr (Or.inr (Or.inl rfl)),
            Finset.disjoint_singleton_right.mpr hyD, ?_⟩
          simp only [insF, subset_rfl, ↓reduceIte]
          rw [Finset.union_comm]
          exact (Finset.insert_eq y D).symm
        · have hss : D ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨h, Ne.symm hCD⟩
          have hlt := Finset.card_lt_card hss
          have hpos := hDne.card_pos
          obtain ⟨C₁, h₁, C₂, h₂, hd, hu⟩ := hsplit C hC (by omega)
          have hDu : D ⊆ C₁ ∪ C₂ := hu ▸ h
          rcases eq_union_or_subset_of_subset_union hH hD h₁ h₂ hd hDu with h3 | h3 | h3
          · exact absurd (h3.trans hu).symm hCD
          · have h4 : ¬ D ⊆ C₂ := fun h4 => by
              obtain ⟨x, hx⟩ := hDne
              exact Finset.disjoint_left.mp hd (h3 hx) (h4 hx)
            refine ⟨insF y D C₁, mem_ins.mpr (Or.inr (Or.inr ⟨C₁, h₁, rfl⟩)), C₂,
              hmemF C₂ h₂ h4, ?_, ?_⟩
            · simp only [insF, h3, ↓reduceIte]
              exact Finset.disjoint_insert_left.mpr ⟨hyC C₂ h₂, hd⟩
            · simp only [insF, h3, h, ↓reduceIte]
              rw [← hu, Finset.insert_union]
          · have h4 : ¬ D ⊆ C₁ := fun h4 => by
              obtain ⟨x, hx⟩ := hDne
              exact Finset.disjoint_left.mp hd (h4 hx) (h3 hx)
            refine ⟨C₁, hmemF C₁ h₁ h4, insF y D C₂,
              mem_ins.mpr (Or.inr (Or.inr ⟨C₂, h₂, rfl⟩)), ?_, ?_⟩
            · simp only [insF, h3, ↓reduceIte]
              exact Finset.disjoint_insert_right.mpr ⟨hyC C₁ h₁, hd⟩
            · simp only [insF, h3, h, ↓reduceIte]
              rw [← hu, Finset.union_insert]
      · simp only [insF, h, ↓reduceIte] at hcard ⊢
        obtain ⟨C₁, h₁, C₂, h₂, hd, hu⟩ := hsplit C hC hcard
        have h4 : ¬ D ⊆ C₁ := fun h4 => h (h4.trans (hu ▸ Finset.subset_union_left))
        have h5 : ¬ D ⊆ C₂ := fun h5 => h (h5.trans (hu ▸ Finset.subset_union_right))
        exact ⟨C₁, hmemF C₁ h₁ h4, C₂, hmemF C₂ h₂ h5, hd, hu⟩

/-- Removing the new leaf recovers the hierarchy. -/
private theorem contract_ins {S : Finset α} {H : Finset (Finset α)} {y : α} {D : Finset α}
    (hH : IsBinaryHierarchy S H) (hy : y ∉ S) (hD : D ∈ H) :
    ((ins y H D).image (·.erase y)).erase ∅ = H := by
  have hyC : ∀ C ∈ H, y ∉ C := fun C hC h => hy ((hH.2.1 C hC).2 h)
  ext X
  simp only [Finset.mem_erase, Finset.mem_image, mem_ins]
  constructor
  · rintro ⟨hX, Z, hZ, rfl⟩
    rcases hZ with rfl | rfl | ⟨C, hC, rfl⟩
    · rw [Finset.erase_eq_of_notMem (hyC Z hD)]; exact hD
    · simp at hX
    · rw [insF_erase (hyC C hC)]; exact hC
  · intro hX
    exact ⟨(hH.2.1 X hX).1.ne_empty, insF y D X, Or.inr (Or.inr ⟨X, hX, rfl⟩),
      insF_erase (hyC X hX)⟩

/-- The member above which the new leaf was attached is determined by the result. -/
private theorem subset_of_ins_eq {S : Finset α} {H H' : Finset (Finset α)} {y : α}
    {D D' : Finset α} (hH : IsBinaryHierarchy S H) (hH' : IsBinaryHierarchy S H')
    (hy : y ∉ S) (hD : D ∈ H) (hD' : D' ∈ H') (h : ins y H D = ins y H' D') : D' ⊆ D := by
  have hyC : ∀ C ∈ H', y ∉ C := fun C hC h => hy ((hH'.2.1 C hC).2 h)
  have hyD : y ∉ D := fun h => hy ((hH.2.1 D hD).2 h)
  have hmem : insert y D ∈ ins y H' D' := by
    rw [← h, mem_ins]
    exact Or.inr (Or.inr ⟨D, hD, by simp [insF]⟩)
  rcases mem_ins.mp hmem with h1 | h1 | ⟨C, hC, h1⟩
  · exact absurd (h1 ▸ Finset.mem_insert_self y D) (hyC D' hD')
  · obtain ⟨x, hx⟩ := (hH.2.1 D hD).1
    have : x ∈ ({y} : Finset α) := h1 ▸ Finset.mem_insert_of_mem hx
    rw [Finset.mem_singleton] at this
    exact absurd (this ▸ hx) hyD
  · unfold insF at h1
    split_ifs at h1 with h2
    · have h3 := congrArg (·.erase y) h1
      simp only [Finset.erase_insert (hyC C hC), Finset.erase_insert hyD] at h3
      exact h3 ▸ h2
    · exact absurd (h1 ▸ Finset.mem_insert_self y D) (hyC C hC)

/-! ### Cherries read off a hierarchy -/

/-- The cherry count read off the clusters `H` seen from a root leaf outside `S`: the
two-element members, plus the members missing a single element of `S` (that element and the
root leaf form a cherry). -/
private def cherryNum (S : Finset α) (H : Finset (Finset α)) : ℕ :=
  (H.filter (fun C => C.card = 2)).card + (H.filter (fun C => C.card + 1 = S.card)).card

/-- The members whose cherry is destroyed when a new leaf is attached above `D`. -/
private def lost (S : Finset α) (H : Finset (Finset α)) (D : Finset α) : Finset (Finset α) :=
  H.filter (fun C => (D ⊆ C ∧ C.card = 2) ∨ (¬ D ⊆ C ∧ C.card + 1 = S.card))

/-- The cherries gained, before losses, when a new leaf is attached above `D`. -/
private def gain (S D : Finset α) : ℕ :=
  (if D.card = 1 then 1 else 0) + (if D.card = 2 then 1 else 0) +
    if D.card = S.card then 1 else 0

private theorem card_filter_ins {S : Finset α} {H : Finset (Finset α)} {y : α}
    {D : Finset α} (hH : IsBinaryHierarchy S H) (hy : y ∉ S) (hD : D ∈ H)
    (p : Finset α → Prop) [DecidablePred p] :
    ((ins y H D).filter p).card = (if p D then 1 else 0) + (if p {y} then 1 else 0) +
      (H.filter (fun C => p (insF y D C))).card := by
  have hyC : ∀ C ∈ H, y ∉ C := fun C hC h => hy ((hH.2.1 C hC).2 h)
  have hinj : Set.InjOn (insF y D) H := fun C hC C' hC' h => by
    have h' := congrArg (·.erase y) h
    simp only [insF_erase (hyC C hC), insF_erase (hyC C' hC')] at h'
    exact h'
  have hy1 : {y} ∉ H.image (insF y D) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro C hC h
    have h' := congrArg (·.erase y) h
    simp only [insF_erase (hyC C hC), Finset.erase_singleton] at h'
    exact (hH.2.1 C hC).1.ne_empty h'
  have hD1 : D ∉ insert {y} (H.image (insF y D)) := by
    rw [Finset.mem_insert, Finset.mem_image]
    rintro (h | ⟨C, hC, h⟩)
    · exact hyC D hD (h ▸ Finset.mem_singleton_self y)
    · have hm : y ∈ insF y D C → False := fun hm => hyC D hD (h ▸ hm)
      unfold insF at hm
      split_ifs at hm with h2
      · exact hm (Finset.mem_insert_self y C)
      · simp only [insF, h2, ↓reduceIte] at h
        subst h
        exact h2 subset_rfl
  rw [ins, Finset.filter_insert, Finset.filter_insert, Finset.filter_image,
    ← Finset.card_image_of_injOn (s := H.filter (fun C => p (insF y D C)))
      (fun a ha b hb h => hinj (Finset.mem_of_mem_filter _ ha)
        (Finset.mem_of_mem_filter _ hb) h)]
  split_ifs with h1 h2 h2
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
    · ring
    · rw [← Finset.filter_image]
      exact fun h => hy1 (Finset.mem_of_mem_filter _ h)
    · rw [Finset.mem_insert, ← Finset.filter_image]
      rintro (h | h)
      · exact hD1 (Finset.mem_insert.mpr (Or.inl h))
      · exact hD1 (Finset.mem_insert_of_mem (Finset.mem_of_mem_filter _ h))
  · rw [Finset.card_insert_of_notMem]
    · ring
    · rw [← Finset.filter_image]
      exact fun h => hD1 (Finset.mem_insert_of_mem (Finset.mem_of_mem_filter _ h))
  · rw [Finset.card_insert_of_notMem]
    · ring
    · rw [← Finset.filter_image]
      exact fun h => hy1 (Finset.mem_of_mem_filter _ h)
  · ring

private theorem card_filter_sub_one {S : Finset α} {H : Finset (Finset α)} {D : Finset α}
    (hH : IsBinaryHierarchy S H) (hD : D ∈ H) :
    (H.filter (fun C => D ⊆ C ∧ C.card = 1)).card = if D.card = 1 then 1 else 0 := by
  have hpos := (hH.2.1 D hD).1.card_pos
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨D, ?_⟩
    ext C
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact (Finset.eq_of_subset_of_card_le h1 (by omega)).symm
    · rintro rfl
      exact ⟨hD, subset_rfl, h⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro C - ⟨h1, h2⟩
    have := Finset.card_le_card h1
    omega

/-- How the cherry count changes when a new leaf is attached above `D`. -/
private theorem cherryNum_ins {S : Finset α} {H : Finset (Finset α)} {y : α} {D : Finset α}
    (hH : IsBinaryHierarchy S H) (hy : y ∉ S) (hD : D ∈ H) (hm : 3 ≤ S.card) :
    cherryNum (insert y S) (ins y H D) + (lost S H D).card = cherryNum S H + gain S D := by
  have hyC : ∀ C ∈ H, y ∉ C := fun C hC h => hy ((hH.2.1 C hC).2 h)
  have hDS := (hH.2.1 D hD).2
  unfold cherryNum lost gain
  rw [card_filter_ins hH hy hD, card_filter_ins hH hy hD, Finset.card_insert_of_notMem hy,
    ← card_filter_sub_one hH hD]
  have e1 : (if ({y} : Finset α).card = 2 then 1 else 0) = 0 := by simp
  have e2 : (if ({y} : Finset α).card + 1 = S.card + 1 then 1 else 0) = 0 := by
    rw [Finset.card_singleton]
    split_ifs <;> omega
  have e3 : (if D.card + 1 = S.card + 1 then 1 else 0) = if D.card = S.card then 1 else 0 := by
    simp
  rw [e1, e2, e3]
  simp only [Finset.card_filter]
  have key : ∑ C ∈ H, ((if (insF y D C).card = 2 then 1 else 0) +
      (if (insF y D C).card + 1 = S.card + 1 then 1 else 0) +
      (if (D ⊆ C ∧ C.card = 2) ∨ (¬ D ⊆ C ∧ C.card + 1 = S.card) then 1 else 0)) =
      ∑ C ∈ H, ((if D ⊆ C ∧ C.card = 1 then 1 else 0) + (if C.card = 2 then 1 else 0) +
        (if C.card + 1 = S.card then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro C hC
    rw [card_insF (hyC C hC)]
    by_cases hDC : D ⊆ C
    · simp only [hDC, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
      split_ifs <;> omega
    · have h2 : C.card ≠ S.card := fun h => hDC (by
        rw [Finset.eq_of_subset_of_card_le (hH.2.1 C hC).2 h.ge]; exact hDS)
      simp only [hDC, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
      split_ifs <;> omega
  simp only [Finset.sum_add_distrib] at key
  omega

/-- Two members of the same size that meet are equal. -/
private theorem eq_of_card_eq_of_mem {S : Finset α} {H : Finset (Finset α)} {C C' : Finset α}
    (hH : IsBinaryHierarchy S H) (hC : C ∈ H) (hC' : C' ∈ H) (hcard : C.card = C'.card)
    (hmeet : ¬ Disjoint C C') : C = C' := by
  rcases hH.2.2.2.1 C hC C' hC' with h | h | h
  · exact Finset.eq_of_subset_of_card_le h hcard.ge
  · exact (Finset.eq_of_subset_of_card_le h hcard.le).symm
  · exact absurd h hmeet

/-- Two disjoint members have at most `|S|` elements together. -/
private theorem card_add_card_le {S : Finset α} {H : Finset (Finset α)} {C C' : Finset α}
    (hH : IsBinaryHierarchy S H) (hC : C ∈ H) (hC' : C' ∈ H) (h : Disjoint C C') :
    C.card + C'.card ≤ S.card := by
  rw [← Finset.card_union_of_disjoint h]
  exact Finset.card_le_card (Finset.union_subset (hH.2.1 C hC).2 (hH.2.1 C' hC').2)

private theorem not_lost_mixed {S : Finset α} {H : Finset (Finset α)} {D C C' : Finset α}
    (hH : IsBinaryHierarchy S H) (hC : C ∈ H) (hC' : C' ∈ H) (hm : 3 ≤ S.card)
    (h1 : D ⊆ C) (h2 : C.card = 2) (h3 : ¬ D ⊆ C') (h4 : C'.card + 1 = S.card) : False := by
  rcases hH.2.2.2.1 C hC C' hC' with h | h | h
  · exact h3 (h1.trans h)
  · have := Finset.card_le_card h
    exact h3 ((Finset.eq_of_subset_of_card_le h (by omega)) ▸ h1)
  · have := card_add_card_le hH hC hC' h
    omega

private theorem card_lost_le_one {S : Finset α} {H : Finset (Finset α)} {D : Finset α}
    (hH : IsBinaryHierarchy S H) (hD : D ∈ H) (hm : 3 ≤ S.card) : (lost S H D).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro C hC C' hC'
  simp only [lost, Finset.mem_filter] at hC hC'
  obtain ⟨hC, hc⟩ := hC
  obtain ⟨hC', hc'⟩ := hC'
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hc' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · obtain ⟨x, hx⟩ := (hH.2.1 D hD).1
    exact eq_of_card_eq_of_mem hH hC hC' (by omega)
      (Finset.not_disjoint_iff.mpr ⟨x, h1 hx, h3 hx⟩)
  · exact (not_lost_mixed hH hC hC' hm h1 h2 h3 h4).elim
  · exact (not_lost_mixed hH hC' hC hm h3 h4 h1 h2).elim
  · refine eq_of_card_eq_of_mem hH hC hC' (by omega) fun h => ?_
    have := card_add_card_le hH hC hC' h
    omega

private theorem lost_eq_empty {S : Finset α} {H : Finset (Finset α)} {D : Finset α}
    (hH : IsBinaryHierarchy S H) (hD : D ∈ H) (h1 : D.card ≠ 1) (h2 : D.card ≠ 2)
    (h3 : D.card ≠ S.card) : lost S H D = ∅ := by
  have hpos := (hH.2.1 D hD).1.card_pos
  have hDS := Finset.card_le_card (hH.2.1 D hD).2
  rw [lost, Finset.filter_eq_empty_iff]
  rintro C hC (⟨h4, h5⟩ | ⟨h4, h5⟩)
  · have := Finset.card_le_card h4
    omega
  · rcases hH.2.2.2.1 D hD C hC with h | h | h
    · exact h4 h
    · have := Finset.card_le_card h
      exact h4 ((Finset.eq_of_subset_of_card_le h (by omega)) ▸ subset_rfl)
    · have := card_add_card_le hH hD hC h
      omega

private theorem card_lost_le_gain {S : Finset α} {H : Finset (Finset α)} {D : Finset α}
    (hH : IsBinaryHierarchy S H) (hD : D ∈ H) (hm : 3 ≤ S.card) :
    (lost S H D).card ≤ gain S D := by
  by_cases h : D.card = 1 ∨ D.card = 2 ∨ D.card = S.card
  · have h1 := card_lost_le_one hH hD hm
    unfold gain
    rcases h with h | h | h <;> simp only [h, ↓reduceIte] <;> split_ifs <;> omega
  · push Not at h
    rw [lost_eq_empty hH hD h.1 h.2.1 h.2.2]
    exact Nat.zero_le _

omit [DecidableEq α] in
private theorem gain_le_one (S D : Finset α) (hm : 3 ≤ S.card) : gain S D ≤ 1 := by
  unfold gain
  split_ifs <;> omega

/-- Summed over the members, the losses count each two-element member three times and each
member missing one element twice. -/
private theorem sum_card_lost {S : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) :
    ∑ D ∈ H, (lost S H D).card = 3 * (H.filter (fun C => C.card = 2)).card +
      2 * (H.filter (fun C => C.card + 1 = S.card)).card := by
  simp only [lost, Finset.card_filter]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro C hC
  have hsplit : ∀ D, (if (D ⊆ C ∧ C.card = 2) ∨ (¬ D ⊆ C ∧ C.card + 1 = S.card) then 1 else 0) =
      (if C.card = 2 then (if D ⊆ C then 1 else 0) else 0) +
        (if C.card + 1 = S.card then (if ¬ D ⊆ C then 1 else 0) else 0) := by
    intro D
    by_cases h : D ⊆ C <;> by_cases h2 : C.card = 2 <;> by_cases h3 : C.card + 1 = S.card <;>
      simp [h, h2, h3]
  simp only [hsplit, Finset.sum_add_distrib]
  have h1 := card_filter_subset hH C hC
  have h2 := card_filter_not_subset hH C hC
  rw [Finset.card_filter] at h1 h2
  split_ifs with ha hb hb
  · simp only [mul_one]
    omega
  · simp only [mul_one, mul_zero, Finset.sum_const_zero]
    omega
  · simp only [mul_one, mul_zero, Finset.sum_const_zero]
    omega
  · simp

/-- Summed over the members, the gains count the singletons, the two-element members and `S`. -/
private theorem sum_gain {S : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) :
    ∑ D ∈ H, gain S D = S.card + (H.filter (fun C => C.card = 2)).card + 1 := by
  have h1 := card_filter_card_one hH
  have h2 := filter_card_eq_card hH
  have h3 : (H.filter (fun C => C.card = S.card)).card = 1 := by rw [h2]; rfl
  simp only [gain, Finset.sum_add_distrib]
  rw [Finset.card_filter] at h1 h3
  rw [Finset.card_filter]
  omega

/-! ### The recursion for the number of hierarchies with `k` cherries -/

/-- The binary hierarchies on `S`, as a finset. -/
private noncomputable def hiers (S : Finset α) : Finset (Finset (Finset α)) :=
  @Finset.filter _ (IsBinaryHierarchy S) (Classical.decPred _) S.powerset.powerset

private theorem mem_hiers {S : Finset α} {H : Finset (Finset α)} :
    H ∈ hiers S ↔ IsBinaryHierarchy S H := by
  classical
  unfold hiers
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨fun C hC => Finset.mem_powerset.mpr (h.2.1 C hC).2, h⟩⟩

private theorem card_hiers (S : Finset α) (hS : S.Nonempty) :
    (hiers S).card = (2 * S.card - 3)‼ := by
  rw [← nat_card_binaryHierarchy S hS]
  rw [← Nat.card_congr (Equiv.subtypeEquivRight fun H => (mem_hiers (S := S) (H := H))),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The number of binary hierarchies on `S` with cherry count `k`. -/
private noncomputable def numWith (S : Finset α) (k : ℕ) : ℕ :=
  ((hiers S).filter (fun H => cherryNum S H = k)).card

private theorem injOn_ins {S : Finset α} {y : α} (hy : y ∉ S) :
    Set.InjOn (fun p : (Σ _ : Finset (Finset α), Finset α) => ins y p.1 p.2)
      ((hiers S).sigma (fun H => H)) := by
  rintro ⟨H, D⟩ hp ⟨H', D'⟩ hq h
  rw [Finset.mem_coe, Finset.mem_sigma, mem_hiers] at hp hq
  replace hp : IsBinaryHierarchy S H ∧ D ∈ H := hp
  replace hq : IsBinaryHierarchy S H' ∧ D' ∈ H' := hq
  replace h : ins y H D = ins y H' D' := h
  have hHH : H = H' := by
    rw [← contract_ins hp.1 hy hp.2, ← contract_ins hq.1 hy hq.2, h]
  have h1 := subset_of_ins_eq hp.1 hq.1 hy hp.2 hq.2 h
  have h2 := subset_of_ins_eq hq.1 hp.1 hy hq.2 hp.2 h.symm
  have hDD : D = D' := Finset.Subset.antisymm h2 h1
  subst hHH hDD
  rfl

private theorem image_ins {S : Finset α} {y : α} (hy : y ∉ S) (hm : 2 ≤ S.card) :
    ((hiers S).sigma (fun H => H)).image (fun p => ins y p.1 p.2) = hiers (insert y S) := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  apply Finset.eq_of_subset_of_card_le
  · intro X hX
    obtain ⟨⟨H, D⟩, hp, rfl⟩ := Finset.mem_image.mp hX
    rw [Finset.mem_sigma, mem_hiers] at hp
    exact mem_hiers.mpr (ins_valid hp.1 hy hp.2)
  · rw [Finset.card_image_of_injOn (injOn_ins hy), Finset.card_sigma,
      card_hiers _ (Finset.insert_nonempty y S), Finset.card_insert_of_notMem hy,
      Finset.sum_congr rfl (g := fun _ => 2 * S.card - 1) (fun H hH => by
        have := card_hierarchy (mem_hiers.mp hH)
        omega),
      Finset.sum_const, smul_eq_mul, card_hiers S hS]
    have he : 2 * (S.card + 1) - 3 = (2 * S.card - 3) + 2 := by omega
    rw [he, Nat.doubleFactorial_add_two]
    have he' : 2 * S.card - 3 + 2 = 2 * S.card - 1 := by omega
    rw [he', mul_comm]

/-- Attaching a new leaf above each member of one hierarchy: how many results have `k`
cherries. -/
private theorem card_filter_cherryNum_ins {S : Finset α} {H : Finset (Finset α)} {y : α}
    (hH : IsBinaryHierarchy S H) (hy : y ∉ S) (hm : 3 ≤ S.card) (k : ℕ) :
    (H.filter (fun D => cherryNum (insert y S) (ins y H D) = k)).card =
      (if cherryNum S H = k then S.card - 2 + 2 * k else 0) +
        (if cherryNum S H + 1 = k then S.card + 3 - 2 * k else 0) := by
  have hδ1 : ∀ D ∈ H, gain S D - (lost S H D).card ≤ 1 :=
    fun D _ => (Nat.sub_le _ _).trans (gain_le_one S D hm)
  have hval : ∀ D ∈ H, cherryNum (insert y S) (ins y H D) =
      cherryNum S H + (gain S D - (lost S H D).card) := by
    intro D hD
    have h1 := cherryNum_ins hH hy hD hm
    have h2 := card_lost_le_gain hH hD hm
    omega
  have hsum : ∑ D ∈ H, (gain S D - (lost S H D).card) + 2 * cherryNum S H = S.card + 1 := by
    have h1 := sum_gain hH
    have h2 := sum_card_lost hH
    have h3 : ∑ D ∈ H, (gain S D - (lost S H D).card) + ∑ D ∈ H, (lost S H D).card =
        ∑ D ∈ H, gain S D := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun D hD => Nat.sub_add_cancel (card_lost_le_gain hH hD hm)
    have hc : cherryNum S H = (H.filter (fun C => C.card = 2)).card +
        (H.filter (fun C => C.card + 1 = S.card)).card := rfl
    omega
  have hcardH := card_hierarchy hH
  have hone : ∑ D ∈ H, (1 - (gain S D - (lost S H D).card)) +
      ∑ D ∈ H, (gain S D - (lost S H D).card) = H.card := by
    rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun D hD => Nat.sub_add_cancel (hδ1 D hD)
  have hpt : ∀ D ∈ H, (if cherryNum (insert y S) (ins y H D) = k then 1 else 0) =
      (if cherryNum S H = k then 1 - (gain S D - (lost S H D).card) else 0) +
        (if cherryNum S H + 1 = k then gain S D - (lost S H D).card else 0) := by
    intro D hD
    rw [hval D hD]
    have := hδ1 D hD
    split_ifs <;> omega
  rw [Finset.card_filter, Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  split_ifs with h1 h2 h2 <;> (try simp only [Finset.sum_const_zero]) <;> omega

/-- **The recursion** for the number of hierarchies with `k` cherries, under attaching a new
leaf: `N(S ∪ {y}, k) = (|S| - 2 + 2 k) N(S, k) + (|S| + 3 - 2 k) N(S, k - 1)`. -/
private theorem numWith_insert {S : Finset α} {y : α} (hy : y ∉ S) (hm : 3 ≤ S.card)
    (k : ℕ) :
    numWith (insert y S) k = (S.card - 2 + 2 * k) * numWith S k +
      (S.card + 3 - 2 * k) * ((hiers S).filter (fun H => cherryNum S H + 1 = k)).card := by
  unfold numWith
  rw [← image_ins hy (by omega), Finset.filter_image,
    Finset.card_image_of_injOn (fun a ha b hb h => injOn_ins hy (Finset.mem_of_mem_filter _ ha)
      (Finset.mem_of_mem_filter _ hb) h),
    Finset.card_filter, Finset.sum_sigma]
  simp only
  rw [Finset.sum_congr rfl (g := fun H => (if cherryNum S H = k then S.card - 2 + 2 * k else 0) +
      (if cherryNum S H + 1 = k then S.card + 3 - 2 * k else 0)) (fun H hH => by
    rw [← Finset.card_filter]
    exact card_filter_cherryNum_ins (mem_hiers.mp hH) hy hm k)]
  simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_eq_mul]
  ring

/-! ### The closed form -/

/-- On a set of three elements every hierarchy has two cherries. -/
private theorem cherryNum_of_card_three {S : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) (h3 : S.card = 3) : cherryNum S H = 2 := by
  have h1 := card_filter_card_one hH
  have h2 := filter_card_eq_card hH
  have hc := card_hierarchy hH
  have hsplit : H.card = (H.filter (fun C => C.card = 1)).card +
      (H.filter (fun C => C.card = 2)).card + (H.filter (fun C => C.card = S.card)).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C hC
    have := (hH.2.1 C hC).1.card_pos
    have := Finset.card_le_card (hH.2.1 C hC).2
    split_ifs <;> omega
  have he : H.filter (fun C => C.card + 1 = S.card) = H.filter (fun C => C.card = 2) :=
    Finset.filter_congr fun C _ => by omega
  rw [h2, Finset.card_singleton] at hsplit
  unfold cherryNum
  rw [he]
  omega

end Hierarchy

/-- The number `N k` of hierarchies with `k` cherries on a set of `m` elements, in closed form:
for `k = j + 2` and `m + 1 = 2 k + r`, `N k · 4 ^ (k - 1) r! k! (k - 2)! = (m + 1)! (m - 3)!`,
and `N k = 0` for the other `k`. -/
private def ClosedForm (m : ℕ) (N : ℕ → ℕ) : Prop :=
  (∀ j r, m + 1 = 2 * j + 4 + r →
    N (j + 2) * (4 ^ (j + 1) * r ! * (j + 2)! * j !) = (2 * j + 4 + r)! * (2 * j + r)!) ∧
  ∀ k, k < 2 ∨ m + 1 < 2 * k → N k = 0

/-- The closed form is preserved by the recursion. -/
private theorem closedForm_step (m : ℕ) (hm : 3 ≤ m) (N₀ N : ℕ → ℕ)
    (h0 : N 0 = (m - 2) * N₀ 0)
    (hs : ∀ j, N (j + 1) = (m + 2 * j) * N₀ (j + 1) + (m + 1 - 2 * j) * N₀ j)
    (ih : ClosedForm m N₀) : ClosedForm (m + 1) N := by
  obtain ⟨ihc, ihz⟩ := ih
  refine ⟨fun j r hjr => ?_, fun k hk => ?_⟩
  · rcases j with _ | i
    · obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
      obtain rfl : m = t + 3 := by omega
      have h : N₀ 2 * (4 ^ 1 * t ! * 2 ! * 0 !) = (t + 4)! * t ! := by
        have := ihc 0 t (by omega)
        rwa [show 2 * 0 + 4 + t = t + 4 by ring, show 2 * 0 + t = t by ring] at this
      have hN : N 2 = (t + 3 + 2 * 1) * N₀ 2 + (t + 3 + 1 - 2 * 1) * N₀ 1 := hs 1
      rw [ihz 1 (Or.inl (by norm_num)), mul_zero, add_zero] at hN
      have e1 : (2 * 0 + 4 + (t + 1))! = (t + 5) * (t + 4)! := by
        rw [show 2 * 0 + 4 + (t + 1) = (t + 4) + 1 by ring, Nat.factorial_succ]
      have e2 : (2 * 0 + (t + 1))! = (t + 1) * t ! := by
        rw [show 2 * 0 + (t + 1) = t + 1 by ring, Nat.factorial_succ]
      change N 2 * (4 ^ 1 * (t + 1)! * 2 ! * 0 !) = _
      rw [e1, e2, hN, Nat.factorial_succ t]
      linear_combination ((t + 5) * (t + 1)) * h
    · rcases r with _ | r
      · obtain rfl : m = 2 * i + 4 := by omega
        have h : N₀ (i + 2) * (4 ^ (i + 1) * 1 ! * (i + 2)! * i !) =
            (2 * i + 5)! * (2 * i + 1)! := by
          have := ihc i 1 (by omega)
          rwa [show 2 * i + 4 + 1 = 2 * i + 5 by ring] at this
        have hN : N (i + 3) = (2 * i + 4 + 2 * (i + 2)) * N₀ (i + 3) +
            (2 * i + 4 + 1 - 2 * (i + 2)) * N₀ (i + 2) := hs (i + 2)
        rw [ihz (i + 3) (Or.inr (by omega)), mul_zero, zero_add,
          show 2 * i + 4 + 1 - 2 * (i + 2) = 1 by omega, one_mul] at hN
        have e1 : (2 * (i + 1) + 4 + 0)! = (2 * i + 6) * (2 * i + 5)! := by
          rw [show 2 * (i + 1) + 4 + 0 = (2 * i + 5) + 1 by ring, Nat.factorial_succ]
        have e2 : (2 * (i + 1) + 0)! = (2 * i + 2) * (2 * i + 1)! := by
          rw [show 2 * (i + 1) + 0 = (2 * i + 1) + 1 by ring, Nat.factorial_succ]
        have e3 : (i + 3)! = (i + 3) * (i + 2)! := Nat.factorial_succ (i + 2)
        have e4 : (i + 1)! = (i + 1) * i ! := Nat.factorial_succ i
        change N (i + 3) * (4 ^ (i + 2) * 0 ! * (i + 3)! * (i + 1)!) = _
        rw [e1, e2, e3, e4, hN]
        linear_combination (4 * (i + 3) * (i + 1)) * h
      · obtain rfl : m = 2 * i + 5 + r := by omega
        have h1 : N₀ (i + 3) * (4 ^ (i + 2) * r ! * (i + 3)! * (i + 1)!) =
            (2 * i + 6 + r)! * (2 * i + 2 + r)! := by
          have := ihc (i + 1) r (by omega)
          rwa [show 2 * (i + 1) + 4 + r = 2 * i + 6 + r by ring,
            show 2 * (i + 1) + r = 2 * i + 2 + r by ring] at this
        have h2 : N₀ (i + 2) * (4 ^ (i + 1) * (r + 2)! * (i + 2)! * i !) =
            (2 * i + 6 + r)! * (2 * i + 2 + r)! := by
          have := ihc i (r + 2) (by omega)
          rwa [show 2 * i + 4 + (r + 2) = 2 * i + 6 + r by ring,
            show 2 * i + (r + 2) = 2 * i + 2 + r by ring] at this
        have hN : N (i + 3) = (2 * i + 5 + r + 2 * (i + 2)) * N₀ (i + 3) +
            (2 * i + 5 + r + 1 - 2 * (i + 2)) * N₀ (i + 2) := hs (i + 2)
        rw [show 2 * i + 5 + r + 1 - 2 * (i + 2) = r + 2 by omega] at hN
        have e1 : (2 * (i + 1) + 4 + (r + 1))! = (2 * i + 7 + r) * (2 * i + 6 + r)! := by
          rw [show 2 * (i + 1) + 4 + (r + 1) = (2 * i + 6 + r) + 1 by ring, Nat.factorial_succ]
          ring
        have e2 : (2 * (i + 1) + (r + 1))! = (2 * i + 3 + r) * (2 * i + 2 + r)! := by
          rw [show 2 * (i + 1) + (r + 1) = (2 * i + 2 + r) + 1 by ring, Nat.factorial_succ]
          ring
        have e3 : (i + 3)! = (i + 3) * (i + 2)! := Nat.factorial_succ (i + 2)
        have e4 : (i + 1)! = (i + 1) * i ! := Nat.factorial_succ i
        have e5 : (r + 1)! = (r + 1) * r ! := Nat.factorial_succ r
        have e6 : (r + 2)! = (r + 2) * ((r + 1) * r !) := by
          rw [Nat.factorial_succ (r + 1), Nat.factorial_succ r]
        rw [e3, e4] at h1
        rw [e6] at h2
        change N (i + 3) * (4 ^ (i + 2) * (r + 1)! * (i + 3)! * (i + 1)!) = _
        rw [e1, e2, e3, e4, e5, hN]
        linear_combination ((4 * i + 9 + r) * (r + 1)) * h1 + (4 * (i + 3) * (i + 1)) * h2
  · rcases k with _ | j
    · rw [h0, ihz 0 (Or.inl (by norm_num)), mul_zero]
    · rw [hs j, ihz (j + 1) (by omega), mul_zero, zero_add]
      rcases Nat.lt_or_ge (m + 1) (2 * j) with h | h
      · rw [ihz j (Or.inr h), mul_zero]
      · rcases hk with hk | hk
        · rw [ihz j (Or.inl (by omega)), mul_zero]
        · rw [show m + 1 - 2 * j = 0 by omega, zero_mul]

section Count

variable {α : Type} [DecidableEq α]

private theorem closedForm_base {S : Finset α} (hS : S.card = 3) : ClosedForm 3 (numWith S) := by
  have hall : ∀ H ∈ hiers S, cherryNum S H = 2 := fun H hH =>
    cherryNum_of_card_three (mem_hiers.mp hH) hS
  have hnum : ∀ k, numWith S k = if k = 2 then 3 else 0 := by
    intro k
    unfold numWith
    split_ifs with hk
    · rw [Finset.filter_true_of_mem fun H hH => (hall H hH).trans hk.symm,
        card_hiers S (Finset.card_pos.mp (by omega)), hS]
      rfl
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro H hH h
      exact hk (h ▸ hall H hH)
  refine ⟨fun j r hjr => ?_, fun k hk => ?_⟩
  · obtain rfl : j = 0 := by omega
    obtain rfl : r = 0 := by omega
    rw [hnum]
    decide
  · rw [hnum]
    split_ifs <;> omega

private theorem closedForm_numWith (m : ℕ) (hm : 3 ≤ m) :
    ∀ S : Finset α, S.card = m → ClosedForm m (numWith S) := by
  induction m, hm using Nat.le_induction with
  | base => exact fun S hS => closedForm_base hS
  | succ m hm ih =>
    intro S hS
    obtain ⟨y, hy⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have hc : (S.erase y).card = m := by rw [Finset.card_erase_of_mem hy]; omega
    have hyS : y ∉ S.erase y := Finset.notMem_erase y S
    rw [← Finset.insert_erase hy]
    refine closedForm_step m hm (numWith (S.erase y)) _ ?_ ?_ (ih _ hc)
    · rw [numWith_insert hyS (by omega) 0, hc]
      have : (hiers (S.erase y)).filter (fun H => cherryNum (S.erase y) H + 1 = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro H _
        omega
      rw [this, Finset.card_empty, mul_zero, add_zero, mul_zero, add_zero]
    · intro j
      rw [numWith_insert hyS (by omega) (j + 1), hc]
      have : (hiers (S.erase y)).filter (fun H => cherryNum (S.erase y) H + 1 = j + 1) =
          (hiers (S.erase y)).filter (fun H => cherryNum (S.erase y) H = j) :=
        Finset.filter_congr fun H _ => by omega
      rw [this, show m - 2 + 2 * (j + 1) = m + 2 * j by omega,
        show m + 3 - 2 * (j + 1) = m + 1 - 2 * j by omega]
      rfl

private theorem numWith_pos {S : Finset α} (hm : 3 ≤ S.card) {k : ℕ} (hk : 2 ≤ k)
    (hkm : 2 * k ≤ S.card + 1) : 0 < numWith S k := by
  obtain ⟨hc, -⟩ := closedForm_numWith S.card hm S rfl
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h := hc j (S.card + 1 - 2 * j - 4) (by omega)
  rcases Nat.eq_zero_or_pos (numWith S (j + 2)) with h0 | h0
  · rw [h0, zero_mul] at h
    exact absurd h.symm (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  · exact h0

/-- The ratio of consecutive counts: `4 k (k - 2) N k = (m + 3 - 2 k) (m + 2 - 2 k) N (k - 1)`. -/
private theorem numWith_ratio {S : Finset α} (hm : 3 ≤ S.card) (i r : ℕ)
    (hr : S.card + 1 = 2 * (i + 3) + r) :
    4 * (i + 3) * (i + 1) * numWith S (i + 3) = (r + 2) * (r + 1) * numWith S (i + 2) := by
  obtain ⟨hc, -⟩ := closedForm_numWith S.card hm S rfl
  have h1 : numWith S (i + 3) * (4 ^ (i + 2) * r ! * (i + 3)! * (i + 1)!) =
      (2 * i + 6 + r)! * (2 * i + 2 + r)! := by
    have := hc (i + 1) r (by omega)
    rwa [show 2 * (i + 1) + 4 + r = 2 * i + 6 + r by ring,
      show 2 * (i + 1) + r = 2 * i + 2 + r by ring] at this
  have h2 : numWith S (i + 2) * (4 ^ (i + 1) * (r + 2)! * (i + 2)! * i !) =
      (2 * i + 6 + r)! * (2 * i + 2 + r)! := by
    have := hc i (r + 2) (by omega)
    rwa [show 2 * i + 4 + (r + 2) = 2 * i + 6 + r by ring,
      show 2 * i + (r + 2) = 2 * i + 2 + r by ring] at this
  have e3 : (i + 3)! = (i + 3) * (i + 2)! := Nat.factorial_succ (i + 2)
  have e4 : (i + 1)! = (i + 1) * i ! := Nat.factorial_succ i
  have e6 : (r + 2)! = (r + 2) * ((r + 1) * r !) := by
    rw [Nat.factorial_succ (r + 1), Nat.factorial_succ r]
  rw [e3, e4] at h1
  rw [e6] at h2
  have hP : 0 < 4 ^ (i + 1) * r ! * (i + 2)! * i ! := by positivity
  apply Nat.eq_of_mul_eq_mul_right hP
  linear_combination h1 - h2

/-- **The mode at the level of counts**: for `n = |S| + 1 > 8` the counts increase up to
`⌈n / 4⌉` and decrease after it. -/
private theorem numWith_mode {S : Finset α} {n : ℕ} (hS : S.card + 1 = n) (hn : 8 < n) :
    (∀ k, 2 ≤ k → k ≤ (n + 3) / 4 → numWith S (k - 1) < numWith S k) ∧
      ∀ k, (n + 3) / 4 ≤ k → 2 * k ≤ n → numWith S (k + 1) < numWith S k := by
  have hm3 : 3 ≤ S.card := by omega
  have hz := (closedForm_numWith S.card hm3 S rfl).2
  refine ⟨fun k hk2 hk => ?_, fun k hk hkn => ?_⟩
  · rcases Nat.lt_or_ge k 3 with h3 | h3
    · obtain rfl : k = 2 := by omega
      rw [hz 1 (Or.inl (by norm_num))]
      exact numWith_pos hm3 le_rfl (by omega)
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 3 := ⟨k - 3, by omega⟩
      obtain ⟨r, hr⟩ : ∃ r, S.card + 1 = 2 * (i + 3) + r := ⟨S.card + 1 - 2 * (i + 3), by omega⟩
      have hrat := numWith_ratio hm3 i r hr
      have hpos := numWith_pos hm3 (k := i + 2) (by omega) (by omega)
      have hprod := Nat.mul_le_mul (show 2 * i + 5 ≤ r + 2 by omega)
        (show 2 * i + 4 ≤ r + 1 by omega)
      have hcoef : 4 * (i + 3) * (i + 1) < (r + 2) * (r + 1) := by nlinarith
      change numWith S (i + 2) < numWith S (i + 3)
      by_contra hle
      push Not at hle
      have h1 := Nat.mul_le_mul_left (4 * (i + 3) * (i + 1)) hle
      have h2 := Nat.mul_lt_mul_of_pos_right hcoef hpos
      linarith
  · rcases Nat.lt_or_ge n (2 * (k + 1)) with h1 | h1
    · rw [hz (k + 1) (Or.inr (by omega))]
      exact numWith_pos hm3 (by omega) (by omega)
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
      obtain ⟨r, hr⟩ : ∃ r, S.card + 1 = 2 * (i + 3) + r := ⟨S.card + 1 - 2 * (i + 3), by omega⟩
      have hrat := numWith_ratio hm3 i r hr
      have hpos := numWith_pos hm3 (k := i + 2) (by omega) (by omega)
      have hprod := Nat.mul_le_mul (show r + 2 ≤ 2 * i + 4 by omega)
        (show r + 1 ≤ 2 * i + 3 by omega)
      have hi : 1 ≤ i := by omega
      have hcoef : (r + 2) * (r + 1) < 4 * (i + 3) * (i + 1) := by nlinarith
      change numWith S (i + 3) < numWith S (i + 2)
      by_contra hle
      push Not at hle
      have h1 := Nat.mul_le_mul_left (4 * (i + 3) * (i + 1)) hle
      have h2 := Nat.mul_lt_mul_of_pos_right hcoef hpos
      linarith

end Count

/-! ### Cherries of a tree read off its clusters -/

section Tree

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The cluster of a vertex of degree three, seen from the root leaf, is the disjoint union of
the clusters of its two children. -/
private theorem cluster_eq_union (T : UnrootedBinaryTree X) (a : X) {v c₁ c₂ : T.V}
    (hv3 : T.G.degree v = 3) (hne : c₁ ≠ c₂) (ha₁ : T.G.Adj v c₁) (ha₂ : T.G.Adj v c₂)
    (hd₁ : T.G.dist (T.label a) c₁ = T.G.dist (T.label a) v + 1)
    (hd₂ : T.G.dist (T.label a) c₂ = T.G.dist (T.label a) v + 1)
    (hall : ∀ c, T.G.Adj v c → T.G.dist (T.label a) c = T.G.dist (T.label a) v + 1 →
      c = c₁ ∨ c = c₂) :
    Disjoint (cluster T a c₁) (cluster T a c₂) ∧
      cluster T a c₁ ∪ cluster T a c₂ = cluster T a v := by
  have hG := T.isTree
  constructor
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [cluster_mem] at hx₁ hx₂
    exact hne (ancestor_unique hG _ c₁ c₂ rfl hx₁.2 hx₂.2 (hd₁.trans hd₂.symm))
  · ext x
    rw [Finset.mem_union, cluster_mem, cluster_mem, cluster_mem]
    constructor
    · rintro (⟨hx, hb⟩ | ⟨hx, hb⟩)
      · exact ⟨hx, beyond_of_child hG.connected ha₁ hd₁ hb⟩
      · exact ⟨hx, beyond_of_child hG.connected ha₂ hd₂ hb⟩
    · rintro ⟨hx, hb⟩
      have hne' : v ≠ T.label x := by
        intro h
        have := degree_label T x
        rw [← h, hv3] at this
        omega
      obtain ⟨c, hc, hdc, hcb⟩ := exists_child_toward hG.connected hb hne'
      rcases hall c hc hdc with rfl | rfl
      · exact Or.inl ⟨hx, hcb⟩
      · exact Or.inr ⟨hx, hcb⟩

/-- The root leaf `a` and a leaf `x` form a cherry exactly when the other taxa but `x` form a
cluster. -/
private theorem cherry_root_iff (T : UnrootedBinaryTree X) (a x : X) (hxa : x ≠ a)
    (hn : 3 ≤ Fintype.card X) :
    (∃ v, T.G.Adj (T.label a : T.V) v ∧ T.G.Adj (T.label x : T.V) v) ↔
      (Finset.univ.erase a).erase x ∈ clusterSet T a := by
  have hG := T.isTree
  have hxn : (T.label x : T.V) ≠ T.label a := label_ne_root T hxa
  obtain ⟨r, hra, hr⟩ := exists_root_nbr T a
  have hrs : r ≠ T.label a := hra.ne.symm
  have hxS : x ∈ (Finset.univ.erase a : Finset X) :=
    Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩
  have hcardS : (Finset.univ.erase a : Finset X).card = Fintype.card X - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  constructor
  · rintro ⟨v, hav, hxv⟩
    have hvr : v = r := adj_unique_of_degree_one (degree_label T a) hav hra
    subst hvr
    have hv3 : T.G.degree v = 3 := T.degree_eq_three v (fun h =>
      hxn (adj_unique_of_degree_one h hxv.symm hav.symm))
    obtain ⟨c₁, c₂, hne, ha₁, ha₂, hd₁, hd₂, hall⟩ := two_children hG hv3 hrs
    have hdx : T.G.dist (T.label a) (T.label x) = T.G.dist (T.label a) v + 1 := by
      rcases hG.dist_eq_dist_add_one_of_adj (T.label a) hxv with h | h
      · exact h
      · exact False.elim (no_child_of_leaf hG (degree_label T x) hxn hxv h)
    have hsplit := cluster_eq_union T a hv3 hne ha₁ ha₂ hd₁ hd₂ hall
    rw [hr] at hsplit
    rcases hall _ hxv.symm hdx with h | h
    · rw [← h, cluster_label T hxa] at hsplit
      have : cluster T a c₂ = (Finset.univ.erase a).erase x := by
        rw [← hsplit.2, ← Finset.sdiff_singleton_eq_erase,
          Finset.union_sdiff_cancel_left hsplit.1]
      exact Finset.mem_image.mpr ⟨c₂, Finset.mem_univ _, this⟩
    · rw [← h, cluster_label T hxa] at hsplit
      have : cluster T a c₁ = (Finset.univ.erase a).erase x := by
        rw [← hsplit.2, ← Finset.sdiff_singleton_eq_erase,
          Finset.union_sdiff_cancel_right hsplit.1]
      exact Finset.mem_image.mpr ⟨c₁, Finset.mem_univ _, this⟩
  · intro hC
    obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hC
    have hxw : x ∉ cluster T a w := by
      rw [hw]
      exact Finset.notMem_erase x _
    have hsubS : ∀ u, cluster T a u ⊆ Finset.univ.erase a := by
      intro u y hy
      rw [cluster_mem] at hy
      exact Finset.mem_erase.mpr ⟨hy.1, Finset.mem_univ _⟩
    have hws : w ≠ T.label a := by
      intro h
      apply hxw
      rw [h, cluster_root]
      exact hxS
    obtain ⟨p, hp, hdp⟩ := SimpleGraph.exists_parent hG.connected hws
    have hdp' : T.G.dist (T.label a) w = T.G.dist (T.label a) p + 1 := by omega
    have hps : p ≠ T.label a := by
      intro h
      have hwr : w = r := adj_unique_of_degree_one (degree_label T a) (h ▸ hp.symm) hra
      apply hxw
      rw [hwr, hr]
      exact hxS
    have hwp := cluster_mono T a (beyond_of_adj_succ hp.symm hdp')
    have hwp' := cluster_child_ne T a hps hp.symm hdp'
    have hxp : x ∈ cluster T a p := by
      by_contra hx
      apply hwp'
      apply le_antisymm hwp
      intro y hy
      rw [hw]
      refine Finset.mem_erase.mpr ⟨?_, hsubS p hy⟩
      rintro rfl
      exact hx hy
    have hpS : cluster T a p = Finset.univ.erase a := by
      apply le_antisymm (hsubS p)
      intro y hy
      by_cases hyx : y = x
      · rw [hyx]; exact hxp
      · apply hwp
        rw [hw]
        exact Finset.mem_erase.mpr ⟨hyx, hy⟩
    have hpr : p = r := cluster_injective T a hps hrs (hpS.trans hr.symm)
    subst hpr
    have hv3 : T.G.degree p = 3 := T.degree_eq_three p (fun h => by
      obtain ⟨y, hy⟩ := exists_label T h
      have hya : y ≠ a := fun he => hps (by rw [← hy, he])
      have := cluster_label T hya
      rw [hy, hpS] at this
      have := congrArg Finset.card this
      rw [hcardS, Finset.card_singleton] at this
      omega)
    obtain ⟨c₁, c₂, hne, ha₁, ha₂, hd₁, hd₂, hall⟩ := two_children hG hv3 hps
    have hsplit := cluster_eq_union T a hv3 hne ha₁ ha₂ hd₁ hd₂ hall
    rw [hpS] at hsplit
    have hcs : ∀ c, T.G.dist (T.label a) c = T.G.dist (T.label a) p + 1 → c ≠ T.label a := by
      intro c hc he
      rw [he, SimpleGraph.dist_self] at hc
      omega
    rcases hall w hp.symm hdp' with h | h
    · rw [← h, hw] at hsplit
      have hc₂ : cluster T a c₂ = {x} := by
        have := Finset.union_sdiff_cancel_left hsplit.1
        rw [hsplit.2, Finset.sdiff_erase_self hxS] at this
        exact this.symm
      have : c₂ = T.label x :=
        cluster_injective T a (hcs c₂ hd₂) hxn (hc₂.trans (cluster_label T hxa).symm)
      exact ⟨p, hra, this ▸ ha₂.symm⟩
    · rw [← h, hw] at hsplit
      have hc₁ : cluster T a c₁ = {x} := by
        have := Finset.union_sdiff_cancel_right hsplit.1
        rw [hsplit.2, Finset.sdiff_erase_self hxS] at this
        exact this.symm
      have : c₁ = T.label x :=
        cluster_injective T a (hcs c₁ hd₁) hxn (hc₁.trans (cluster_label T hxa).symm)
      exact ⟨p, hra, this ▸ ha₁.symm⟩

/-- The cherry count of a tree is read off its clusters seen from any leaf. -/
private theorem cherryCount_eq_cherryNum (T : UnrootedBinaryTree X) (a : X)
    (hn : 4 ≤ Fintype.card X) :
    cherryCount T = cherryNum (Finset.univ.erase a) (clusterSet T a) := by
  classical
  have hH := isBinaryHierarchy_clusterSet T a
  have hcardS : (Finset.univ.erase a : Finset X).card = Fintype.card X - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  set P := (Finset.univ.powersetCard 2).filter
    (fun s : Finset X => ∃ v : T.V, ∀ x ∈ s, T.G.Adj (T.label x : T.V) v) with hP
  have h1 : cherryCount T = P.card := by
    unfold cherryCount
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun s => by simp [P, Finset.mem_powersetCard]
  have hpair : ∀ b c : X, (∃ v : T.V, ∀ x ∈ ({b, c} : Finset X), T.G.Adj (T.label x : T.V) v) ↔
      ∃ v, T.G.Adj (T.label b : T.V) v ∧ T.G.Adj (T.label c : T.V) v := by
    intro b c
    simp
  have hA : P.filter (fun s => a ∉ s) = (clusterSet T a).filter (fun C => C.card = 2) := by
    ext s
    simp only [hP, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨⟨hs, hcs⟩, has⟩
      obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp hs
      have hba : b ≠ a := fun h => has (by simp [h])
      have hca : c ≠ a := fun h => has (by simp [h])
      exact ⟨(cherry_iff_cluster T a b c hba hca hbc hn).mp ((hpair b c).mp hcs), hs⟩
    · rintro ⟨hC, hs⟩
      have has : a ∉ s := fun h => Finset.notMem_erase a _ ((hH.2.1 s hC).2 h)
      obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp hs
      have hba : b ≠ a := fun h => has (by simp [h])
      have hca : c ≠ a := fun h => has (by simp [h])
      exact ⟨⟨hs, (hpair b c).mpr ((cherry_iff_cluster T a b c hba hca hbc hn).mpr hC)⟩, has⟩
  set Q := (Finset.univ.erase a).filter (fun x => (Finset.univ.erase a).erase x ∈ clusterSet T a)
    with hQ
  have hB1 : P.filter (fun s => a ∈ s) = Q.image (fun x => {a, x}) := by
    ext s
    simp only [hP, hQ, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨hs, hcs⟩, has⟩
      have h1 : (s.erase a).card = 1 := by rw [Finset.card_erase_of_mem has, hs]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      have hxa : x ≠ a := fun h => Finset.notMem_erase a s (by rw [hx, h]; simp)
      have hs' : s = {a, x} := by rw [← Finset.insert_erase has, hx]
      subst hs'
      exact ⟨x, ⟨hxa, (cherry_root_iff T a x hxa (by omega)).mp ((hpair a x).mp hcs)⟩, rfl⟩
    · rintro ⟨x, ⟨hxa, hx⟩, rfl⟩
      exact ⟨⟨Finset.card_pair hxa.symm,
        (hpair a x).mpr ((cherry_root_iff T a x hxa (by omega)).mpr hx)⟩, by simp⟩
  have hB2 : (clusterSet T a).filter (fun C => C.card + 1 = (Finset.univ.erase a).card) =
      Q.image (fun x => (Finset.univ.erase a).erase x) := by
    ext C
    simp only [hQ, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hC, hc⟩
      have hCS := (hH.2.1 C hC).2
      have hd : ((Finset.univ.erase a) \ C).card = 1 := by
        rw [Finset.card_sdiff_of_subset hCS]
        omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hd
      have hxS : x ∈ (Finset.univ.erase a : Finset X) :=
        (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
      have hxC : x ∉ C := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
      have hCe : (Finset.univ.erase a).erase x = C := by
        ext y
        rw [Finset.mem_erase]
        constructor
        · rintro ⟨hyx, hyS⟩
          by_contra hyC
          have : y ∈ (Finset.univ.erase a) \ C := Finset.mem_sdiff.mpr ⟨hyS, hyC⟩
          rw [hx, Finset.mem_singleton] at this
          exact hyx this
        · intro hy
          exact ⟨fun h => hxC (h ▸ hy), hCS hy⟩
      exact ⟨x, ⟨hxS, hCe ▸ hC⟩, hCe⟩
    · rintro ⟨x, ⟨hxS, hx⟩, rfl⟩
      refine ⟨hx, ?_⟩
      rw [Finset.card_erase_of_mem hxS]
      have := Finset.card_pos.mpr ⟨x, hxS⟩
      omega
  have hinj1 : Set.InjOn (fun x => ({a, x} : Finset X)) Q := by
    intro x hx x' hx' h
    have hxa : x ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_filter _ hx)
    have : x ∈ ({a, x'} : Finset X) := by
      rw [← show ({a, x} : Finset X) = {a, x'} from h]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_left hxa
  have hinj2 : Set.InjOn (fun x => (Finset.univ.erase a).erase x) Q := by
    intro x hx x' hx' h
    have hxS : x ∈ (Finset.univ.erase a : Finset X) := Finset.mem_of_mem_filter _ hx
    by_contra hne
    have : x ∈ (Finset.univ.erase a).erase x' := Finset.mem_erase.mpr ⟨hne, hxS⟩
    rw [← show (Finset.univ.erase a).erase x = (Finset.univ.erase a).erase x' from h] at this
    exact Finset.notMem_erase x _ this
  have hsplitP := Finset.card_filter_add_card_filter_not (s := P) (fun s => a ∈ s)
  rw [h1, ← hsplitP, hA, hB1, Finset.card_image_of_injOn hinj1]
  unfold cherryNum
  rw [hB2, Finset.card_image_of_injOn hinj2]
  ring

end Tree

private theorem nat_card_classesWith (n : ℕ) (hn : 4 ≤ n) (k : ℕ) :
    Nat.card (classesWith n (· = k)) =
      numWith (Finset.univ.erase (⟨0, by omega⟩ : Fin n)) k := by
  classical
  set a : Fin n := ⟨0, by omega⟩
  set S : Finset (Fin n) := Finset.univ.erase a
  let e := quotEquivHierarchy a
  have hval : ∀ q, classCherryCount n q = cherryNum S (e q).1 := by
    intro q
    induction q using Quot.ind with
    | mk T => exact cherryCount_eq_cherryNum T a (by simpa using hn)
  rw [classesWith_eq]
  have e1 : {q // q ∈ {q : TreeClass n | classCherryCount n q = k}} ≃
      {H : {H // IsBinaryHierarchy S H} // cherryNum S H.1 = k} :=
    e.subtypeEquiv fun q => by simp [hval]
  have e2 : {H : {H // IsBinaryHierarchy S H} // cherryNum S H.1 = k} ≃
      {H // H ∈ (hiers S).filter (fun H => cherryNum S H = k)} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun H => IsBinaryHierarchy S H)
      (fun H => cherryNum S H = k)).trans
      (Equiv.subtypeEquivRight fun H => by rw [Finset.mem_filter, mem_hiers])
  change Nat.card {q // q ∈ {q : TreeClass n | classCherryCount n q = k}} = _
  rw [Nat.card_congr (e1.trans e2), Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

/-- **The mode of the PDA cherry law** (Choi, Thompson and Wu, Theorem 7).
For `n > 8` the uniform cherry probabilities increase up to `⌈n/4⌉` and
decrease after it, so `⌈n/4⌉` is the unique mode.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15; arXiv:2002.12643v1, Theorem 7. -/
public theorem uniformProb_cherryCount_mode (n : ℕ) (hn : 8 < n) :
    (∀ k, 2 ≤ k → k ≤ (n + 3) / 4 →
        uniformProb n (· = k - 1) < uniformProb n (· = k)) ∧
      ∀ k, (n + 3) / 4 ≤ k → 2 * k ≤ n →
        uniformProb n (· = k + 1) < uniformProb n (· = k)
    := by
  have hn4 : 4 ≤ n := by omega
  have hS : (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).card + 1 = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hprob : ∀ k, uniformProb n (· = k) =
      (numWith (Finset.univ.erase (⟨0, by omega⟩ : Fin n)) k : ℝ) / Nat.card (TreeClass n) := by
    intro k
    unfold uniformProb
    rw [nat_card_classesWith n hn4 k]
  have hpos : (0 : ℝ) < Nat.card (TreeClass n) := by
    change (0 : ℝ) < Nat.card (Quot (UnrootedBinaryTree.Iso (X := Fin n)))
    rw [nat_card_unrootedBinaryTree n (by omega)]
    exact_mod_cast Nat.doubleFactorial_pos _
  obtain ⟨h1, h2⟩ := numWith_mode hS hn
  refine ⟨fun k hk2 hk => ?_, fun k hk hkn => ?_⟩
  · rw [hprob, hprob]
    exact div_lt_div_of_pos_right (by exact_mod_cast h1 k hk2 hk) hpos
  · rw [hprob, hprob]
    exact div_lt_div_of_pos_right (by exact_mod_cast h2 k hk hkn) hpos

end WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted
