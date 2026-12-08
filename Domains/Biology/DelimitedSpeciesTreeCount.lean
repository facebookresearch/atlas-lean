/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Partition.Finpartition
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.SetTheory.Cardinal.Finite

/-! # Number of delimited species trees

A delimited species tree on a finite set of samples is a partition of the samples into
nonempty, unordered species blocks together with a rooted binary tree whose leaves are
labelled bijectively by those blocks
(`WantedExt.Biology.DelimitedSpeciesTreeCountWanted.DelimitedSpeciesTree`). On a nonempty
finite set of `n` labelled samples there are
`∑ k ∈ Finset.Icc 1 n, Nat.stirlingSecond n k * (2 * k - 3)‼` delimited species trees:
summing over the species count `k`, the partitions of the samples into `k` blocks are
counted by the Stirling numbers of the second kind (proved by induction on the samples,
both sides satisfying the Stirling recurrence), and the rooted binary trees on `k` blocks
by Schröder's `(2 * k - 3)‼` (`nat_card_rootedBinaryTree`), with `0‼ = 1` for one block.
Moreover the partitions into two species number `Nat.stirlingSecond n 2`, and
`Nat.stirlingSecond n 2 = 2 ^ (n - 1) - 1`
(`WantedExt.Biology.DelimitedSpeciesTreeCountWanted.nat_card_delimitedSpeciesTree`).

## Main results

* `WantedExt.Biology.DelimitedSpeciesTreeCountWanted.DelimitedSpeciesTree`: a partition of
  the samples into species blocks plus a rooted binary tree on those blocks.
* `WantedExt.Biology.DelimitedSpeciesTreeCountWanted.nat_card_delimitedSpeciesTree`:
  delimited species trees on `n ≥ 1` samples are counted by the Stirling sum above; the
  two-species partitions number `Nat.stirlingSecond n 2 = 2 ^ (n - 1) - 1`.

## References

* B. C. O'Meara, "New heuristic methods for joint species delimitation and species tree
  inference", Systematic Biology 59 (2010), 59–73,
  https://doi.org/10.1093/sysbio/syp077, section "Computational Complexity of the Problem",
  equation (2).
-/

@[expose] public section

namespace WantedExt.Biology.DelimitedSpeciesTreeCountWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped BigOperators Nat

/-- A partition of the samples into nonempty, unordered species blocks, together with a
rooted binary tree whose leaves are labelled bijectively by those blocks. -/
def DelimitedSpeciesTree {α : Type*} [DecidableEq α] (X : Finset α) : Type _ :=
  Σ P : Finpartition X, RootedBinaryTree P.parts

private theorem card_parts_pos {α : Type*} [DecidableEq α] {X : Finset α}
    (P : Finpartition X) (hX : X.Nonempty) : 0 < P.parts.card := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨t, ht, _⟩ := P.exists_mem hx
  exact Finset.card_pos.mpr ⟨t, ht⟩

private theorem parts_disjoint {α : Type*} [DecidableEq α] {X : Finset α}
    (P : Finpartition X) {u v : Finset α} (hu : u ∈ P.parts) (hv : v ∈ P.parts)
    (huv : u ≠ v) : Disjoint u v :=
  P.disjoint.disjoint_of_ne hu hv huv

private theorem part_erase_ne_empty {α : Type*} [DecidableEq α] {Y : Finset α} {a : α}
    (P : Finpartition (insert a Y)) (hmem : {a} ∉ P.parts) :
    (P.part a).erase a ≠ ∅ := by
  have ht_mem : P.part a ∈ P.parts :=
    P.part_mem.mpr (Finset.mem_insert_self a Y)
  have hat : a ∈ P.part a :=
    P.mem_part_self.mpr (Finset.mem_insert_self a Y)
  intro he
  apply hmem
  have hsub : P.part a ⊆ {a} := by
    intro x hx
    rw [Finset.mem_singleton]
    by_contra hne
    have hxe : x ∈ (P.part a).erase a := Finset.mem_erase.mpr ⟨hne, hx⟩
    rw [he] at hxe
    exact Finset.notMem_empty x hxe
  have ht_eq : P.part a = {a} := by
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hx
      simpa only [Finset.mem_singleton] using hsub hx
    · intro hx
      rw [hx]
      exact hat
  rw [← ht_eq]
  exact ht_mem

private theorem part_erase_notMem_erase {α : Type*} [DecidableEq α] {Y : Finset α} {a : α}
    (P : Finpartition (insert a Y)) (hmem : {a} ∉ P.parts) :
    (P.part a).erase a ∉ P.parts.erase (P.part a) := by
  have ht_mem : P.part a ∈ P.parts :=
    P.part_mem.mpr (Finset.mem_insert_self a Y)
  have hne := part_erase_ne_empty P hmem
  intro h
  rw [Finset.mem_erase] at h
  have hdisj : Disjoint ((P.part a).erase a) (P.part a) :=
    parts_disjoint P h.2 ht_mem h.1
  have hsub : (P.part a).erase a ⊆ P.part a := Finset.erase_subset _ _
  apply hne
  ext x
  simp only [Finset.notMem_empty, Finset.mem_erase, iff_false]
  intro hx
  exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mpr hx)
    (hsub (Finset.mem_erase.mpr hx))

private def eraseSingleton {α : Type*} [DecidableEq α] {Y : Finset α} {a : α}
    (ha : a ∉ Y) (P : Finpartition (insert a Y)) (hmem : {a} ∈ P.parts) :
    Finpartition Y :=
  Finpartition.ofExistsUnique (P.parts.erase {a})
    (fun p hp => by
      rw [Finset.mem_erase] at hp
      intro x hxp
      have hxS : x ∈ insert a Y := P.subset hp.2 hxp
      rw [Finset.mem_insert] at hxS
      rcases hxS with hxa | hxS
      · exfalso
        rw [hxa] at hxp
        apply hp.1
        exact P.eq_of_mem_parts hp.2 hmem hxp (Finset.mem_singleton_self a)
      · exact hxS)
    (fun y hy => by
      have hyS : y ∈ insert a Y := Finset.mem_insert_of_mem hy
      have hex := P.existsUnique_mem hyS
      obtain ⟨u, hu_mem, hu_y⟩ := hex.exists
      have hu_ne : u ≠ {a} := by
        rintro rfl
        rw [Finset.mem_singleton] at hu_y
        rw [hu_y] at hy
        exact ha hy
      refine existsUnique_of_exists_of_unique
        ⟨u, ⟨Finset.mem_erase.mpr ⟨hu_ne, hu_mem⟩, hu_y⟩⟩ ?_
      intro t1 t2 ht1 ht2
      exact hex.unique ⟨(Finset.mem_erase.mp ht1.1).2, ht1.2⟩
        ⟨(Finset.mem_erase.mp ht2.1).2, ht2.2⟩)
    (fun h => by
      rw [Finset.mem_erase] at h
      exact P.empty_notMem_parts h.2)

private theorem card_eraseSingleton {α : Type*} [DecidableEq α] {Y : Finset α} {a : α}
    {k : ℕ} (ha : a ∉ Y) (P : Finpartition (insert a Y)) (hmem : {a} ∈ P.parts)
    (hP : P.parts.card = k + 1) : (eraseSingleton ha P hmem).parts.card = k := by
  have hparts : (eraseSingleton ha P hmem).parts = P.parts.erase {a} := rfl
  rw [hparts, Finset.card_erase_of_mem hmem, hP, Nat.add_sub_cancel]

private theorem singleton_notMem {α : Type*} [DecidableEq α] {Y : Finset α} {a : α}
    (ha : a ∉ Y) (Q : Finpartition Y) : {a} ∉ Q.parts := by
  intro h
  exact ha (Q.subset h (Finset.mem_singleton_self a))

private def insertSingleton {α : Type*} [DecidableEq α] {Y : Finset α} {a : α}
    (ha : a ∉ Y) (Q : Finpartition Y) : Finpartition (insert a Y) :=
  Finpartition.ofExistsUnique (insert {a} Q.parts)
    (fun p hp => by
      rw [Finset.mem_insert] at hp
      rcases hp with rfl | hp
      · intro x hx
        rw [Finset.mem_singleton] at hx
        rw [hx]
        exact Finset.mem_insert_self a Y
      · intro x hx
        exact Finset.mem_insert_of_mem (Q.subset hp hx))
    (fun x hx => by
      rw [Finset.mem_insert] at hx
      rcases hx with hxa | hx
      · rw [hxa]
        refine existsUnique_of_exists_of_unique
          ⟨{a}, Finset.mem_insert_self _ _, Finset.mem_singleton_self a⟩ ?_
        intro t1 t2 ht1 ht2
        rw [Finset.mem_insert] at ht1 ht2
        rcases ht1.1 with rfl | ht1m
        · rcases ht2.1 with rfl | ht2m
          · rfl
          · exact absurd (Q.subset ht2m ht2.2) ha
        · exact absurd (Q.subset ht1m ht1.2) ha
      · have hex := Q.existsUnique_mem hx
        obtain ⟨u, hu_mem, hu_x⟩ := hex.exists
        refine existsUnique_of_exists_of_unique
          ⟨u, Finset.mem_insert_of_mem hu_mem, hu_x⟩ ?_
        intro t1 t2 ht1 ht2
        rw [Finset.mem_insert] at ht1 ht2
        rcases ht1.1 with rfl | ht1m
        · rcases ht2.1 with rfl | ht2m
          · rfl
          · exfalso
            have hxa : x = a := Finset.mem_singleton.mp ht1.2
            rw [hxa] at hx
            exact ha hx
        · rcases ht2.1 with rfl | ht2m
          · exfalso
            have hxa : x = a := Finset.mem_singleton.mp ht2.2
            rw [hxa] at hx
            exact ha hx
          · exact hex.unique ⟨ht1m, ht1.2⟩ ⟨ht2m, ht2.2⟩)
    (fun h => by
      rw [Finset.mem_insert] at h
      rcases h with h | h
      · exact Finset.singleton_ne_empty a h.symm
      · exact Q.empty_notMem_parts h)

private theorem card_insertSingleton {α : Type*} [DecidableEq α] {Y : Finset α} {a : α}
    {k : ℕ} (ha : a ∉ Y) (Q : Finpartition Y) (hQ : Q.parts.card = k) :
    (insertSingleton ha Q).parts.card = k + 1 := by
  have hparts : (insertSingleton ha Q).parts = insert {a} Q.parts := rfl
  rw [hparts, Finset.card_insert_of_notMem (singleton_notMem ha Q), hQ]

private theorem mem_insertSingleton {α : Type*} [DecidableEq α] {Y : Finset α} {a : α}
    (ha : a ∉ Y) (Q : Finpartition Y) : {a} ∈ (insertSingleton ha Q).parts := by
  have hparts : (insertSingleton ha Q).parts = insert {a} Q.parts := rfl
  rw [hparts]
  exact Finset.mem_insert_self _ _

private def singEquiv {α : Type*} [DecidableEq α] {Y : Finset α} {a : α} {k : ℕ}
    (ha : a ∉ Y) :
    {P : Finpartition (insert a Y) // P.parts.card = k + 1 ∧ {a} ∈ P.parts} ≃
      {Q : Finpartition Y // Q.parts.card = k} where
  toFun := fun P => ⟨eraseSingleton ha P.val P.property.2,
    card_eraseSingleton ha P.val P.property.2 P.property.1⟩
  invFun := fun Q => ⟨insertSingleton ha Q.val,
    card_insertSingleton ha Q.val Q.property, mem_insertSingleton ha Q.val⟩
  left_inv := fun P => by
    apply Subtype.ext
    apply Finpartition.ext
    change insert {a} (P.val.parts.erase {a}) = P.val.parts
    exact Finset.insert_erase P.property.2
  right_inv := fun Q => by
    apply Subtype.ext
    apply Finpartition.ext
    change (insert {a} Q.val.parts).erase {a} = Q.val.parts
    exact Finset.erase_insert (singleton_notMem ha Q.val)

private def detachPart {α : Type*} [DecidableEq α] {Y : Finset α} {a : α} (ha : a ∉ Y)
    (P : Finpartition (insert a Y)) (hmem : {a} ∉ P.parts) : Finpartition Y :=
  have ht_mem : P.part a ∈ P.parts := P.part_mem.mpr (Finset.mem_insert_self a Y)
  have hat : a ∈ P.part a := P.mem_part_self.mpr (Finset.mem_insert_self a Y)
  have hte_sub : (P.part a).erase a ⊆ Y := by
    intro x hx
    rw [Finset.mem_erase] at hx
    have hxS := P.subset ht_mem hx.2
    rw [Finset.mem_insert] at hxS
    rcases hxS with hxa | hxS
    · exact absurd hxa hx.1
    · exact hxS
  Finpartition.ofExistsUnique (insert ((P.part a).erase a) (P.parts.erase (P.part a)))
    (fun p hp => by
      rw [Finset.mem_insert] at hp
      rcases hp with rfl | hp
      · exact hte_sub
      · rw [Finset.mem_erase] at hp
        intro x hxp
        have hxS := P.subset hp.2 hxp
        rw [Finset.mem_insert] at hxS
        rcases hxS with hxa | hxS
        · exfalso
          rw [hxa] at hxp
          apply hp.1
          exact P.eq_of_mem_parts hp.2 ht_mem hxp hat
        · exact hxS)
    (fun y hy => by
      have hyS : y ∈ insert a Y := Finset.mem_insert_of_mem hy
      have hex := P.existsUnique_mem hyS
      obtain ⟨u, hu_mem, hu_y⟩ := hex.exists
      by_cases huv : u = P.part a
      · subst huv
        have hya : y ≠ a := by
          intro hya
          rw [hya] at hy
          exact ha hy
        have hyE : y ∈ (P.part a).erase a := Finset.mem_erase.mpr ⟨hya, hu_y⟩
        refine existsUnique_of_exists_of_unique
          ⟨(P.part a).erase a, Finset.mem_insert_self _ _, hyE⟩ ?_
        intro t1 t2 ht1 ht2
        rw [Finset.mem_insert] at ht1 ht2
        rcases ht1.1 with rfl | ht1m
        · rcases ht2.1 with rfl | ht2m
          · rfl
          · exfalso
            rw [Finset.mem_erase] at ht2m
            exact ht2m.1 (hex.unique ⟨ht2m.2, ht2.2⟩ ⟨hu_mem, hu_y⟩)
        · rw [Finset.mem_erase] at ht1m
          exfalso
          exact ht1m.1 (hex.unique ⟨ht1m.2, ht1.2⟩ ⟨hu_mem, hu_y⟩)
      · have huE : u ∈ P.parts.erase (P.part a) :=
          Finset.mem_erase.mpr ⟨huv, hu_mem⟩
        refine existsUnique_of_exists_of_unique
          ⟨u, Finset.mem_insert_of_mem huE, hu_y⟩ ?_
        intro t1 t2 ht1 ht2
        rw [Finset.mem_insert] at ht1 ht2
        rcases ht1.1 with rfl | ht1m
        · exfalso
          exact huv (hex.unique ⟨ht_mem, (Finset.mem_erase.mp ht1.2).2⟩
            ⟨hu_mem, hu_y⟩).symm
        · rcases ht2.1 with rfl | ht2m
          · exfalso
            exact huv (hex.unique ⟨ht_mem, (Finset.mem_erase.mp ht2.2).2⟩
              ⟨hu_mem, hu_y⟩).symm
          · rw [Finset.mem_erase] at ht1m ht2m
            exact hex.unique ⟨ht1m.2, ht1.2⟩ ⟨ht2m.2, ht2.2⟩)
    (fun h => by
      rw [Finset.mem_insert] at h
      rcases h with h | h
      · exact part_erase_ne_empty P hmem h.symm
      · rw [Finset.mem_erase] at h
        exact P.empty_notMem_parts h.2)

private theorem card_detachPart {α : Type*} [DecidableEq α] {Y : Finset α} {a : α}
    {k : ℕ} (ha : a ∉ Y) (P : Finpartition (insert a Y)) (hmem : {a} ∉ P.parts)
    (hP : P.parts.card = k + 1) : (detachPart ha P hmem).parts.card = k + 1 := by
  have hparts : (detachPart ha P hmem).parts
      = insert ((P.part a).erase a) (P.parts.erase (P.part a)) := rfl
  have ht_mem : P.part a ∈ P.parts := P.part_mem.mpr (Finset.mem_insert_self a Y)
  rw [hparts, Finset.card_insert_of_notMem (part_erase_notMem_erase P hmem),
    Finset.card_erase_of_mem ht_mem, hP]
  omega

private theorem insertBlock_notMem_erase {α : Type*} [DecidableEq α] {Y : Finset α}
    {a : α} (Q : Finpartition Y) (B : Finset α) (hB : B ∈ Q.parts) :
    insert a B ∉ Q.parts.erase B := by
  have hBne : B ≠ ∅ := Q.ne_empty hB
  intro h
  rw [Finset.mem_erase] at h
  have hdisj : Disjoint (insert a B) B := parts_disjoint Q h.2 hB h.1
  apply hBne
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hx) hx

private def attachPart {α : Type*} [DecidableEq α] {Y : Finset α} {a : α} (ha : a ∉ Y)
    (Q : Finpartition Y) (B : Finset α) (hB : B ∈ Q.parts) :
    Finpartition (insert a Y) :=
  have hBsub : B ⊆ Y := Q.subset hB
  Finpartition.ofExistsUnique (insert (insert a B) (Q.parts.erase B))
    (fun p hp => by
      rw [Finset.mem_insert] at hp
      rcases hp with rfl | hp
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with hxa | hx
        · rw [hxa]
          exact Finset.mem_insert_self a Y
        · exact Finset.mem_insert_of_mem (hBsub hx)
      · rw [Finset.mem_erase] at hp
        intro x hx
        exact Finset.mem_insert_of_mem (Q.subset hp.2 hx))
    (fun x hx => by
      rw [Finset.mem_insert] at hx
      rcases hx with hxa | hx
      · rw [hxa]
        refine existsUnique_of_exists_of_unique
          ⟨insert a B, Finset.mem_insert_self _ _, Finset.mem_insert_self a B⟩ ?_
        intro t1 t2 ht1 ht2
        rw [Finset.mem_insert] at ht1 ht2
        rcases ht1.1 with rfl | ht1m
        · rcases ht2.1 with rfl | ht2m
          · rfl
          · exfalso
            rw [Finset.mem_erase] at ht2m
            exact ha (Q.subset ht2m.2 ht2.2)
        · exfalso
          rw [Finset.mem_erase] at ht1m
          exact ha (Q.subset ht1m.2 ht1.2)
      · have hex := Q.existsUnique_mem hx
        obtain ⟨u, hu_mem, hu_x⟩ := hex.exists
        by_cases huv : u = B
        · rw [huv] at hu_x
          refine existsUnique_of_exists_of_unique
            ⟨insert a B, Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem hu_x⟩ ?_
          intro t1 t2 ht1 ht2
          rw [Finset.mem_insert] at ht1 ht2
          rcases ht1.1 with rfl | ht1m
          · rcases ht2.1 with rfl | ht2m
            · rfl
            · exfalso
              have hxAB := ht1.2
              rw [Finset.mem_insert] at hxAB
              rcases hxAB with hxa2 | hxB
              · rw [hxa2] at hx
                exact ha hx
              · rw [Finset.mem_erase] at ht2m
                exact ht2m.1 (hex.unique ⟨hB, hxB⟩ ⟨ht2m.2, ht2.2⟩).symm
          · exfalso
            rw [Finset.mem_erase] at ht1m
            exact ht1m.1 (hex.unique ⟨ht1m.2, ht1.2⟩ ⟨hB, hu_x⟩)
        · have huE : u ∈ Q.parts.erase B := Finset.mem_erase.mpr ⟨huv, hu_mem⟩
          refine existsUnique_of_exists_of_unique
            ⟨u, Finset.mem_insert_of_mem huE, hu_x⟩ ?_
          intro t1 t2 ht1 ht2
          rw [Finset.mem_insert] at ht1 ht2
          rcases ht1.1 with rfl | ht1m
          · exfalso
            have hxAB := ht1.2
            rw [Finset.mem_insert] at hxAB
            rcases hxAB with hxa2 | hxB
            · rw [hxa2] at hx
              exact ha hx
            · exact huv (hex.unique ⟨hB, hxB⟩ ⟨hu_mem, hu_x⟩).symm
          · rcases ht2.1 with rfl | ht2m
            · exfalso
              have hxAB := ht2.2
              rw [Finset.mem_insert] at hxAB
              rcases hxAB with hxa2 | hxB
              · rw [hxa2] at hx
                exact ha hx
              · exact huv (hex.unique ⟨hB, hxB⟩ ⟨hu_mem, hu_x⟩).symm
            · rw [Finset.mem_erase] at ht1m ht2m
              exact hex.unique ⟨ht1m.2, ht1.2⟩ ⟨ht2m.2, ht2.2⟩)
    (fun h => by
      rw [Finset.mem_insert] at h
      rcases h with h | h
      · exact Finset.insert_ne_empty a B h.symm
      · rw [Finset.mem_erase] at h
        exact Q.empty_notMem_parts h.2)

private theorem card_attachPart {α : Type*} [DecidableEq α] {Y : Finset α} {a : α}
    {k : ℕ} (ha : a ∉ Y) (Q : Finpartition Y) (B : Finset α) (hB : B ∈ Q.parts)
    (hQ : Q.parts.card = k + 1) : (attachPart ha Q B hB).parts.card = k + 1 := by
  have hparts : (attachPart ha Q B hB).parts
      = insert (insert a B) (Q.parts.erase B) := rfl
  rw [hparts, Finset.card_insert_of_notMem (insertBlock_notMem_erase Q B hB),
    Finset.card_erase_of_mem hB, hQ]
  omega

private theorem notMem_attachPart {α : Type*} [DecidableEq α] {Y : Finset α} {a : α}
    (ha : a ∉ Y) (Q : Finpartition Y) (B : Finset α) (hB : B ∈ Q.parts) :
    {a} ∉ (attachPart ha Q B hB).parts := by
  have hparts : (attachPart ha Q B hB).parts
      = insert (insert a B) (Q.parts.erase B) := rfl
  have hBsub : B ⊆ Y := Q.subset hB
  have hBne : (B : Finset α).Nonempty := Q.nonempty_of_mem_parts hB
  rw [hparts, Finset.mem_insert]
  rintro (h | h)
  · have hsub : B ⊆ {a} := by
      intro x hx
      have hxAB : x ∈ insert a B := Finset.mem_insert_of_mem hx
      rw [← h] at hxAB
      exact hxAB
    obtain ⟨x, hx⟩ := hBne
    have hxa : x = a := Finset.mem_singleton.mp (hsub hx)
    rw [hxa] at hx
    exact ha (hBsub hx)
  · rw [Finset.mem_erase] at h
    exact ha (Q.subset h.2 (Finset.mem_singleton_self a))

private theorem part_attachPart {α : Type*} [DecidableEq α] {Y : Finset α} {a : α}
    (ha : a ∉ Y) (Q : Finpartition Y) (B : Finset α) (hB : B ∈ Q.parts) :
    (attachPart ha Q B hB).part a = insert a B := by
  have hparts : (attachPart ha Q B hB).parts
      = insert (insert a B) (Q.parts.erase B) := rfl
  apply Finpartition.part_eq_of_mem
  · rw [hparts]
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_self a B

private def nonsingEquiv {α : Type*} [DecidableEq α] {Y : Finset α} {a : α} {k : ℕ}
    (ha : a ∉ Y) :
    {P : Finpartition (insert a Y) // P.parts.card = k + 1 ∧ {a} ∉ P.parts} ≃
      {QB : Finpartition Y × Finset α //
        QB.1.parts.card = k + 1 ∧ QB.2 ∈ QB.1.parts} where
  toFun := fun P =>
    have hte_mem : (P.val.part a).erase a ∈ (detachPart ha P.val P.property.2).parts := by
      have hparts : (detachPart ha P.val P.property.2).parts
        = insert ((P.val.part a).erase a) (P.val.parts.erase (P.val.part a)) := rfl
      rw [hparts]
      exact Finset.mem_insert_self _ _
    ⟨(detachPart ha P.val P.property.2, (P.val.part a).erase a),
      card_detachPart ha P.val P.property.2 P.property.1, hte_mem⟩
  invFun := fun QB =>
    ⟨attachPart ha QB.val.1 QB.val.2 QB.property.2,
      card_attachPart ha QB.val.1 QB.val.2 QB.property.2 QB.property.1,
      notMem_attachPart ha QB.val.1 QB.val.2 QB.property.2⟩
  left_inv := fun P => by
    have ht_mem : P.val.part a ∈ P.val.parts :=
      P.val.part_mem.mpr (Finset.mem_insert_self a Y)
    have hat : a ∈ P.val.part a :=
      P.val.mem_part_self.mpr (Finset.mem_insert_self a Y)
    have hdet : (detachPart ha P.val P.property.2).parts
        = insert ((P.val.part a).erase a) (P.val.parts.erase (P.val.part a)) := rfl
    apply Subtype.ext
    apply Finpartition.ext
    change insert (insert a ((P.val.part a).erase a))
      ((detachPart ha P.val P.property.2).parts.erase ((P.val.part a).erase a))
      = P.val.parts
    rw [Finset.insert_erase hat, hdet,
      Finset.erase_insert (part_erase_notMem_erase P.val P.property.2),
      Finset.insert_erase ht_mem]
  right_inv := fun QB => by
    obtain ⟨⟨Q, B⟩, hQ, hB⟩ := QB
    have hpart : (attachPart ha Q B hB).part a = insert a B :=
      part_attachPart ha Q B hB
    have hBsub : B ⊆ Y := Q.subset hB
    have haB : a ∉ B := fun h => ha (hBsub h)
    have hatt : (attachPart ha Q B hB).parts
        = insert (insert a B) (Q.parts.erase B) := rfl
    apply Subtype.ext
    rw [Prod.ext_iff]
    constructor
    · apply Finpartition.ext
      change insert (((attachPart ha Q B hB).part a).erase a)
        ((attachPart ha Q B hB).parts.erase ((attachPart ha Q B hB).part a)) = Q.parts
      rw [hpart, Finset.erase_insert haB, hatt,
        Finset.erase_insert (insertBlock_notMem_erase Q B hB),
        Finset.insert_erase hB]
    · change ((attachPart ha Q B hB).part a).erase a = B
      rw [hpart, Finset.erase_insert haB]

private def prodSigmaEquiv {α : Type*} [DecidableEq α] (Y : Finset α) (k : ℕ) :
    {QB : Finpartition Y × Finset α //
      QB.1.parts.card = k + 1 ∧ QB.2 ∈ QB.1.parts} ≃
      Σ Q : {Q : Finpartition Y // Q.parts.card = k + 1}, Q.val.parts where
  toFun := fun QB => ⟨⟨QB.val.1, QB.property.1⟩, QB.val.2, QB.property.2⟩
  invFun := fun Q => ⟨(Q.1.val, Q.2.val), Q.1.property, Q.2.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem card_sing {α : Type*} [DecidableEq α] {Y : Finset α} {a : α} {k : ℕ}
    (ha : a ∉ Y)
    (ih : ∀ k, Nat.card {Q : Finpartition Y // Q.parts.card = k} =
      Nat.stirlingSecond Y.card k) :
    Nat.card {P : Finpartition (insert a Y) //
      P.parts.card = k + 1 ∧ {a} ∈ P.parts} =
      Nat.stirlingSecond Y.card k := by
  rw [Nat.card_congr (singEquiv ha)]
  exact ih k

private theorem card_nonsing {α : Type*} [DecidableEq α] {Y : Finset α} {a : α}
    {k : ℕ} (ha : a ∉ Y)
    (ih : ∀ k, Nat.card {Q : Finpartition Y // Q.parts.card = k} =
      Nat.stirlingSecond Y.card k) :
    Nat.card {P : Finpartition (insert a Y) //
      P.parts.card = k + 1 ∧ {a} ∉ P.parts} =
      (k + 1) * Nat.stirlingSecond Y.card (k + 1) := by
  rw [Nat.card_congr (nonsingEquiv ha), Nat.card_congr (prodSigmaEquiv Y k),
    Nat.card_sigma]
  have hQ : ∀ Q : {Q : Finpartition Y // Q.parts.card = k + 1},
      Nat.card ↥Q.val.parts = k + 1 := by
    intro Q
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Q.property]
  simp only [hQ, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  rw [Fintype.card_eq_nat_card, ih (k + 1), mul_comm]

private theorem card_parts_card_eq {α : Type*} [DecidableEq α] (X : Finset α)
    (k : ℕ) :
    Nat.card {P : Finpartition X // P.parts.card = k} =
      Nat.stirlingSecond X.card k := by
  revert k
  refine Finset.induction_on X ?_ ?_
  · intro k
    have hcard : ∀ P : Finpartition (∅ : Finset α), P.parts.card = 0 := by
      intro P
      have hparts : P.parts = ∅ := P.parts_eq_empty_iff.mpr rfl
      rw [hparts, Finset.card_empty]
    cases k with
    | zero =>
      have e : {P : Finpartition (∅ : Finset α) // P.parts.card = 0} ≃
          Finpartition (∅ : Finset α) :=
        { toFun := Subtype.val
          invFun := fun P => ⟨P, hcard P⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e]
      have h1 : Nat.card (Finpartition (∅ : Finset α)) = 1 := by
        rw [Nat.card_eq_one_iff_exists]
        refine ⟨⊥, fun P => ?_⟩
        apply Finpartition.ext
        have hP : P.parts = ∅ := P.parts_eq_empty_iff.mpr rfl
        have hB : (⊥ : Finpartition (∅ : Finset α)).parts = ∅ :=
          Finset.card_eq_zero.mp (hcard ⊥)
        rw [hP, hB]
      rw [h1, Finset.card_empty]
      exact Nat.stirlingSecond_zero.symm
    | succ k =>
      have hempty : IsEmpty
          {P : Finpartition (∅ : Finset α) // P.parts.card = k + 1} :=
        ⟨fun P => by
          have hP := P.property
          rw [hcard P] at hP
          omega⟩
      rw [@Nat.card_of_isEmpty _ hempty, Finset.card_empty]
      exact (Nat.stirlingSecond_zero_succ k).symm
  · intro a Y ha ih k
    rw [Finset.card_insert_of_notMem ha]
    cases k with
    | zero =>
      have hne : (insert a Y).Nonempty := Finset.insert_nonempty a Y
      have hempty : IsEmpty {P : Finpartition (insert a Y) // P.parts.card = 0} :=
        ⟨fun P => by
          have hpos := card_parts_pos P hne
          have hP := P.property
          rw [hP] at hpos
          exact Nat.lt_irrefl 0 hpos⟩
      rw [@Nat.card_of_isEmpty _ hempty]
      exact (Nat.stirlingSecond_succ_zero _).symm
    | succ k =>
      have e1 : {P : {P : Finpartition (insert a Y) // P.parts.card = k + 1} //
          {a} ∈ P.val.parts} ≃ {P : Finpartition (insert a Y) //
          P.parts.card = k + 1 ∧ {a} ∈ P.parts} :=
        { toFun := fun P => ⟨P.val.val, P.val.property, P.property⟩
          invFun := fun P => ⟨⟨P.val, P.property.1⟩, P.property.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have e2 : {P : {P : Finpartition (insert a Y) // P.parts.card = k + 1} //
          ¬ {a} ∈ P.val.parts} ≃ {P : Finpartition (insert a Y) //
          P.parts.card = k + 1 ∧ {a} ∉ P.parts} :=
        { toFun := fun P => ⟨P.val.val, P.val.property, P.property⟩
          invFun := fun P => ⟨⟨P.val, P.property.1⟩, P.property.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsplit : {P : Finpartition (insert a Y) // P.parts.card = k + 1} ≃
          {P : Finpartition (insert a Y) //
            P.parts.card = k + 1 ∧ {a} ∈ P.parts} ⊕
          {P : Finpartition (insert a Y) //
            P.parts.card = k + 1 ∧ {a} ∉ P.parts} :=
        (Equiv.sumCompl (fun P : {P : Finpartition (insert a Y) //
          P.parts.card = k + 1} => {a} ∈ P.val.parts)).symm.trans
          (e1.sumCongr e2)
      rw [Nat.card_congr hsplit, Nat.card_sum, card_sing ha ih, card_nonsing ha ih,
        Nat.stirlingSecond_succ_succ]
      ring

private theorem stirlingSecond_two (n : ℕ) :
    Nat.stirlingSecond (n + 1) 2 = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' : Nat.stirlingSecond (n + 1) (1 + 1) = 2 ^ n - 1 := ih
    change Nat.stirlingSecond (n + 1 + 1) (1 + 1) = 2 ^ (n + 1) - 1
    rw [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_one_right, ih', pow_succ]
    have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
    omega

private theorem card_delimitedSpeciesTree_eq {α : Type*} [DecidableEq α]
    (X : Finset α) (hX : X.Nonempty) :
    Nat.card (DelimitedSpeciesTree X) =
      ∑ k ∈ Finset.Icc 1 X.card, Nat.stirlingSecond X.card k * (2 * k - 3)‼ := by
  have hpos : 0 < X.card := Finset.card_pos.mpr hX
  have hne : X ≠ ⊥ := by
    rw [Finset.bot_eq_empty]
    exact Finset.nonempty_iff_ne_empty.mp hX
  have hfib : ∀ P : Finpartition X, Finite (RootedBinaryTree P.parts) := by
    intro P
    apply Nat.finite_of_card_ne_zero
    rw [nat_card_rootedBinaryTree P.parts (P.parts_nonempty hne)]
    exact ne_of_gt (Nat.doubleFactorial_pos _)
  have hsum : Nat.card (DelimitedSpeciesTree X)
      = ∑ P : Finpartition X, ((2 * P.parts.card - 3)‼ : ℕ) := by
    have h1 : Nat.card (DelimitedSpeciesTree X)
        = ∑ P : Finpartition X, Nat.card (RootedBinaryTree P.parts) :=
      @Nat.card_sigma _ _ inferInstance hfib
    rw [h1]
    apply Finset.sum_congr rfl
    intro P _
    exact nat_card_rootedBinaryTree P.parts (P.parts_nonempty hne)
  have hmap : ∀ P ∈ (Finset.univ : Finset (Finpartition X)),
      P.parts.card ∈ Finset.range (X.card + 1) := by
    intro P _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le P.card_parts_le_card
  have hfib_sum : (∑ P : Finpartition X, ((2 * P.parts.card - 3)‼ : ℕ))
      = ∑ j ∈ Finset.range (X.card + 1),
        ∑ P ∈ Finset.univ.filter (fun P : Finpartition X => P.parts.card = j),
        ((2 * j - 3)‼ : ℕ) :=
    (Finset.sum_fiberwise_of_maps_to' (s := Finset.univ)
      (t := Finset.range (X.card + 1)) (g := fun P : Finpartition X => P.parts.card)
      (f := fun k : ℕ => ((2 * k - 3)‼ : ℕ)) hmap).symm
  have hfiber : ∀ k ∈ Finset.range (X.card + 1),
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition X => P.parts.card = k),
        ((2 * k - 3)‼ : ℕ)) =
        Nat.stirlingSecond X.card k * (2 * k - 3)‼ := by
    intro k _
    rw [Finset.sum_const, Nat.nsmul_eq_mul]
    congr 1
    have e : ↥(Finset.univ.filter (fun P : Finpartition X => P.parts.card = k)) ≃
        {P : Finpartition X // P.parts.card = k} :=
      Equiv.subtypeEquivRight (fun P => by simp)
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_eq_nat_card,
      card_parts_card_eq X k]
  have hstep : (∑ j ∈ Finset.range (X.card + 1),
        ∑ P ∈ Finset.univ.filter (fun P : Finpartition X => P.parts.card = j),
        ((2 * j - 3)‼ : ℕ))
      = ∑ k ∈ Finset.range (X.card + 1),
        Nat.stirlingSecond X.card k * (2 * k - 3)‼ := by
    apply Finset.sum_congr rfl
    intro k hk
    exact hfiber k hk
  rw [hsum, hfib_sum, hstep]
  symm
  apply Finset.sum_subset
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_range]
    omega
  · intro k _ hki
    by_cases h : k < 1
    · have hk0 : k = 0 := by omega
      subst hk0
      have h0 : Nat.stirlingSecond X.card 0 = 0 := by
        have hcard : X.card = (X.card - 1) + 1 := by omega
        rw [hcard]
        exact Nat.stirlingSecond_succ_zero _
      rw [h0, zero_mul]
    · have h1k : 1 ≤ k := by omega
      have hkle : ¬ k ≤ X.card := fun hle => hki (Finset.mem_Icc.mpr ⟨h1k, hle⟩)
      have hlt : X.card < k := by omega
      rw [Nat.stirlingSecond_eq_zero_of_lt hlt, zero_mul]

/-- **Delimited species trees on `n ≥ 1` samples are counted by a Stirling sum.**
On a nonempty finite set of `n` labelled samples, the number of delimited species trees is
`∑ k ∈ Finset.Icc 1 n, Nat.stirlingSecond n k * (2 * k - 3)‼`; for one block, natural
subtraction makes the factor `0‼ = 1`, the convention `(-1)!! = 1`. Moreover, the partitions
of the samples into two unordered nonempty species number `Nat.stirlingSecond n 2`, and
`Nat.stirlingSecond n 2 = 2 ^ (n - 1) - 1`.

Source: B. C. O'Meara, "New heuristic methods for joint species delimitation and species tree
inference", Systematic Biology 59 (2010), 59–73, https://doi.org/10.1093/sysbio/syp077,
section "Computational Complexity of the Problem", equation (2), stated there for `n ≥ 2`
samples; the source gives the two-species split count only for 25 samples, not the closed
form `2 ^ (n - 1) - 1`. -/
public theorem nat_card_delimitedSpeciesTree {α : Type*} [DecidableEq α]
    (X : Finset α) (hX : X.Nonempty) :
    (Nat.card (DelimitedSpeciesTree X) =
      ∑ k ∈ Finset.Icc 1 X.card, Nat.stirlingSecond X.card k * (2 * k - 3)‼) ∧
    (Nat.card {P : Finpartition X // P.parts.card = 2} = Nat.stirlingSecond X.card 2) ∧
    (Nat.stirlingSecond X.card 2 = 2 ^ (X.card - 1) - 1)
    := by
  refine ⟨card_delimitedSpeciesTree_eq X hX, card_parts_card_eq X 2, ?_⟩
  have hne : X.card ≠ 0 := ne_of_gt (Finset.card_pos.mpr hX)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hne
  rw [hm, Nat.add_sub_cancel]
  exact stirlingSecond_two m

end WantedExt.Biology.DelimitedSpeciesTreeCountWanted
