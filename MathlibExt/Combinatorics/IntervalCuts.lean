/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Tactic

/-!
# Interval partitions cut out by a set of cuts

The points `0, 1, …, n` of `Fin (n + 1)` are separated by `n` cuts `k : Fin n`, cut `k` lying
between points `k` and `k + 1`. A set `G` of cuts cuts the points into runs of consecutive
points, `blocks G`, and a set `B` of points into `blocksIn B G`; the cuts inside a set of points
are `innerCuts`. In single-crossover recombination, the points are the sites of a chromosome,
the cuts are the links between neighbouring sites, and the blocks of `G` are the segments of
sites that the crossovers at the links of `G` leave together.

* `Separates`, `Joined`, `blocksIn`, `blocks`, `innerCuts`, `lowerPart`, `upperPart`: the
  definitions.
* `pairwiseDisjoint_blocksIn`, `exists_mem_blocks`, `mem_of_mem_blocks_of_between`: the blocks of
  `G` are disjoint, cover the points, and are runs of consecutive points.
* `blocks_eq_biUnion`, `prod_blocks_eq_prod_prod`: for `H ⊆ H'`, the blocks of `H'` are the blocks
  into which `H'` cuts the blocks of `H`, so products over them can be taken block by block.
* `blocksIn_eq_blocksIn_inter`: within a block of `H`, only the cuts inside the block cut it.
* `biUnion_innerCuts_blocks`: the cuts not in `H` are the cuts inside the blocks of `H`.
* `blocksIn_singleton`, `innerCuts_lowerPart`, `innerCuts_upperPart`: a cut inside `B` cuts it
  into its part at or before the cut and its part after it.
* `blocks_empty`, `blocks_singleton`, `blocks_univ`: no cut, one cut, all cuts.

Mathlib's `CompositionAsSet` records a composition by its set of boundaries; the definitions here
record the blocks themselves as sets of points, so that products over the blocks can be formed.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.IntervalCuts

open Finset

variable {n : ℕ}

/-! ### Points, cuts and blocks -/

/-- **A cut separating two points.** The points are `0, 1, …, n` (`Fin (n + 1)`) and the cuts are
`0, …, n - 1` (`Fin n`), cut `k` lying between points `k` and `k + 1`. Cut `k` separates points
`i` and `j` when `min i j ≤ k < max i j`. -/
def Separates (k : Fin n) (i j : Fin (n + 1)) : Prop :=
  min (i : ℕ) j ≤ k ∧ (k : ℕ) < max (i : ℕ) j

instance (k : Fin n) (i j : Fin (n + 1)) : Decidable (Separates k i j) := by
  unfold Separates; infer_instance

/-- **Points joined by a set of cuts.** Points `i` and `j` are joined by a set `G` of cuts when no
cut of `G` separates them. -/
def Joined (G : Finset (Fin n)) (i j : Fin (n + 1)) : Prop :=
  ∀ k ∈ G, ¬ Separates k i j

instance (G : Finset (Fin n)) (i j : Fin (n + 1)) : Decidable (Joined G i j) := by
  unfold Joined; infer_instance

/-- **Blocks within a set of points.** For a set `B` of points and a set `G` of cuts,
`blocksIn B G` is the set of blocks into which the cuts of `G` cut `B`: for each point `i ∈ B`,
the points of `B` joined to `i` by `G`. -/
def blocksIn (B : Finset (Fin (n + 1))) (G : Finset (Fin n)) : Finset (Finset (Fin (n + 1))) :=
  B.image fun i => B.filter (Joined G i)

/-- **The interval partition cut out by a set of cuts.** For a set `G` of cuts, `blocks G` is the
set of classes of the points `0, …, n` under `Joined G`: the runs of consecutive points that no
cut of `G` separates. -/
def blocks (G : Finset (Fin n)) : Finset (Finset (Fin (n + 1))) :=
  blocksIn univ G

/-- **Cuts inside a set of points.** The cuts both of whose neighbouring points lie in `B`. -/
def innerCuts (B : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter fun k => k.castSucc ∈ B ∧ k.succ ∈ B

/-- Every point is joined to itself. -/
theorem joined_refl (G : Finset (Fin n)) (i : Fin (n + 1)) : Joined G i i := by
  intro k _ h
  unfold Separates at h
  omega

theorem Joined.symm {G : Finset (Fin n)} {i j : Fin (n + 1)} (h : Joined G i j) :
    Joined G j i := by
  intro k hk hs
  refine h k hk ?_
  unfold Separates at hs ⊢
  omega

theorem Joined.trans {G : Finset (Fin n)} {i j l : Fin (n + 1)} (hij : Joined G i j)
    (hjl : Joined G j l) : Joined G i l := by
  intro k hk hs
  unfold Separates at hs
  by_cases h1 : Separates k i j
  · exact hij k hk h1
  · refine hjl k hk ?_
    unfold Separates at h1 ⊢
    omega

theorem Joined.mono {G H : Finset (Fin n)} (hGH : G ⊆ H) {i j : Fin (n + 1)}
    (h : Joined H i j) : Joined G i j :=
  fun k hk => h k (hGH hk)

/-- A point between two joined points is joined to both. -/
theorem Joined.of_between {G : Finset (Fin n)} {i j m : Fin (n + 1)} (h : Joined G i j)
    (him : min (i : ℕ) j ≤ m) (hmj : (m : ℕ) ≤ max (i : ℕ) j) : Joined G i m := by
  intro k hk hs
  refine h k hk ?_
  unfold Separates at hs ⊢
  omega

theorem mem_blocksIn {B C : Finset (Fin (n + 1))} {G : Finset (Fin n)} :
    C ∈ blocksIn B G ↔ ∃ i ∈ B, B.filter (Joined G i) = C := by
  simp [blocksIn]

theorem mem_blocks {G : Finset (Fin n)} {C : Finset (Fin (n + 1))} :
    C ∈ blocks G ↔ ∃ i, univ.filter (Joined G i) = C := by
  simp [blocks, blocksIn]

theorem self_mem_of_mem_blocksIn {B : Finset (Fin (n + 1))} {G : Finset (Fin n)} {i : Fin (n + 1)}
    (hi : i ∈ B) : i ∈ B.filter (Joined G i) := by
  simp [hi, joined_refl]

theorem subset_of_mem_blocksIn {B C : Finset (Fin (n + 1))} {G : Finset (Fin n)}
    (hC : C ∈ blocksIn B G) : C ⊆ B := by
  obtain ⟨i, -, rfl⟩ := mem_blocksIn.1 hC
  exact filter_subset _ _

theorem nonempty_of_mem_blocksIn {B C : Finset (Fin (n + 1))} {G : Finset (Fin n)}
    (hC : C ∈ blocksIn B G) : C.Nonempty := by
  obtain ⟨i, hi, rfl⟩ := mem_blocksIn.1 hC
  exact ⟨i, self_mem_of_mem_blocksIn hi⟩

/-- Two blocks within `B` that share a point are equal. -/
theorem eq_of_mem_blocksIn {B C C' : Finset (Fin (n + 1))} {G : Finset (Fin n)}
    (hC : C ∈ blocksIn B G) (hC' : C' ∈ blocksIn B G) {j : Fin (n + 1)} (hj : j ∈ C)
    (hj' : j ∈ C') : C = C' := by
  obtain ⟨i, hi, rfl⟩ := mem_blocksIn.1 hC
  obtain ⟨i', hi', rfl⟩ := mem_blocksIn.1 hC'
  simp only [mem_filter] at hj hj'
  ext l
  simp only [mem_filter, and_congr_right_iff]
  intro _
  exact ⟨fun h => hj'.2.trans (hj.2.symm.trans h), fun h => hj.2.trans (hj'.2.symm.trans h)⟩

theorem pairwiseDisjoint_blocksIn (B : Finset (Fin (n + 1))) (G : Finset (Fin n)) :
    ((blocksIn B G : Finset (Finset (Fin (n + 1)))) : Set (Finset (Fin (n + 1)))).PairwiseDisjoint
      id := by
  intro C hC C' hC' hne
  rw [Function.onFun, id, id, disjoint_left]
  intro j hj hj'
  exact hne (eq_of_mem_blocksIn hC hC' hj hj')

/-- Every point of `B` lies in its own block within `B`. -/
theorem exists_mem_blocksIn {B : Finset (Fin (n + 1))} (G : Finset (Fin n)) {i : Fin (n + 1)}
    (hi : i ∈ B) : ∃ C ∈ blocksIn B G, i ∈ C :=
  ⟨B.filter (Joined G i), mem_blocksIn.2 ⟨i, hi, rfl⟩, self_mem_of_mem_blocksIn hi⟩

theorem blocksIn_empty {B : Finset (Fin (n + 1))} (hB : B.Nonempty) :
    blocksIn B (∅ : Finset (Fin n)) = {B} := by
  obtain ⟨i, hi⟩ := hB
  ext C
  simp only [mem_blocksIn, mem_singleton]
  constructor
  · rintro ⟨j, -, rfl⟩
    exact filter_true_of_mem fun l _ k hk => absurd hk (notMem_empty k)
  · rintro rfl
    exact ⟨i, hi, filter_true_of_mem fun l _ k hk => absurd hk (notMem_empty k)⟩

/-- **Refinement.** If `H ⊆ H'`, the blocks of `H'` are the blocks into which `H'` cuts the blocks
of `H`. -/
theorem blocks_eq_biUnion {H H' : Finset (Fin n)} (hHH' : H ⊆ H') :
    blocks H' = (blocks H).biUnion fun B => blocksIn B H' := by
  ext C
  simp only [mem_biUnion, mem_blocks, mem_blocksIn]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨univ.filter (Joined H i), ⟨i, rfl⟩, i, by simp [joined_refl], ?_⟩
    ext l
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact Joined.mono hHH'
  · rintro ⟨B, ⟨j, rfl⟩, i, hi, rfl⟩
    refine ⟨i, ?_⟩
    ext l
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨fun h => ⟨hi.trans (h.mono hHH'), h⟩, fun h => h.2⟩

theorem pairwiseDisjoint_blocksIn_blocks (H H' : Finset (Fin n)) :
    ((blocks H : Finset (Finset (Fin (n + 1)))) : Set (Finset (Fin (n + 1)))).PairwiseDisjoint
      fun B => blocksIn B H' := by
  intro B hB B' hB' hne
  rw [Function.onFun, disjoint_left]
  intro C hC hC'
  obtain ⟨i, hi⟩ := nonempty_of_mem_blocksIn hC
  exact hne (eq_of_mem_blocksIn hB hB' (subset_of_mem_blocksIn hC hi)
    (subset_of_mem_blocksIn hC' hi))

/-- **Products over refined blocks.** If `H ⊆ H'`, a product over the blocks of `H'` is the product,
over the blocks `B` of `H`, of the products over the blocks into which `H'` cuts `B`. -/
theorem prod_blocks_eq_prod_prod {M : Type*} [CommMonoid M] {H H' : Finset (Fin n)}
    (hHH' : H ⊆ H') (f : Finset (Fin (n + 1)) → M) :
    ∏ C ∈ blocks H', f C = ∏ B ∈ blocks H, ∏ C ∈ blocksIn B H', f C := by
  rw [blocks_eq_biUnion hHH', prod_biUnion (pairwiseDisjoint_blocksIn_blocks H H')]

/-- The blocks of `G` cover the points. -/
theorem exists_mem_blocks (G : Finset (Fin n)) (i : Fin (n + 1)) : ∃ B ∈ blocks G, i ∈ B :=
  exists_mem_blocksIn G (mem_univ i)

/-- A block of `G` is a run of consecutive points. -/
theorem mem_of_mem_blocks_of_between {G : Finset (Fin n)} {B : Finset (Fin (n + 1))}
    (hB : B ∈ blocks G) {i j m : Fin (n + 1)} (hi : i ∈ B) (hj : j ∈ B)
    (him : min (i : ℕ) j ≤ m) (hmj : (m : ℕ) ≤ max (i : ℕ) j) : m ∈ B := by
  obtain ⟨l, rfl⟩ := mem_blocks.1 hB
  simp only [mem_filter, mem_univ, true_and] at hi hj ⊢
  exact hi.trans ((hi.symm.trans hj).of_between him hmj)

/-- Two points of a block of `G` are joined by `G`. -/
theorem joined_of_mem_blocks {G : Finset (Fin n)} {B : Finset (Fin (n + 1))}
    (hB : B ∈ blocks G) {i j : Fin (n + 1)} (hi : i ∈ B) (hj : j ∈ B) : Joined G i j := by
  obtain ⟨l, rfl⟩ := mem_blocks.1 hB
  simp only [mem_filter, mem_univ, true_and] at hi hj
  exact hi.symm.trans hj

/-- A cut separating two points of a block of `H` is a cut inside that block. -/
theorem mem_innerCuts_of_separates {H : Finset (Fin n)} {B : Finset (Fin (n + 1))}
    (hB : B ∈ blocks H) {i j : Fin (n + 1)} (hi : i ∈ B) (hj : j ∈ B) {k : Fin n}
    (hk : Separates k i j) : k ∈ innerCuts B := by
  unfold Separates at hk
  simp only [innerCuts, mem_filter, mem_univ, true_and]
  constructor
  · exact mem_of_mem_blocks_of_between hB hi hj (by simp; omega) (by simp; omega)
  · exact mem_of_mem_blocks_of_between hB hi hj (by simp; omega) (by simp; omega)

/-- Within a block `B` of `H`, only the cuts of `H'` inside `B` cut `B`. -/
theorem blocksIn_eq_blocksIn_inter {H : Finset (Fin n)} {B : Finset (Fin (n + 1))}
    (hB : B ∈ blocks H) (H' : Finset (Fin n)) :
    blocksIn B H' = blocksIn B (H' ∩ innerCuts B) := by
  have key : ∀ i ∈ B, B.filter (Joined H' i) = B.filter (Joined (H' ∩ innerCuts B) i) := by
    intro i hi
    ext j
    simp only [mem_filter, and_congr_right_iff]
    intro hj
    constructor
    · exact fun h => h.mono inter_subset_left
    · intro h k hk hs
      exact h k (mem_inter.2 ⟨hk, mem_innerCuts_of_separates hB hi hj hs⟩) hs
  ext C
  simp only [mem_blocksIn]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, (key i hi).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, key i hi⟩

/-- A cut of `H` is not inside any block of `H`. -/
theorem disjoint_innerCuts {H : Finset (Fin n)} {B : Finset (Fin (n + 1))}
    (hB : B ∈ blocks H) : Disjoint H (innerCuts B) := by
  rw [disjoint_left]
  intro k hk hkB
  simp only [innerCuts, mem_filter, mem_univ, true_and] at hkB
  exact joined_of_mem_blocks hB hkB.1 hkB.2 k hk (by unfold Separates; simp)

/-- The cuts inside a block into which `F` cuts `B` are cuts inside `B` that are not in `F`. -/
theorem innerCuts_subset_of_mem_blocksIn {B C : Finset (Fin (n + 1))} {F : Finset (Fin n)}
    (hC : C ∈ blocksIn B F) : innerCuts C ⊆ innerCuts B \ F := by
  intro k hk
  simp only [innerCuts, mem_filter, mem_univ, true_and, mem_sdiff] at hk ⊢
  have hCB := subset_of_mem_blocksIn hC
  refine ⟨⟨hCB hk.1, hCB hk.2⟩, fun hkF => ?_⟩
  obtain ⟨i, -, rfl⟩ := mem_blocksIn.1 hC
  simp only [mem_filter] at hk
  exact (hk.1.2.symm.trans hk.2.2) k hkF (by unfold Separates; simp)

/-- Distinct blocks have disjoint sets of inner cuts. -/
theorem disjoint_innerCuts_of_mem_blocksIn {B C C' : Finset (Fin (n + 1))} {F : Finset (Fin n)}
    (hC : C ∈ blocksIn B F) (hC' : C' ∈ blocksIn B F) (hne : C ≠ C') :
    Disjoint (innerCuts C) (innerCuts C') := by
  rw [disjoint_left]
  intro k hk hk'
  simp only [innerCuts, mem_filter, mem_univ, true_and] at hk hk'
  exact hne (eq_of_mem_blocksIn hC hC' hk.1 hk'.1)

/-- The cuts not in `H` are the cuts inside the blocks of `H`. -/
theorem biUnion_innerCuts_blocks (H : Finset (Fin n)) :
    (blocks H).biUnion innerCuts = univ \ H := by
  ext k
  simp only [mem_biUnion, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨B, hB, hkB⟩
    exact fun hkH => disjoint_left.1 (disjoint_innerCuts hB) hkH hkB
  · intro hkH
    obtain ⟨B, hB, hkB⟩ := exists_mem_blocks H k.castSucc
    refine ⟨B, hB, ?_⟩
    simp only [innerCuts, mem_filter, mem_univ, true_and]
    refine ⟨hkB, ?_⟩
    obtain ⟨i, rfl⟩ := mem_blocks.1 hB
    simp only [mem_filter, mem_univ, true_and] at hkB ⊢
    refine hkB.trans fun l hl hs => ?_
    unfold Separates at hs
    simp only [Fin.val_castSucc, Fin.val_succ] at hs
    have : l = k := Fin.ext (by omega)
    exact hkH (this ▸ hl)

/-! ### Cutting at one cut -/

/-- The points of `B` at or before cut `β`, that is, at most `β`. -/
def lowerPart (β : Fin n) (B : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  B.filter fun i => (i : ℕ) ≤ β

/-- The points of `B` after cut `β`, that is, greater than `β`. -/
def upperPart (β : Fin n) (B : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  B.filter fun i => (β : ℕ) < i

theorem joined_singleton_iff {β : Fin n} {i j : Fin (n + 1)} :
    Joined {β} i j ↔ ((i : ℕ) ≤ β ↔ (j : ℕ) ≤ β) := by
  simp only [Joined, mem_singleton, forall_eq, Separates]
  omega

theorem filter_joined_singleton (β : Fin n) (B : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    B.filter (Joined {β} i) = if (i : ℕ) ≤ β then lowerPart β B else upperPart β B := by
  ext j
  by_cases hj : (j : ℕ) ≤ β <;> split_ifs with h <;>
    simp only [mem_filter, lowerPart, upperPart, joined_singleton_iff, h, hj, true_iff, not_le,
      false_iff, and_true, and_false]

/-- **Cutting at one cut.** If cut `β` lies inside `B`, it cuts `B` into its part at most `β` and
its part greater than `β`. -/
theorem blocksIn_singleton {β : Fin n} {B : Finset (Fin (n + 1))} (hβ : β ∈ innerCuts B) :
    blocksIn B {β} = {lowerPart β B, upperPart β B} := by
  simp only [innerCuts, mem_filter, mem_univ, true_and] at hβ
  ext C
  simp only [mem_blocksIn, filter_joined_singleton, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, -, rfl⟩
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨β.castSucc, hβ.1, by simp⟩
    · exact ⟨β.succ, hβ.2, by simp⟩

theorem lowerPart_ne_upperPart {β : Fin n} {B : Finset (Fin (n + 1))} (hβ : β ∈ innerCuts B) :
    lowerPart β B ≠ upperPart β B := by
  simp only [innerCuts, mem_filter, mem_univ, true_and] at hβ
  intro h
  have : β.castSucc ∈ lowerPart β B := by simp [lowerPart, hβ.1]
  rw [h] at this
  simp [upperPart] at this

theorem innerCuts_lowerPart (β : Fin n) (B : Finset (Fin (n + 1))) :
    innerCuts (lowerPart β B) = (innerCuts B).filter fun k => k < β := by
  ext k
  simp only [innerCuts, lowerPart, mem_filter, mem_univ, true_and, Fin.val_castSucc,
    Fin.val_succ, Fin.lt_def]
  constructor
  · rintro ⟨⟨h1, -⟩, h3, h4⟩
    exact ⟨⟨h1, h3⟩, by omega⟩
  · rintro ⟨⟨h1, h3⟩, h⟩
    exact ⟨⟨h1, by omega⟩, h3, by omega⟩

theorem innerCuts_upperPart (β : Fin n) (B : Finset (Fin (n + 1))) :
    innerCuts (upperPart β B) = (innerCuts B).filter fun k => β < k := by
  ext k
  simp only [innerCuts, upperPart, mem_filter, mem_univ, true_and, Fin.val_castSucc,
    Fin.val_succ, Fin.lt_def]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, -⟩
    exact ⟨⟨h1, h3⟩, by omega⟩
  · rintro ⟨⟨h1, h3⟩, h⟩
    exact ⟨⟨h1, by omega⟩, h3, by omega⟩

/-- The cuts inside `B` other than `β` split into those inside its two parts. -/
theorem sum_innerCuts_split {M : Type*} [AddCommMonoid M] {β : Fin n} {B : Finset (Fin (n + 1))}
    (hβ : β ∈ innerCuts B) (f : Fin n → M) :
    ∑ k ∈ innerCuts B, f k =
      ∑ k ∈ innerCuts (lowerPart β B), f k + f β + ∑ k ∈ innerCuts (upperPart β B), f k := by
  rw [innerCuts_lowerPart, innerCuts_upperPart,
    ← sum_filter_add_sum_filter_not (innerCuts B) (fun k => k < β) f,
    ← sum_filter_add_sum_filter_not ((innerCuts B).filter fun k => ¬ k < β) (fun k => β < k) f,
    filter_filter, filter_filter, add_assoc]
  congr 1
  have hsing : (innerCuts B).filter (fun k => ¬ k < β ∧ ¬ β < k) = {β} := by
    ext k
    simp only [mem_filter, mem_singleton, not_lt]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact le_antisymm h2 h1
    · rintro rfl
      exact ⟨hβ, le_rfl, le_rfl⟩
  rw [hsing, sum_singleton, add_comm]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [mem_filter, not_lt]
  constructor
  · rintro ⟨h, -, h2⟩
    exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩
    exact ⟨h, h2.le, h2⟩

/-- A cut outside a block of `H` does not cut it. -/
theorem blocksIn_singleton_of_notMem {H : Finset (Fin n)} {B : Finset (Fin (n + 1))}
    (hB : B ∈ blocks H) {β : Fin n} (hβ : β ∉ innerCuts B) : blocksIn B {β} = {B} := by
  have h : ({β} : Finset (Fin n)) ∩ innerCuts B = ∅ := by
    ext k
    simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
    rintro rfl
    exact hβ
  rw [blocksIn_eq_blocksIn_inter hB, h, blocksIn_empty (nonempty_of_mem_blocksIn hB)]

theorem blocks_empty : blocks (∅ : Finset (Fin n)) = {univ} :=
  blocksIn_empty univ_nonempty

theorem mem_innerCuts_univ (k : Fin n) : k ∈ innerCuts (univ : Finset (Fin (n + 1))) := by
  simp [innerCuts]

theorem blocks_singleton (k : Fin n) : blocks {k} = {lowerPart k univ, upperPart k univ} :=
  blocksIn_singleton (mem_innerCuts_univ k)

/-- With every cut, the blocks are the single points. -/
theorem blocks_univ : blocks (univ : Finset (Fin n)) = univ.image fun i => {i} := by
  ext C
  simp only [mem_blocks, mem_image, mem_univ, true_and]
  refine exists_congr fun i => ?_
  suffices h : univ.filter (Joined (univ : Finset (Fin n)) i) = {i} by rw [h]
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    by_contra hne
    have hlt : min (i : ℕ) j < max (i : ℕ) j := by
      have : (i : ℕ) ≠ j := fun e => hne (Fin.ext e).symm
      omega
    have hk : min (i : ℕ) j < n := by omega
    exact h ⟨min (i : ℕ) j, hk⟩ (mem_univ _) (by unfold Separates; simp; omega)
  · rintro rfl
    exact joined_refl _ _

end MathlibExt.Combinatorics.IntervalCuts
