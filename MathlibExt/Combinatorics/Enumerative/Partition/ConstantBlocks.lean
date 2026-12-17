/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.BigOperators

/-!
# Partitions into constant blocks

A *constant block* is a multiset `replicate c x` with `c > 0`. A multiset `P` of constant blocks
is determined by the sizes of its blocks of each value (`group P x`), and conversely a family of
block sizes indexed by `Fin k` gives the multiset of blocks `gather sizes`, with values
`1, …, k`. These are the two directions of the bijections that count partitions into constant
blocks by compositions.
-/

@[expose] public section

namespace MetaMathlibExt.ConstantBlocks

open Multiset

/-- A multiset is a *constant block* if it is `replicate c x` for a value `x` and a size `c > 0`. -/
def IsConstant (b : Multiset ℕ) : Prop :=
  ∃ x c : ℕ, 0 < c ∧ b = replicate c x

/-- For `0 < m`, `replicate m x = replicate l y` exactly when `m = l` and `x = y`. -/
theorem replicate_eq_iff {m l x y : ℕ} (hm : 0 < m) :
    replicate m x = replicate l y ↔ m = l ∧ x = y := by
  constructor
  · intro h
    have hx : x ∈ replicate l y := h ▸ mem_replicate.mpr ⟨hm.ne', rfl⟩
    exact ⟨by simpa only [card_replicate] using congrArg Multiset.card h, eq_of_mem_replicate hx⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The sizes of the blocks of `P` that contain `x`; for constant blocks, those with value `x`. -/
def group (P : Multiset (Multiset ℕ)) (x : ℕ) : Multiset ℕ :=
  (P.filter (x ∈ ·)).map card

/-- For a multiset of constant blocks, `m` is a size in `group P x` exactly when `m > 0` and the
block `replicate m x` belongs to `P`. -/
theorem mem_group {P : Multiset (Multiset ℕ)} {x m : ℕ}
    (hP : ∀ b ∈ P, IsConstant b) : m ∈ group P x ↔ 0 < m ∧ replicate m x ∈ P := by
  constructor
  · intro hm
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hm
    obtain ⟨hb, hx⟩ := mem_filter.mp hb
    obtain ⟨y, l, hl, rfl⟩ := hP b hb
    obtain rfl := eq_of_mem_replicate hx
    simpa only [card_replicate] using And.intro hl hb
  · rintro ⟨hm, hb⟩
    exact mem_map.mpr ⟨_, mem_filter.mpr ⟨hb, mem_replicate.mpr ⟨hm.ne', rfl⟩⟩,
      card_replicate _ _⟩

/-- Rebuild a multiset of constant blocks from their sizes: the block sizes `sizes i` give blocks
with value `i + 1`. -/
def gather {k : ℕ} (sizes : Fin k → Multiset ℕ) : Multiset (Multiset ℕ) :=
  (↑(List.finRange k) : Multiset (Fin k)).bind fun i =>
    (sizes i).map fun m => replicate m (i.val + 1)

/-- The blocks of `gather sizes` are the `replicate m (i + 1)` with `m ∈ sizes i`. -/
theorem mem_gather {k : ℕ} {sizes : Fin k → Multiset ℕ} {b : Multiset ℕ} :
    b ∈ gather sizes ↔ ∃ i, ∃ m ∈ sizes i, replicate m (i.val + 1) = b := by
  simp [gather]

/-- If all sizes are positive, every block of `gather sizes` is constant. -/
theorem gather_constant {k : ℕ} {sizes : Fin k → Multiset ℕ}
    (hpos : ∀ i m, m ∈ sizes i → 0 < m) : ∀ b ∈ gather sizes, IsConstant b := by
  intro b hb
  obtain ⟨i, m, hm, rfl⟩ := mem_gather.mp hb
  exact ⟨_, _, hpos i m hm, rfl⟩

/-- The total size of `gather sizes` is the sum of all the sizes. -/
theorem card_join_gather {k : ℕ} (sizes : Fin k → Multiset ℕ) :
    (gather sizes).join.card = (List.ofFn fun i => (sizes i).sum).sum := by
  simp only [gather, card_join, map_bind, sum_bind, map_map, Function.comp_apply,
    card_replicate, map_id', map_coe, sum_coe, List.ofFn_eq_map]

/-- If all sizes are positive and no `sizes i` is empty, the values used by `gather sizes` are
exactly `1, …, k`. -/
theorem support_gather {k : ℕ} {sizes : Fin k → Multiset ℕ}
    (hpos : ∀ i m, m ∈ sizes i → 0 < m) (hne : ∀ i, sizes i ≠ 0) :
    (gather sizes).join.toFinset = Finset.Icc 1 k := by
  ext x
  rw [mem_toFinset, mem_join, Finset.mem_Icc]
  constructor
  · rintro ⟨b, hb, hx⟩
    obtain ⟨i, m, _, rfl⟩ := mem_gather.mp hb
    obtain rfl := eq_of_mem_replicate hx
    have := i.isLt
    omega
  · intro hx
    let i : Fin k := ⟨x - 1, by omega⟩
    have hi : i.val + 1 = x := by dsimp [i]; omega
    obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero (hne i)
    exact ⟨_, mem_gather.mpr ⟨i, m, hm, rfl⟩, mem_replicate.mpr ⟨(hpos i m hm).ne', hi.symm⟩⟩

end MetaMathlibExt.ConstantBlocks
