/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Piercing closed intervals with integer demands

Assign each interval a block of slots starting after the largest total demand strictly
to its left. Intervals sharing a slot intersect pairwise. The supremum of their left
endpoints gives a common point, without requiring a smallest right endpoint to exist.
-/

public section

namespace MathlibExt.Combinatorics.Geometry

open Finset

variable {α I : Type*} [ConditionallyCompleteLinearOrder α]

/-- Let `i` index nonempty closed intervals `[l i, r i]` with natural demands `d i`.
If each finite pairwise disjoint subfamily has total demand at most `N`, there are `N`
point positions and a block of `d i` consecutive positions inside each interval `i`.
The index type need not be finite, and values at different positions may coincide. -/
theorem exists_interval_demand_blocks (l r : I → α) (d : I → ℕ) (N : ℕ)
    (h : ∀ i, l i ≤ r i)
    (pack : ∀ s : Finset I, (s : Set I).PairwiseDisjoint (fun i => Set.Icc (l i) (r i)) →
      ∑ i ∈ s, d i ≤ N) :
    ∃ (p : Fin N → α) (start : I → ℕ), ∀ i, start i + d i ≤ N ∧
      ∀ k : Fin N, start i ≤ k.val → k.val < start i + d i → p k ∈ Set.Icc (l i) (r i) := by
  classical
  let J (i : I) := Set.Icc (l i) (r i)
  let before (i : I) (m : ℕ) := ∃ s : Finset I, (s : Set I).PairwiseDisjoint J ∧
    (∀ j ∈ s, r j < l i) ∧ ∑ j ∈ s, d j = m
  let start (i : I) := Nat.findGreatest (before i) N
  have extend (i : I) : ∃ s : Finset I, (s : Set I).PairwiseDisjoint J ∧
      (∀ j ∈ s, r j ≤ r i) ∧ ∑ j ∈ s, d j = start i + d i := by
    have empty : before i 0 := ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨s, hs, hleft, heq⟩ := Nat.findGreatest_spec (Nat.zero_le N) empty
    have hi : i ∉ s := fun hi => (not_lt.mpr (h i)) (hleft i hi)
    refine ⟨insert i s, ?_, ?_, by rw [sum_insert hi, heq, add_comm]⟩
    · rw [coe_insert]
      change (insert i (s : Set I)).Pairwise (fun a b => Disjoint (J a) (J b))
      rw [Set.pairwise_insert]
      refine ⟨hs, ?_⟩
      intro j hj _
      have hd : Disjoint (J i) (J j) := by
        apply Set.disjoint_left.mpr
        intro a hai haj
        exact (not_lt.mpr hai.1) (lt_of_le_of_lt haj.2 (hleft j hj))
      exact ⟨hd, hd.symm⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact le_rfl
      exact (hleft j hj).le.trans (h i)
  have fits (i : I) : start i + d i ≤ N := by
    obtain ⟨s, hs, _, heq⟩ := extend i
    exact heq ▸ pack s hs
  have order {i j : I} (hij : r i < l j) : start i + d i ≤ start j := by
    obtain ⟨s, hs, hend, heq⟩ := extend i
    by_contra! hgt
    exact Nat.findGreatest_is_greatest (P := before j) hgt (fits i)
      ⟨s, hs, fun a ha => lt_of_le_of_lt (hend a ha) hij, heq⟩
  let A (k : Fin N) := {a : α | ∃ i, start i ≤ k.val ∧ k.val < start i + d i ∧ a = l i}
  refine ⟨fun k => sSup (A k), start, fun i => ⟨fits i, ?_⟩⟩
  intro k hk ht
  have mem : l i ∈ A k := ⟨i, hk, ht, rfl⟩
  have upper : r i ∈ upperBounds (A k) := by
    rintro _ ⟨j, hj, _, rfl⟩
    exact le_of_not_gt fun hij => (not_le.mpr ht) ((order hij).trans hj)
  exact ⟨le_csSup ⟨_, upper⟩ mem, csSup_le ⟨_, mem⟩ upper⟩

/-- A possibly infinite family of nonempty closed intervals in a conditionally complete
linear order can be pierced by `N` points with multiplicities, meeting each demand `d i`,
if and only if every finite pairwise disjoint subfamily has total demand at most `N`.
A hit is counted by position, so repeated points count separately. -/
theorem exists_interval_piercing_iff (l r : I → α) (d : I → ℕ) (N : ℕ)
    (h : ∀ i, l i ≤ r i) :
    (∃ p : Fin N → α, ∀ i, d i ≤ #{k | p k ∈ Set.Icc (l i) (r i)}) ↔
    ∀ s : Finset I, (s : Set I).PairwiseDisjoint (fun i => Set.Icc (l i) (r i)) →
      ∑ i ∈ s, d i ≤ N := by
  constructor
  · rintro ⟨p, hp⟩ s hs
    let hits (i : I) := univ.filter fun k => p k ∈ Set.Icc (l i) (r i)
    have hd : (s : Set I).PairwiseDisjoint hits := by
      intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro k hki hkj
      exact Set.disjoint_left.mp (hs hi hj hij) (mem_filter.mp hki).2 (mem_filter.mp hkj).2
    calc
      _ ≤ ∑ i ∈ s, #(hits i) := sum_le_sum fun i _ => hp i
      _ = #(s.biUnion hits) := (card_biUnion hd).symm
      _ ≤ N := by simpa using card_le_univ (s.biUnion hits)
  · intro pack
    obtain ⟨p, start, hp⟩ := exists_interval_demand_blocks l r d N h pack
    refine ⟨p, fun i => ?_⟩
    let hits := univ.filter fun k => p k ∈ Set.Icc (l i) (r i)
    let slot (k : Fin (d i)) : Fin N :=
      ⟨start i + k.val, lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) (hp i).1⟩
    have mem (k : Fin (d i)) : slot k ∈ hits :=
      mem_filter.mpr ⟨mem_univ _, (hp i).2 (slot k) (Nat.le_add_right _ _)
        (Nat.add_lt_add_left k.isLt _)⟩
    let embed (k : Fin (d i)) : ↥hits := ⟨slot k, mem k⟩
    have inj : Function.Injective embed := by
      intro a b hab
      exact Fin.ext (Nat.add_left_cancel (congrArg (fun t : ↥hits => t.val.val) hab))
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective embed inj

end MathlibExt.Combinatorics.Geometry
