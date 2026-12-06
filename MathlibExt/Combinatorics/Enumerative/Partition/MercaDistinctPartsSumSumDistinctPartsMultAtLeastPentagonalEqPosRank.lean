/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Sort

/-!
# Pentagonal sum of `s_m` and positive rank

This module proves `sumDistinctPartsMultAtLeast_pentagonal_eq_posRank`: the pentagonal sum of
`s_m` equals the positive-rank weighted sum. Merca's identity for `s_m` rewrites the left side
as a double sum over pentagonal shifts and part sizes; a sign-reversing involution on states
graded by upper pentagonal numbers gives the pentagonal recurrence for negative-rank
partitions, moved to positive rank by conjugation symmetry; swapping the sums gives the
identity.

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Theorem 9 (ii).
-/

namespace MetaMathlibExt

open Finset

namespace MercaPentagonalTall

-- Pentagonal offsets `g j = j * (3 * j + 1) / 2` (upper generalized pentagonal numbers).
-- States are pairs `(j, xs)` graded by `xs.sum + g j`; the involution `step` moves between
-- levels `j` and `j + 1`, transferring `g (j+1) - g j = 3 * j + 2` cells. Level `0` holds
-- exactly the partitions of negative Dyson rank, so the signed count gives the pentagonal
-- recurrence for them. The branch goes up when the list is long (`head + 3 * j + 1 ≤ length`,
-- which at `j = 0` is exactly negative rank), so `up` never underflows on reachable states.

private def offset (j : Nat) : Nat := j * (3 * j + 1) / 2

private theorem offset_succ (j : Nat) : offset (j + 1) = offset j + (3 * j + 2) := by
  have h : (j + 1) * (3 * (j + 1) + 1) = j * (3 * j + 1) + 2 * (3 * j + 2) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  unfold offset
  rw [h]
  omega

private def tallLower (xs : List Nat) : List Nat :=
  (xs.filter (fun a => decide (2 ≤ a))).map (fun a => a - 1)

private theorem tallLower_ones (k : Nat) : tallLower (List.replicate k 1) = [] := by
  have hneg : ¬(fun a => decide (2 ≤ a)) 1 = true := by simp
  have hnil : List.filter (fun a => decide (2 ≤ a)) (List.replicate k 1) = [] :=
    List.filter_replicate_of_neg hneg
  simp only [tallLower, hnil, List.map_nil]

private theorem tallAllOnes (xs : List Nat) (b : xs.headD 0 ≤ 1)
    (pos : ∀ x ∈ xs, 0 < x) (ord : xs.Pairwise fun a b => b ≤ a) :
    xs = List.replicate xs.length 1 := by
  apply List.eq_replicate_of_mem
  intro x hx
  have hp := pos x hx
  have hxa : x ≤ xs.headD 0 := by
    cases xs with
    | nil => simp at hx
    | cons a as =>
        rcases List.mem_cons.mp hx with e | m
        · exact Nat.le_of_eq e
        · exact (List.pairwise_cons.mp ord).1 x m
  omega

private def up (j : Nat) (xs : List Nat) : List Nat :=
  let a := xs.length - (3 * j + 2)
  if a = 0 then tallLower xs else a :: tallLower xs

private def down (j : Nat) (xs : List Nat) : List Nat :=
  xs.tail.map Nat.succ ++ List.replicate (xs.headD 0 + (3 * j - 1) - xs.tail.length) 1

private def step (j : Nat) (xs : List Nat) : Nat × List Nat :=
  if xs.headD 0 + 3 * j + 1 ≤ xs.length then (j + 1, up j xs) else (j - 1, down j xs)

private theorem down_length (j : Nat) (xs : List Nat)
    (enough : xs.tail.length ≤ xs.headD 0 + (3 * j - 1)) :
    (down j xs).length = xs.headD 0 + (3 * j - 1) := by
  simp only [down, List.length_append, List.length_map, List.length_replicate]
  omega

private theorem up_down (j : Nat) (xs : List Nat) (hj : 1 ≤ j)
    (enough : xs.tail.length ≤ xs.headD 0 + (3 * j - 1)) (pos : ∀ x ∈ xs, 0 < x) :
    up (j - 1) (down j xs) = xs := by
  have hlead : (down j xs).length - (3 * (j - 1) + 2) = xs.headD 0 := by
    rw [down_length j xs enough]
    omega
  have htail : ∀ x ∈ xs.tail, 0 < x := fun x hx => pos x (List.mem_of_mem_tail hx)
  have hlower : tallLower (down j xs) = xs.tail := by
    have hkeep : List.filter (fun x => decide (2 ≤ x.succ)) xs.tail = xs.tail := by
      rw [List.filter_eq_self]
      intro x hx
      have hxpos := htail x hx
      simp
      omega
    have hneg1 : ¬(fun a => decide (2 ≤ a)) 1 = true := by simp
    have hdrop : List.filter (fun a => decide (2 ≤ a))
        (List.replicate (xs.headD 0 + (3 * j - 1) - xs.tail.length) 1) = [] :=
      List.filter_replicate_of_neg hneg1
    have hfun : (fun a : Nat => a.succ - 1) = id := funext fun a => Nat.add_sub_cancel a 1
    simp only [down, tallLower, List.filter_append, List.filter_map, hkeep, hdrop,
      List.append_nil, List.map_map, Function.comp_def, hfun, List.map_id]
  simp only [up, hlead, hlower]
  cases xs with
  | nil => simp
  | cons a as =>
      have ha : a ≠ 0 := Nat.ne_of_gt (pos a (by simp))
      simp [ha]

private theorem down_up (j : Nat) (xs : List Nat) (enough : 3 * j + 2 ≤ xs.length)
    (branch : xs.headD 0 + 3 * j + 1 ≤ xs.length)
    (pos : ∀ x ∈ xs, 0 < x) (ord : xs.Pairwise fun a b => b ≤ a) :
    down (j + 1) (up j xs) = xs := by
  have hrestore : (tallLower xs).map Nat.succ ++
      List.replicate (xs.length - (tallLower xs).length) 1 = xs := by
    clear enough branch
    induction xs with
    | nil => rfl
    | cons a as ih =>
        by_cases ha : 2 ≤ a
        · have htail : ∀ x ∈ as, 0 < x := fun x hx => pos x (List.mem_cons_of_mem a hx)
          have hs : (a - 1).succ = a := by omega
          have hn : as.length + 1 - ((tallLower as).length + 1) =
              as.length - (tallLower as).length := by omega
          have hcon : tallLower (a :: as) = (a - 1) :: tallLower as := by
            simp [tallLower, ha]
          rw [hcon]
          simp only [List.map_cons, List.length_cons, hs, hn, List.cons_append]
          rw [ih htail (List.pairwise_cons.mp ord).2]
        · have hl : (a :: as).headD 0 ≤ 1 := by change a ≤ 1; omega
          have he := tallAllOnes (a :: as) hl pos ord
          have hz : tallLower (a :: as) = [] := he ▸ tallLower_ones _
          simpa only [hz, List.map_nil, List.length_nil, Nat.sub_zero, List.nil_append] using
            he.symm
  by_cases hz : xs.length - (3 * j + 2) = 0
  · have hb : xs.headD 0 ≤ 1 := by omega
    have hr := tallAllOnes xs hb pos ord
    have hl : tallLower xs = [] := hr ▸ tallLower_ones _
    have hu : up j xs = [] := by simp only [up, ite_eq_left hz, hl]
    have he2 : xs.length = 3 * (j + 1) - 1 := by omega
    rw [hu, down]
    simpa only [List.tail_nil, List.map_nil, List.nil_append, List.headD_nil, Nat.zero_add,
      List.length_nil, Nat.sub_zero, ← he2] using hr.symm
  · unfold up
    rw [ite_eq_right hz]
    have hlen : xs.length - (3 * j + 2) + (3 * (j + 1) - 1) = xs.length := by omega
    simpa only [down, List.tail_cons, List.headD_cons, hlen] using hrestore

private theorem up_sum (j : Nat) (xs : List Nat) (h : 3 * j + 2 ≤ xs.length)
    (pos : ∀ a ∈ xs, 0 < a) : (up j xs).sum + (3 * j + 2) = xs.sum := by
  have hsum : (tallLower xs).sum + xs.length = xs.sum := by
    clear h
    induction xs with
    | nil => rfl
    | cons a as ih =>
        have hp := pos a (by simp)
        have hk := ih (fun x hx => pos x (List.mem_cons_of_mem a hx))
        by_cases h2 : 2 ≤ a
        · have hcon : tallLower (a :: as) = (a - 1) :: tallLower as := by
            simp [tallLower, h2]
          rw [hcon]
          simp only [List.sum_cons, List.length_cons]
          omega
        · have hdrop : tallLower (a :: as) = tallLower as := by
            simp [tallLower, h2]
          rw [hdrop]
          simp only [List.sum_cons, List.length_cons]
          omega
  by_cases hz : xs.length - (3 * j + 2) = 0
  · simp only [up, ite_eq_left hz]
    omega
  · simp only [up, ite_eq_right hz, List.sum_cons]
    omega

private theorem down_sum (j : Nat) (xs : List Nat)
    (h : xs.tail.length ≤ xs.headD 0 + (3 * j - 1)) :
    (down j xs).sum = xs.sum + (3 * j - 1) := by
  have head_tail : xs.headD 0 + xs.tail.sum = xs.sum := by cases xs <;> rfl
  have hmap (ys : List Nat) : (ys.map Nat.succ).sum = ys.sum + ys.length := by
    have hsucc : Nat.succ = fun x : Nat => x + 1 := rfl
    rw [hsucc, List.sum_map_add]
    have hid : List.map (fun x : Nat => x) ys = ys := List.map_id ys
    have hconst : List.map (fun x : Nat => 1) ys = List.replicate ys.length 1 := List.map_const
    rw [hid, hconst, List.sum_replicate]
    simp
  have hrep (n : Nat) : (List.replicate n 1).sum = n := by
    simp [List.sum_replicate]
  simp only [down, List.sum_append, hmap, hrep]
  omega

private theorem up_grade (j : Nat) (xs : List Nat) (h : 3 * j + 2 ≤ xs.length)
    (pos : ∀ a ∈ xs, 0 < a) : (up j xs).sum + offset (j + 1) = xs.sum + offset j := by
  have hs := up_sum j xs h pos
  rw [offset_succ]
  omega

private theorem down_grade (j : Nat) (xs : List Nat) (hj : 1 ≤ j)
    (h : xs.tail.length ≤ xs.headD 0 + (3 * j - 1)) :
    (down j xs).sum + offset (j - 1) = xs.sum + offset j := by
  have hs := down_sum j xs h
  have hgrade := offset_succ (j - 1)
  rw [Nat.sub_add_cancel hj] at hgrade
  omega

private theorem up_enough (j : Nat) (xs : List Nat)
    (branch : xs.headD 0 + 3 * j + 1 ≤ xs.length)
    (pos : ∀ a ∈ xs, 0 < a) : 3 * j + 2 ≤ xs.length := by
  cases xs with
  | nil => simp at branch
  | cons a as =>
      have ha := pos a (by simp)
      change a + 3 * j + 1 ≤ (a :: as).length at branch
      omega

private theorem down_enough (j : Nat) (xs : List Nat)
    (branch : ¬xs.headD 0 + 3 * j + 1 ≤ xs.length) :
    xs.tail.length ≤ xs.headD 0 + (3 * j - 1) := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons a as =>
      change ¬a + 3 * j + 1 ≤ as.length + 1 at branch
      change as.length ≤ a + (3 * j - 1)
      omega

private theorem up_pos (j : Nat) (xs : List Nat) : ∀ y ∈ up j xs, 0 < y := by
  intro y hy
  have hmem (p : Nat) (h : p ∈ tallLower xs) : 0 < p := by
    simp only [tallLower, List.mem_map, List.mem_filter] at h
    obtain ⟨a, ⟨-, hdec⟩, rfl⟩ := h
    simp at hdec
    omega
  by_cases hz : xs.length - (3 * j + 2) = 0
  · simp only [up, ite_eq_left hz] at hy
    exact hmem y hy
  · simp only [up, ite_eq_right hz, List.mem_cons] at hy
    rcases hy with e | m
    · omega
    · exact hmem y m

private theorem up_order (j : Nat) (xs : List Nat)
    (branch : xs.headD 0 + 3 * j + 1 ≤ xs.length)
    (ord : xs.Pairwise fun a b => b ≤ a) : (up j xs).Pairwise fun a b => b ≤ a := by
  have hpair : (tallLower xs).Pairwise fun a b => b ≤ a := by
    have hflt : (xs.filter (fun a => decide (2 ≤ a))).Pairwise fun a b => b ≤ a :=
      List.pairwise_filter.mpr (List.Pairwise.imp (fun r _ _ => r) ord)
    simp only [tallLower, List.pairwise_map]
    exact hflt.imp fun h => Nat.sub_le_sub_right h 1
  by_cases hz : xs.length - (3 * j + 2) = 0
  · simp only [up, ite_eq_left hz]
    exact hpair
  · simp only [up, ite_eq_right hz, List.pairwise_cons]
    refine ⟨fun y hy => ?_, hpair⟩
    simp only [tallLower, List.mem_map, List.mem_filter] at hy
    obtain ⟨a, ⟨ha, hdec⟩, rfl⟩ := hy
    simp at hdec
    have hmax : a ≤ xs.headD 0 := by
      cases xs with
      | nil => simp at ha
      | cons x ys =>
          rcases List.mem_cons.mp ha with e | m
          · exact Nat.le_of_eq e
          · exact (List.pairwise_cons.mp ord).1 a m
    omega

private theorem down_next_branch (j : Nat) (xs : List Nat) (hj : 1 ≤ j)
    (ord : xs.Pairwise fun a b => b ≤ a)
    (enough : xs.tail.length ≤ xs.headD 0 + (3 * j - 1)) :
    (down j xs).headD 0 + 3 * (j - 1) + 1 ≤ (down j xs).length := by
  rw [down_length j xs enough]
  have hbound : (down j xs).headD 0 ≤ xs.headD 0 + 1 := by
    have hle : ∀ y ∈ down j xs, y ≤ xs.headD 0 + 1 := by
      intro y hy
      simp only [down, List.mem_append, List.mem_map, List.mem_replicate] at hy
      rcases hy with ⟨a, ha, rfl⟩ | ⟨-, rfl⟩
      · have h0 : a ≤ xs.headD 0 := by
          cases xs with
          | nil => simp at ha
          | cons x ys =>
              rcases List.mem_cons.mp (List.mem_of_mem_tail ha) with e | m
              · exact Nat.le_of_eq e
              · exact (List.pairwise_cons.mp ord).1 a m
        omega
      · omega
    have head_le (ys : List Nat) (hb : ∀ y ∈ ys, y ≤ xs.headD 0 + 1) :
        ys.headD 0 ≤ xs.headD 0 + 1 := by
      cases ys with
      | nil => exact Nat.zero_le _
      | cons b bs => exact hb b (by simp)
    exact head_le _ hle
  omega

private theorem up_next_branch (j : Nat) (xs : List Nat)
    (branch : xs.headD 0 + 3 * j + 1 ≤ xs.length)
    (pos : ∀ x ∈ xs, 0 < x) (ord : xs.Pairwise fun a b => b ≤ a) :
    ¬(up j xs).headD 0 + 3 * (j + 1) + 1 ≤ (up j xs).length := by
  have enough := up_enough j xs branch pos
  have hlen : (tallLower xs).length ≤ xs.length := by
    simp only [tallLower, List.length_map]
    exact List.length_filter_le _ _
  by_cases hz : xs.length - (3 * j + 2) = 0
  · have hb : xs.headD 0 ≤ 1 := by omega
    have hr := tallAllOnes xs hb pos ord
    have h : tallLower xs = [] := hr ▸ tallLower_ones _
    simp only [up, ite_eq_left hz, h, List.headD_nil, List.length_nil]
    omega
  · simp only [up, ite_eq_right hz, List.headD_cons, List.length_cons]
    omega

private def allowed (j : Nat) (xs : List Nat) : Prop :=
  (∀ x ∈ xs, 0 < x) ∧ (xs.Pairwise fun a b => b ≤ a) ∧ (j = 0 → xs.headD 0 + 1 ≤ xs.length)

private theorem step_graded_involution (j : Nat) (xs : List Nat) (v : allowed j xs) :
    allowed (step j xs).1 (step j xs).2 ∧
    (step j xs).2.sum + offset (step j xs).1 = xs.sum + offset j ∧
    step (step j xs).1 (step j xs).2 = (j, xs) ∧ (step j xs).1 % 2 ≠ j % 2 := by
  obtain ⟨pos, ord, z⟩ := v
  by_cases b : xs.headD 0 + 3 * j + 1 ≤ xs.length
  · have enough := up_enough j xs b pos
    simp only [step, ite_eq_left b, ite_eq_right (up_next_branch j xs b pos ord)]
    refine ⟨⟨up_pos j xs, up_order j xs b ord, fun h => by omega⟩,
      up_grade j xs enough pos, ?_, by omega⟩
    rw [down_up j xs enough b pos ord, Nat.add_sub_cancel]
  · have hj : 1 ≤ j := by
      by_cases h0 : j = 0
      · have h1 := z h0
        omega
      · omega
    have enough := down_enough j xs b
    have next := down_next_branch j xs hj ord enough
    have hdownpos : ∀ y ∈ down j xs, 0 < y := by
      intro y hy
      simp only [down, List.mem_append, List.mem_map] at hy
      rcases hy with ⟨a, -, rfl⟩ | hrep
      · omega
      · have heq := (List.mem_replicate.mp hrep).2
        omega
    have hdownord : (down j xs).Pairwise fun a b => b ≤ a := by
      have htail : xs.tail.Pairwise fun a b => b ≤ a := by
        cases xs with
        | nil => exact List.Pairwise.nil
        | cons x ys => exact (List.pairwise_cons.mp ord).2
      simp only [down, List.pairwise_append, List.pairwise_map, List.pairwise_replicate]
      refine ⟨htail.imp (fun h => Nat.succ_le_succ h), Or.inr (by decide), ?_⟩
      intro a ha b hb
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨-, rfl⟩ := List.mem_replicate.mp hb
      omega
    simp only [step, ite_eq_right b, ite_eq_left next]
    refine ⟨⟨hdownpos, hdownord, fun h => ?_⟩,
      down_grade j xs hj enough, ?_, by omega⟩
    · omega
    · rw [up_down j xs hj enough pos, Nat.sub_add_cancel hj]

private theorem rank_iff_head {k : ℕ} (p : Nat.Partition k) :
    dysonRank p < 0 ↔ (p.parts.sort (fun a b => b ≤ a)).headD 0 + 1 ≤
      (p.parts.sort (fun a b => b ≤ a)).length := by
  have hcard : (p.parts.sort (fun a b => b ≤ a)).length = p.parts.card :=
    Multiset.length_sort _
  have hsup : p.parts.sup = (p.parts.sort (fun a b => b ≤ a)).headD 0 := by
    apply le_antisymm
    · refine Multiset.sup_le.mpr fun a ha => ?_
      have hpair := Multiset.pairwise_sort p.parts (fun a b => b ≤ a)
      have hmem : a ∈ p.parts.sort (fun a b => b ≤ a) := (Multiset.mem_sort _).mpr ha
      cases hsort : p.parts.sort (fun a b => b ≤ a) with
      | nil => simp [hsort] at hmem
      | cons x ys =>
          have hmem' : a ∈ x :: ys := hsort ▸ hmem
          have hpair' : (x :: ys).Pairwise fun a b => b ≤ a := hsort ▸ hpair
          rcases List.mem_cons.mp hmem' with e | m
          · exact Nat.le_of_eq e
          · exact (List.pairwise_cons.mp hpair').1 a m
    · cases hsort : p.parts.sort (fun a b => b ≤ a) with
      | nil => exact Nat.zero_le _
      | cons x ys =>
          have hmem : x ∈ p.parts.sort (fun a b => b ≤ a) := by simp [hsort]
          exact Multiset.le_sup ((Multiset.mem_sort _).mp hmem)
  rw [dysonRank, hsup, ← hcard]
  omega

private noncomputable def bin (n j : ℕ) : Finset (ℕ × List ℕ) := by
  classical
  exact if offset j ≤ n then
    ((Finset.univ : Finset (Nat.Partition (n - offset j))).filter
      (fun p => j = 0 → dysonRank p < 0)).image
        (fun p => (j, p.parts.sort (fun a b => b ≤ a)))
    else ∅

private theorem tallMemStates (n : ℕ) (a : ℕ × List ℕ) :
    a ∈ (Finset.range (n + 1)).biUnion (bin n) ↔
    allowed a.1 a.2 ∧ a.2.sum + offset a.1 = n := by
  classical
  simp only [Finset.mem_biUnion, Finset.mem_range_succ_iff]
  constructor
  · rintro ⟨j, -, hmem⟩
    have hbin : a.1 = j ∧ allowed j a.2 ∧ a.2.sum + offset j = n := by
      by_cases hle : offset j ≤ n
      · simp only [bin, ite_eq_left hle, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hmem
        obtain ⟨p, hr, rfl⟩ := hmem
        have hpos : ∀ x ∈ p.parts.sort (fun a b => b ≤ a), 0 < x := by
          intro x hx
          exact p.parts_pos ((Multiset.mem_sort _).mp hx)
        have hord : (p.parts.sort (fun a b => b ≤ a)).Pairwise fun a b => b ≤ a :=
          Multiset.pairwise_sort _ _
        have hsum : (p.parts.sort (fun a b => b ≤ a)).sum = n - offset j := by
          rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
        refine ⟨rfl, ⟨hpos, hord, fun h0 => (rank_iff_head p).mp (hr h0)⟩, ?_⟩
        change (p.parts.sort (fun a b => b ≤ a)).sum + offset j = n
        rw [hsum]
        omega
      · simp only [bin, ite_eq_right hle, Finset.notMem_empty] at hmem
    obtain ⟨rfl, hall, hgrade⟩ := hbin
    exact ⟨hall, hgrade⟩
  · rintro ⟨hall, hgrade⟩
    have hsmall : a.1 ≤ offset a.1 := by
      cases a.1 with
      | zero => exact Nat.zero_le _
      | succ t =>
          have key : (t + 1) * 2 ≤ (t + 1) * (3 * (t + 1) + 1) :=
            Nat.mul_le_mul_left (t + 1) (by omega)
          calc t + 1 = (t + 1) * 2 / 2 :=
              (Nat.mul_div_cancel (t + 1) (by decide : 0 < 2)).symm
            _ ≤ (t + 1) * (3 * (t + 1) + 1) / 2 := Nat.div_le_div_right key
            _ = offset (t + 1) := rfl
    have hle : a.1 ≤ n := by omega
    have hle' : offset a.1 ≤ n := by omega
    refine ⟨a.1, hle, ?_⟩
    simp only [bin, ite_eq_left hle', Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    obtain ⟨hpos, hord, hz⟩ := hall
    have hs : a.2.sum = n - offset a.1 := by omega
    have esort : ((a.2 : Multiset ℕ).sort (fun a b => b ≤ a)) = a.2 := by
      rw [Multiset.coe_sort]
      exact List.mergeSort_eq_self _ hord
    let μ : Nat.Partition (n - offset a.1) :=
      { parts := a.2,
        parts_pos := fun hx => hpos _ (Multiset.mem_coe.mp hx),
        parts_sum := (Multiset.sum_coe _).trans hs }
    refine ⟨μ, fun h0 => (rank_iff_head _).mpr ?_, ?_⟩
    · change ((a.2 : Multiset ℕ).sort (fun a b => b ≤ a)).headD 0 + 1 ≤
        ((a.2 : Multiset ℕ).sort (fun a b => b ≤ a)).length
      rw [esort]
      exact hz h0
    · change (a.1, ((a.2 : Multiset ℕ).sort (fun a b => b ≤ a))) = a
      rw [esort]

private theorem signed_states (n : ℕ) :
    ∑ a ∈ (Finset.range (n + 1)).biUnion (bin n), (-1 : ℤ) ^ a.1 = 0 := by
  classical
  refine Finset.sum_involution (fun a _ => step a.1 a.2) ?_ ?_ ?_ ?_
  · intro a ha
    rcases a with ⟨j, xs⟩
    obtain ⟨h, _⟩ := (tallMemStates n (j, xs)).mp ha
    change allowed j xs at h
    by_cases b : xs.headD 0 + 3 * j + 1 ≤ xs.length
    · simp only [step, ite_eq_left b, pow_succ, mul_neg, mul_one, add_neg_cancel]
    · obtain ⟨_, _, z⟩ := h
      have hj : 1 ≤ j := by
        by_cases e : j = 0
        · have h0 := z e
          omega
        · omega
      have he := pow_succ (-1 : ℤ) (j - 1)
      rw [Nat.sub_add_cancel hj] at he
      simp only [step, ite_eq_right b, he, mul_neg, mul_one, neg_add_cancel]
  · intro a ha _ e
    have t := (step_graded_involution a.1 a.2 ((tallMemStates n a).mp ha).1).2.2.2
    exact t (congrArg (fun p : ℕ × List ℕ => p.1 % 2) e)
  · intro a ha
    obtain ⟨h, g⟩ := (tallMemStates n a).mp ha
    obtain ⟨v, e, _, _⟩ := step_graded_involution a.1 a.2 h
    exact (tallMemStates n _).mpr ⟨v, e.trans g⟩
  · intro a ha
    exact (step_graded_involution a.1 a.2 ((tallMemStates n a).mp ha).1).2.2.1

private theorem sum_bin (n j : ℕ) : (∑ a ∈ bin n j, (-1 : ℤ) ^ a.1) =
    if offset j ≤ n then (-1 : ℤ) ^ j *
      ((Finset.univ.filter fun p : Nat.Partition (n-offset j) => j = 0 → dysonRank p < 0).card : ℤ)
    else 0 := by
  classical
  by_cases h : offset j ≤ n
  · simp only [bin, ite_eq_left h]
    rw [Finset.sum_image]
    · change (∑ _x ∈ Finset.univ.filter
        (fun p : Nat.Partition (n - offset j) => j = 0 → dysonRank p < 0), (-1 : ℤ) ^ j) = _
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    · intro x _ y _ e
      have hsort : x.parts.sort (fun a b => b ≤ a) = y.parts.sort (fun a b => b ≤ a) :=
        congrArg Prod.snd e
      apply Nat.Partition.ext
      simpa only [Multiset.sort_eq] using
        congrArg (fun xs : List ℕ => (xs : Multiset ℕ)) hsort
  · simp only [bin, ite_eq_right h, Finset.sum_empty]

private theorem tall_card_eq_signed_sum (n : ℕ) :
    ((Finset.univ.filter fun p : Nat.Partition n => dysonRank p < 0).card : ℤ) =
      ∑ j ∈ (Finset.Icc 1 n).filter (fun j => offset j ≤ n),
        (-1 : ℤ) ^ (j + 1) * (Fintype.card (Nat.Partition (n - offset j)) : ℤ) := by
  classical
  let s := (Finset.range (n + 1)).filter (fun j => offset j ≤ n)
  let f (j : ℕ) : ℤ := (-1 : ℤ) ^ j *
    ((Finset.univ.filter fun p : Nat.Partition (n - offset j) => j = 0 → dysonRank p < 0).card : ℤ)
  let t := (Finset.Icc 1 n).filter (fun j => offset j ≤ n)
  let g (j : ℕ) : ℤ := (-1 : ℤ) ^ j * (Fintype.card (Nat.Partition (n - offset j)) : ℤ)
  have hdisjoint : ((Finset.range (n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (bin n) := by
    intro i _ j _ h
    refine Finset.disjoint_left.mpr fun x hi hj => h ?_
    have hi' : x.1 = i := by
      by_cases hle : offset i ≤ n
      · simp only [bin, ite_eq_left hle, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hi
        obtain ⟨p, -, heq⟩ := hi
        exact (congrArg Prod.fst heq).symm
      · simp only [bin, ite_eq_right hle, Finset.notMem_empty] at hi
    have hj' : x.1 = j := by
      by_cases hle : offset j ≤ n
      · simp only [bin, ite_eq_left hle, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hj
        obtain ⟨p, -, heq⟩ := hj
        exact (congrArg Prod.fst heq).symm
      · simp only [bin, ite_eq_right hle, Finset.notMem_empty] at hj
    exact hi'.symm.trans hj'
  have hsum := signed_states n
  rw [Finset.sum_biUnion hdisjoint] at hsum
  simp_rw [sum_bin] at hsum
  change (∑ j ∈ Finset.range (n + 1), if offset j ≤ n then f j else 0) = 0 at hsum
  rw [← Finset.sum_filter] at hsum
  change ∑ j ∈ s, f j = 0 at hsum
  have h0 : 0 ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), (show offset 0 ≤ n from Nat.zero_le n)⟩
  have hs : s.erase 0 = t := by
    ext j
    simp only [s, t, Finset.mem_erase, Finset.mem_filter, Finset.mem_range_succ_iff, Finset.mem_Icc]
    omega
  have hrest : ∑ j ∈ s.erase 0, f j = ∑ j ∈ t, g j := by
    rw [hs]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : j ≠ 0 := by
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      omega
    simp [f, g, hj0]
  have hz : f 0 = ((Finset.univ.filter fun p : Nat.Partition n => dysonRank p < 0).card : ℤ) := by
    simp only [f, pow_zero, one_mul, true_implies]
    apply congrArg (fun a : Finset (Nat.Partition n) => (a.card : ℤ))
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change dysonRank p < 0 ↔
      (show Nat.Partition n from p) ∈ Finset.univ.filter
        (fun q : Nat.Partition n => dysonRank q < 0)
    constructor
    · intro hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    · intro hp
      exact (Finset.mem_filter.mp hp).2
  rw [← Finset.add_sum_erase s f h0, hz, hrest] at hsum
  calc
    _ = -(∑ j ∈ t, g j) := by omega
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [g, pow_succ]

end MercaPentagonalTall

-- Conjugation negates Dyson's rank: transposing the Young diagram exchanges the number of
-- parts with the largest part. Hence negative-rank and positive-rank partitions are
-- equinumerous, moving the pentagonal recurrence to positive rank.

private theorem rowLen_zero_eq_headD_rowLens (μ : YoungDiagram) :
    μ.rowLen 0 = μ.rowLens.headD 0 := by
  cases h : μ.rowLens with
  | nil =>
      have hc : μ.colLen 0 = 0 := by
        calc μ.colLen 0 = μ.rowLens.length := YoungDiagram.length_rowLens.symm
          _ = [].length := by rw [h]
          _ = 0 := List.length_nil
      have hempty : (0, 0) ∉ μ := by
        rw [YoungDiagram.mem_iff_lt_colLen]
        omega
      have h0 : μ.rowLen 0 = 0 := by
        by_contra hpos
        have hpos' : 0 < μ.rowLen 0 := by omega
        exact hempty (YoungDiagram.mem_iff_lt_rowLen.mpr hpos')
      simp [h0]
  | cons a as =>
      have hlen : 0 < μ.rowLens.length := by rw [h]; exact Nat.zero_lt_succ _
      have key : ∀ (l : List ℕ) (hlen' : 0 < l.length), l = μ.rowLens →
          l[0]'hlen' = μ.rowLen 0 := by
        intro l hlen' hl
        subst hl
        exact YoungDiagram.get_rowLens
      have hg := key (a :: as) (by rw [← h]; exact hlen) h.symm
      have e : a = μ.rowLen 0 := hg
      exact e.symm

private theorem sup_coe_of_sortedGE (l : List ℕ) (h : l.SortedGE) :
    (l : Multiset ℕ).sup = l.headD 0 := by
  cases l with
  | nil =>
      rw [show (([] : List ℕ) : Multiset ℕ) = 0 from rfl, Multiset.sup_zero]
      rfl
  | cons a as =>
      have hpair : (a :: as).Pairwise (· ≥ ·) := List.sortedGE_iff_pairwise.mp h
      have hle : ∀ b ∈ ((as : List ℕ) : Multiset ℕ), b ≤ a := by
        intro b hb
        have hmem : b ∈ as := Multiset.mem_coe.mp hb
        exact (List.pairwise_cons.mp hpair).1 b hmem
      have hsup : ((as : List ℕ) : Multiset ℕ).sup ≤ a := Multiset.sup_le.mpr hle
      have hcoe : (((a :: as : List ℕ)) : Multiset ℕ) = a ::ₘ ((as : List ℕ) : Multiset ℕ) := rfl
      rw [hcoe, Multiset.sup_cons]
      change a ⊔ ((as : List ℕ) : Multiset ℕ).sup = a
      exact le_antisymm (sup_le (le_refl a) hsup) le_sup_left

private theorem card_conjugate_eq_sup {n : ℕ} (μ : Nat.Partition n) :
    μ.conjugate.parts.card = μ.parts.sup := by
  have hparts : μ.conjugate.parts =
      (((YoungDiagram.ofPartition μ).transpose.rowLens : List ℕ) : Multiset ℕ) := rfl
  rw [hparts, Multiset.coe_card, YoungDiagram.length_rowLens,
    YoungDiagram.colLen_transpose, rowLen_zero_eq_headD_rowLens,
    YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  have hsup : (((μ.parts.sort (· ≥ ·) : List ℕ)) : Multiset ℕ).sup =
      (μ.parts.sort (· ≥ ·)).headD 0 :=
    sup_coe_of_sortedGE _ ((Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE)
  rw [Multiset.sort_eq] at hsup
  exact hsup.symm

private theorem sup_conjugate_eq_card {n : ℕ} (μ : Nat.Partition n) :
    μ.conjugate.parts.sup = μ.parts.card := by
  have hparts : μ.conjugate.parts =
      (((YoungDiagram.ofPartition μ).transpose.rowLens : List ℕ) : Multiset ℕ) := rfl
  rw [hparts]
  have hsup : ((((YoungDiagram.ofPartition μ).transpose.rowLens : List ℕ)) : Multiset ℕ).sup =
      ((YoungDiagram.ofPartition μ).transpose.rowLens).headD 0 :=
    sup_coe_of_sortedGE _ (YoungDiagram.rowLens_sorted _)
  rw [hsup, ← rowLen_zero_eq_headD_rowLens, YoungDiagram.rowLen_transpose,
    ← YoungDiagram.length_rowLens, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    Multiset.length_sort]

private theorem dysonRank_conjugate {n : ℕ} (μ : Nat.Partition n) :
    dysonRank μ.conjugate = -dysonRank μ := by
  simp only [dysonRank, sup_conjugate_eq_card, card_conjugate_eq_sup]
  omega

private theorem card_negRank_eq_card_posRank (n : ℕ) :
    (Finset.univ.filter fun μ : Nat.Partition n => dysonRank μ < 0).card =
    (Finset.univ.filter fun μ : Nat.Partition n => 0 < dysonRank μ).card := by
  classical
  refine Finset.card_bij (fun μ _ => μ.conjugate) ?_ ?_ ?_
  · intro μ hμ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hμ ⊢
    rw [dysonRank_conjugate]
    omega
  · intro μ₁ _ μ₂ _ hcon
    have h2 := congrArg (fun μ : Nat.Partition n => μ.conjugate) hcon
    simpa only [Nat.Partition.conjugate_conjugate] using h2
  · intro ν hν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν
    refine ⟨ν.conjugate, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [dysonRank_conjugate]
      omega
    · exact Nat.Partition.conjugate_conjugate ν

private theorem posRank_card_eq_signed_sum (n : ℕ) :
    ((Finset.univ.filter fun μ : Nat.Partition n => 0 < dysonRank μ).card : ℤ) =
      ∑ j ∈ (Finset.Icc 1 n).filter (fun j => j * (3 * j + 1) / 2 ≤ n),
        (-1 : ℤ) ^ (j + 1) * (Fintype.card (Nat.Partition (n - j * (3 * j + 1) / 2)) : ℤ) := by
  rw [← card_negRank_eq_card_posRank]
  exact MercaPentagonalTall.tall_card_eq_signed_sum n

@[expose] public section

/-- **Pentagonal sum of $s_m$ and positive rank.** Let $m \ge 1$ and $n$ be natural numbers.
Write $s_m(k)$ for the sum of the different parts that appear at least $m$ times in partitions
of $k$, and $R(k)$ for the number of partitions of $k$ with positive Dyson rank. Then
$$
\sum_{j \ge 1,\ j(3j+1)/2 \le n} (-1)^{j+1} s_m\bigl(n - j(3j+1)/2\bigr)
= \sum_{j \ge 0,\ mj \le n} j\, R(n - mj).
$$

The paper says $m \ge 0$; the theorem assumes $m \ge 1$, since for $m = 0$ the condition
$mj \le n$ no longer bounds $j$ in the paper's sum.

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Theorem 9 (ii) (`integers-2024-A15-thm-9`). -/
public theorem sumDistinctPartsMultAtLeast_pentagonal_eq_posRank (m n : ℕ)
    (hm : 0 < m) :
    ∑ j ∈ (Finset.Icc 1 n).filter (fun j => j * (3 * j + 1) / 2 ≤ n),
        (-1 : ℤ) ^ (j + 1) * (sumDistinctPartsMultAtLeast m (n - j * (3 * j + 1) / 2) : ℤ)
      = ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m * j ≤ n),
          (j : ℤ) *
            ((Finset.univ.filter fun μ : Nat.Partition (n - m * j) => 0 < dysonRank μ).card : ℤ)
    := by
  let b (i : ℕ) : ℕ := i * (3 * i + 1) / 2
  let a (j : ℕ) : ℕ := m * j
  let S (k : ℕ) := (Finset.Icc 1 k).filter (fun i => b i ≤ k)
  let T (k : ℕ) := (Finset.range (k + 1)).filter (fun j => a j ≤ k)
  let P (k : ℕ) : ℤ := (Fintype.card (Nat.Partition k) : ℤ)
  let R (k : ℕ) : ℤ :=
    ((Finset.univ.filter fun μ : Nat.Partition k => 0 < dysonRank μ).card : ℤ)
  let sgn (i : ℕ) : ℤ := (-1 : ℤ) ^ (i + 1)
  let F (i j : ℕ) : ℤ := sgn i * ((j : ℤ) * P (n - b i - a j))
  have hR (k : ℕ) : R k = ∑ i ∈ S k, sgn i * P (k - b i) :=
    posRank_card_eq_signed_sum k
  have hA (k : ℕ) : (sumDistinctPartsMultAtLeast m k : ℤ) =
      ∑ j ∈ T k, (j : ℤ) * P (k - a j) := by
    rw [sumDistinctPartsMultAtLeast_eq_sum_partition m k hm]
    simp only [T, a, P, Nat.cast_sum, Nat.cast_mul]
  have hb (i : ℕ) : i ≤ b i := by
    change i ≤ i * (3 * i + 1) / 2
    cases i with
    | zero => exact Nat.zero_le _
    | succ t =>
        have key : (t + 1) * 2 ≤ (t + 1) * (3 * (t + 1) + 1) :=
          Nat.mul_le_mul_left (t + 1) (by omega)
        calc t + 1 = (t + 1) * 2 / 2 :=
            (Nat.mul_div_cancel (t + 1) (by decide : 0 < 2)).symm
          _ ≤ (t + 1) * (3 * (t + 1) + 1) / 2 := Nat.div_le_div_right key
  have ha (j : ℕ) : j ≤ a j := by
    have hj : j ≤ m * j := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right j (show 1 ≤ m by omega)
    exact hj
  change (∑ i ∈ S n, sgn i * (sumDistinctPartsMultAtLeast m (n - b i) : ℤ)) =
    ∑ j ∈ T n, (j : ℤ) * R (n - a j)
  calc
    _ = ∑ i ∈ S n, ∑ j ∈ T (n - b i), F i j := by
      simp only [hA, Finset.mul_sum, F]
    _ = ∑ j ∈ T n, ∑ i ∈ S (n - a j), F i j := by
      refine Finset.sum_comm' (s := S n) (t := fun i => T (n - b i))
        (t' := T n) (s' := fun j => S (n - a j)) (f := F) ?_
      intro i j
      have hi := hb i
      have hj := ha j
      simp only [S, T, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range_succ_iff]
      constructor <;> rintro ⟨⟨⟨hi₁, _⟩, hbi⟩, ⟨_, haj⟩⟩ <;>
        exact ⟨⟨⟨hi₁, by omega⟩, by omega⟩, ⟨by omega, by omega⟩⟩
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hR (n - a j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : n - b i - a j = n - a j - b i := by
        simp only [Nat.sub_sub, Nat.add_comm]
      dsimp only [F]
      rw [hsub]
      exact mul_left_comm _ _ _

end

end MetaMathlibExt
