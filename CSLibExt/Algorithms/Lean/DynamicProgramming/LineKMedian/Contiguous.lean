/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.LineKMedian.Block
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.List.Sort
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Unrestricted assignments can be made contiguous

Reassign every client to its nearest open site, breaking ties toward the smaller site
index. For sorted coordinates these indices are nondecreasing: crossing choices can only
tie in the four-point inequality, contradicting the tie rule. Grouping equal indices now
gives contiguous nonempty blocks without paying more or opening any new site.
-/

public section

namespace Cslib.Algorithms.Lean.LineKMedian

open Finset

variable {n : ℕ}

/-- **A list of centers and client blocks.** Each entry names an original site and lists
the clients it serves. The type does not enforce coverage, order or a block budget.
`Partition` checks these conditions relative to a supplied client list.

Source: Grønlund et al., [§§2.1, 4.2](https://arxiv.org/pdf/1701.07204v4#page=4), for
contiguous clusters; original site indices are carried in the plan here. -/
abbrev Plan (n : ℕ) := List (Fin n × List (Fin n))

/-- **Ordered clients of a plan.** Read the client blocks consecutively, from left
to right, without discarding duplicates or reordering indices.

Source: Grønlund et al., [§2.1, (2)](https://arxiv.org/pdf/1701.07204v4#page=4), for the
prefix decomposition. -/
@[expose] def clients (B : Plan n) := B.flatMap Prod.snd

/-- **Cost of a plan in original coordinates.** Each block pays the sum of its clients'
weighted distances to the single original site named by that block.

Source: Grønlund et al., [§4.2](https://arxiv.org/pdf/1701.07204v4#page=10), for the
absolute-distance cost; here it is summed with demand weights. -/
@[expose] def planCost (p : Fin n → ℤ) (w : Fin n → ℕ) (B : Plan n) :=
  (B.map fun b => loss p w b.2 (p b.1)).sum

private lemma four {x y a b : ℤ} (xy : x ≤ y) (ab : a ≤ b) :
    (x-a).natAbs + (y-b).natAbs ≤ (x-b).natAbs + (y-a).natAbs := by
  apply Int.ofNat_le.mp; simp only [Nat.cast_add,Int.natCast_natAbs]
  simp only [abs_eq_max_neg]; omega

/-- **Monotone nearest-center assignment.** For any nonempty set of open original
sites on a sorted line, assign every client to a nearest one. Ties can be resolved so
that the assigned original indices are nondecreasing, even with coincident coordinates.

Source: Grønlund et al., [§§2.1, 4.2](https://arxiv.org/pdf/1701.07204v4#page=10), for the
contiguous 1D median formulation; the least-index tie proof is given here. -/
theorem nearest_monotone (p : Fin n → ℤ) (sorted : Monotone p) (S : Finset (Fin n))
    (h : S.Nonempty) :
    ∃ f : Fin n → Fin n, Monotone f ∧ ∀ i, f i ∈ S ∧
      ∀ j ∈ S, (p i-p (f i)).natAbs ≤ (p i-p j).natAbs := by
  classical
  let d (i j : Fin n) := (p i-p j).natAbs
  have chooseOne (i) : ∃ q ∈ S, (∀ j ∈ S, d i q ≤ d i j) ∧
      ∀ j ∈ S, d i j = d i q → q ≤ j := by
    obtain ⟨a,ha,minimum⟩ := S.exists_min_image (d i) h
    let tied := S.filter fun j => d i j = d i a
    have non : tied.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
    let q := tied.min' non; have mq := mem_filter.mp (min'_mem tied non)
    exact ⟨q,mq.1,fun j hj => mq.2 ▸ minimum j hj,fun j hj eq =>
      min'_le _ _ (mem_filter.mpr ⟨hj,eq.trans mq.2⟩)⟩
  choose f mem best tie using chooseOne
  refine ⟨f,?_,fun i => ⟨mem i,best i⟩⟩; intro i j le; by_contra! cross
  have m := four (sorted le) (sorted cross.le)
  change d i (f j) + d j (f i) ≤ d i (f i) + d j (f j) at m
  have a := best i (f j) (mem _); have b := best j (f i) (mem _)
  exact cross.not_ge (tie i (f j) (mem _) (by omega))

private lemma group {f : Fin n → Fin n} (xs : List (Fin n))
    (sorted : xs.Pairwise (fun a b => f a ≤ f b)) : ∃ B : Plan n, clients B = xs ∧
      (B.map Prod.fst).Pairwise (· < ·) ∧
      ∀ b ∈ B, b.2 ≠ [] ∧ ∀ i ∈ b.2, f i = b.1 := by
  induction xs with
  | nil => exact ⟨[],rfl,.nil,by simp⟩
  | cons x xs ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨B,cover,ordered,ok⟩ := ih tail
    cases B with
    | nil =>
      have empty : xs = [] := cover.symm; subst xs
      exact ⟨[(f x,[x])],by simp [clients],by simp,by simp⟩
    | cons e B =>
      obtain ⟨j,ys⟩ := e; obtain ⟨non,constant⟩ := ok (j,ys) (.head _)
      obtain ⟨y,my⟩ := List.exists_mem_of_ne_nil _ non
      have headEq : ys ++ clients B = xs := cover
      have rel := le y (headEq ▸ List.mem_append_left _ my); rw [constant y my] at rel
      by_cases eq : f x = j
      · refine ⟨(j,x::ys)::B,?_,ordered,?_⟩
        · change x :: (ys ++ clients B) = x :: xs; rw [headEq]
        · intro e m; rcases List.mem_cons.mp m with rfl | m
          · exact ⟨by simp,fun t mt => (List.mem_cons.mp mt).elim (fun h => h ▸ eq) (constant t)⟩
          · exact ok _ (.tail _ m)
      · refine ⟨(f x,[x])::(j,ys)::B,?_,List.pairwise_cons.mpr ⟨?_,ordered⟩,?_⟩
        · change x :: (ys ++ clients B) = x :: xs; rw [headEq]
        · intro t mt; rcases List.mem_cons.mp mt with rfl | old
          · exact lt_of_le_of_ne rel eq
          · exact rel.trans_lt ((List.pairwise_cons.mp ordered).1 _ old)
        · intro e m; rcases List.mem_cons.mp m with rfl | old
          · simp
          · exact ok _ old

/-- **Block costs equal the cost of their expanded client assignments.** Whenever an
assignment sends every client of a block to its named site, evaluating each block or
evaluating each client in order gives the same sum.

Source: the additive cluster costs of Grønlund et al.,
[§§2.1, 4.2](https://arxiv.org/pdf/1701.07204v4#page=10), extended to demand weights here. -/
theorem planCost_eq (p : Fin n → ℤ) (w : Fin n → ℕ) (B : Plan n) (f : Fin n → Fin n)
    (ok : ∀ b ∈ B, ∀ i ∈ b.2, f i = b.1) :
    planCost p w B = ((clients B).map fun i => price p w i (f i)).sum := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have eq : (b.2.map fun i => price p w i (f i)) = b.2.map (fun i => price p w i b.1) :=
      List.map_congr_left fun i m => by rw [ok b (.head _) i m]
    simp only [planCost,List.map_cons,List.sum_cons,clients,List.flatMap_cons,List.map_append,
      List.sum_append,eq]
    exact congrArg (loss p w b.2 (p b.1) + ·) (ih (fun e m => ok e (.tail _ m)))

/-- **Interval partitions suffice for arbitrary facility assignments.** For sorted
clients and an arbitrary assignment to a nonempty set of open sites, there is a partition
into at most that many nonempty consecutive blocks whose cost is no greater. Each block's
center is one of the supplied open sites, not necessarily a client of its block yet.

Source: Grønlund et al., [§§2.1, 4.2](https://arxiv.org/pdf/1701.07204v4#page=10), for
1D clustering. The unrestricted weighted assignment comparison is proved here. -/
theorem contiguous (p : Fin n → ℤ) (w : Fin n → ℕ) (sorted : Monotone p) (xs : List (Fin n))
    (ordered : xs.Pairwise (· ≤ ·)) (S : Finset (Fin n)) (non : S.Nonempty) (a : Fin n → Fin n)
    (mem : ∀ i ∈ xs, a i ∈ S) : ∃ B : Plan n, clients B = xs ∧ B.length ≤ S.card ∧
      (∀ b ∈ B, b.2 ≠ [] ∧ b.1 ∈ S) ∧ planCost p w B ≤ (xs.map fun i => price p w i (a i)).sum := by
  obtain ⟨f,mono,nearest⟩ := nearest_monotone p sorted S non
  obtain ⟨B,cover,distinct,groups⟩ := group xs (ordered.imp (fun h => mono h))
  have inside {b} (m : b ∈ B) : b.1 ∈ S := by
    obtain ⟨i,mi⟩ := List.exists_mem_of_ne_nil _ (groups _ m).1
    exact (groups _ m).2 i mi ▸ (nearest i).1
  have sub : (B.map Prod.fst).toFinset ⊆ S := by
    intro j m; obtain ⟨b,mb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m); exact inside mb
  have size := card_le_card sub; rw [List.toFinset_card_of_nodup (distinct.imp (fun h => h.ne)),
    List.length_map] at size
  refine ⟨B,cover,size,fun b m => ⟨(groups b m).1,inside m⟩,?_⟩
  rw [planCost_eq p w B f (fun b m => (groups b m).2),cover]
  apply List.sum_le_sum; intro i mi; exact Nat.mul_le_mul_left _ ((nearest i).2 _ (mem i mi))

end Cslib.Algorithms.Lean.LineKMedian
