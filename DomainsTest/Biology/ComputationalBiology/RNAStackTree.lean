/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.ComputationalBiology.RNAStackTree

/-! # Stack trees of two small secondary structures -/

open Domains.Biology.ComputationalBiology.RNAStackTree Cslib.Algorithms.Lean.EulerTourTree
open Cslib.Bioinformatics.RNA.Nussinov

namespace DomainsTest.Biology.ComputationalBiology.RNAStackTree

/-- Structure `A` on 14 positions: a helix of three pairs enclosing a stack of two pairs and,
after it, a single pair. -/
private def PA : Finset (ℕ × ℕ) := {(0, 13), (1, 12), (2, 11), (3, 6), (4, 5), (8, 10)}

/-- Structure `B` on 12 positions: a helix of two pairs enclosing a single pair and, after it, a
stack of two pairs. -/
private def PB : Finset (ℕ × ℕ) := {(0, 11), (1, 10), (2, 4), (6, 9), (7, 8)}

/-- The three stacks of `A`. -/
private def qA : ℕ → Stack
  | 0 => ⟨0, 13, 3, by decide⟩
  | 1 => ⟨3, 6, 2, by decide⟩
  | _ => ⟨8, 10, 1, by decide⟩

/-- The three stacks of `B`. -/
private def qB : ℕ → Stack
  | 0 => ⟨0, 11, 2, by decide⟩
  | 1 => ⟨2, 4, 1, by decide⟩
  | _ => ⟨6, 9, 2, by decide⟩

/-- The pairs `(qA i, qB i)`, matching each stack of `A` with the stack of `B` in the same place
of its tree. -/
private def s (i : ℕ) : Stack × Stack := (qA i, qB i)

/-- The pairs of `qA 1` with `qB 2` and of `qA 2` with `qB 1`, which swap the order of the two
inner stacks of `B`. -/
private def t (i : ℕ) : Stack × Stack := if i = 1 then (qA 1, qB 2) else (qA 2, qB 1)

/-- The index set of the three pairs. -/
private def I : Finset ℕ := {0, 1, 2}

/-- A list of children is determined by its elements when it lists stacks with distinct left
positions in increasing order. -/
private theorem children_eq_of_mem_iff {J : Finset ℕ} {q : ℕ → Stack} {x : Option ℕ}
    {l : List ℕ} (hl : l.Pairwise fun a b => (q a).left < (q b).left)
    (hmem : ∀ j, j ∈ children J q x ↔ j ∈ l) : children J q x = l := by
  have hle : (children J q x).Pairwise fun a b => (q a).left ≤ (q b).left := by
    cases x <;>
    · refine (List.pairwise_mergeSort (fun a b c hab hbc => ?_) (fun a b => ?_) _).imp ?_
      · simp only [decide_eq_true_eq] at *
        omega
      · simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega
      · simp
  have hnd : (children J q x).Nodup := by
    cases x <;> exact (List.mergeSort_perm _ _).nodup_iff.2 (Finset.sort_nodup _ _)
  have hne : l.Pairwise fun a b => (q a).left ≠ (q b).left := hl.imp Nat.ne_of_lt
  refine List.Perm.eq_of_pairwise (le := fun a b => (q a).left ≤ (q b).left)
    (fun a b ha hb h₁ h₂ => ?_) hle (hl.imp Nat.le_of_lt)
    ((List.perm_ext_iff_of_nodup hnd (hl.imp fun h e => by subst e; omega)).2 hmem)
  by_contra hab
  have : Std.Symm fun a b : ℕ => (q a).left ≠ (q b).left := ⟨fun _ _ h e => h e.symm⟩
  exact hne.forall ((hmem a).1 ha) hb hab (by omega)

private theorem stackTree_unfold (J : Finset ℕ) (q : ℕ → Stack) (x : Option ℕ) :
    stackTree J q x = .node x ((children J q x).map fun j => stackTree J q (some j)) := by
  rw [stackTree.eq_1, List.attach_map_val (f := fun a => stackTree J q (some a))]

private theorem structureA : IsStructure (fun _ _ : Unit => True) 0 (List.replicate 14 ()) PA :=
  ⟨by decide, by decide, by decide, by decide⟩

private theorem structureB : IsStructure (fun _ _ : Unit => True) 0 (List.replicate 12 ()) PB :=
  ⟨by decide, by decide, by decide, by decide⟩

private theorem childrenA_zero : children I qA (some 0) = [1, 2] := by
  refine children_eq_of_mem_iff (by decide +kernel) fun j => ?_
  have hf : (I.filter fun j => (qA 0).Encloses (qA j) ∧
      ∀ k ∈ I, ¬ ((qA 0).Encloses (qA k) ∧ (qA k).Encloses (qA j))) = {1, 2} := by
    decide +kernel
  simp only [children, List.mem_mergeSort, Finset.mem_sort, hf]
  simp

/-- Both sets of pairs are pseudoknot-free secondary structures with every pair allowed and
no hairpin constraint (non-vacuity). -/
example : IsStructure (fun _ _ : Unit => True) 0 (List.replicate 14 ()) PA ∧
    IsStructure (fun _ _ : Unit => True) 0 (List.replicate 12 ()) PB :=
  ⟨structureA, structureB⟩

/-- Each `qA i` is a stack of `A` and each `qB i` a stack of `B`, for `i ∈ {0, 1, 2}`. -/
example : ∀ i ∈ I, (s i).1.IsStackOf PA ∧ (s i).2.IsStackOf PB := by
  decide +kernel

/-- In `A`, `qA 0` encloses `qA 1` and `qA 2`, and `qA 1` lies before `qA 2`; the stacks of `B`
are related in the same way. -/
example : (qA 0).Encloses (qA 1) ∧ (qA 0).Encloses (qA 2) ∧ (qA 1).Before (qA 2) ∧
    (qB 0).Encloses (qB 1) ∧ (qB 0).Encloses (qB 2) ∧ (qB 1).Before (qB 2) := by
  decide +kernel

/-- The three pairs `s i` are pairwise compatible. -/
example : (I : Set ℕ).Pairwise fun i j => Compatible (s i) (s j) := by
  have : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Compatible (s i) (s j) := by decide +kernel
  exact fun i hi j hj hij => this i hi j hj hij

/-- The tree of the stacks of `A`: the root has the single child `0`, whose children are `1` and
`2`, in this order. -/
example : stackTree I qA none =
    .node none [.node (some 0) [.node (some 1) [], .node (some 2) []]] := by
  have h₀ : children I qA none = [0] := by decide +kernel
  have h₁ : children I qA (some 0) = [1, 2] := childrenA_zero
  have h₂ : children I qA (some 1) = [] := by decide +kernel
  have h₃ : children I qA (some 2) = [] := by decide +kernel
  rw [stackTree_unfold, h₀, List.map_singleton, stackTree_unfold, h₁, List.map_cons,
    List.map_singleton, stackTree_unfold, h₂, stackTree_unfold, h₃, List.map_nil]

/-- In the tree of the stacks of `A`, the stack `2` is a child of exactly one node, and it is a
child of the stack `0`, which directly encloses it. -/
example : (∃! x : Option ℕ, (∀ i, x = some i → i ∈ I) ∧ 2 ∈ children I qA x) ∧
    2 ∈ children I qA (some 0) := by
  refine ⟨(stackTree_eq_of_pairwise_compatible (ι := ℕ) structureA structureB).2.2.2.2.2.1 I qA
    (by decide +kernel) ?_ 2 (by decide), by rw [childrenA_zero]; simp⟩
  have : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ (qA i).Overlaps (qA j) := by decide +kernel
  exact fun i hi j hj hij => this i hi j hj hij

/-- Lemma 1 on this example: the trees of the stacks of `A` and of `B`, labelled by the pairs,
are equal. -/
example : stackTree I (fun i => (s i).1) none = stackTree I (fun i => (s i).2) none := by
  refine (stackTree_eq_of_pairwise_compatible (ι := ℕ) structureA structureB).2.2.2.2.2.2
    I s ⟨0, by decide⟩ (by decide +kernel) ?_
  have : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Compatible (s i) (s j) := by decide +kernel
  exact fun i hi j hj hij => this i hi j hj hij

/-- Compatibility is needed: the pairs `t 1 = (qA 1, qB 2)` and `t 2 = (qA 2, qB 1)` are not
compatible, as `qA 1` lies before `qA 2` while `qB 2` lies after `qB 1`, and the children of the
root differ: `[1, 2]` for the stacks of `A` and `[2, 1]` for those of `B`. -/
example : ¬ Compatible (t 1) (t 2) ∧
    children {1, 2} (fun i => (t i).1) none = [1, 2] ∧
    children {1, 2} (fun i => (t i).2) none = [2, 1] := by
  refine ⟨by decide +kernel, children_eq_of_mem_iff (by decide +kernel) fun j => ?_,
    children_eq_of_mem_iff (by decide +kernel) fun j => ?_⟩
  · have hf : (({1, 2} : Finset ℕ).filter fun j =>
        ∀ k ∈ ({1, 2} : Finset ℕ), ¬ (t k).1.Encloses (t j).1) = {1, 2} := by
      decide +kernel
    simp only [children, List.mem_mergeSort, Finset.mem_sort, hf]
    simp
  · have hf : (({1, 2} : Finset ℕ).filter fun j =>
        ∀ k ∈ ({1, 2} : Finset ℕ), ¬ (t k).2.Encloses (t j).2) = {1, 2} := by
      decide +kernel
    simp only [children, List.mem_mergeSort, Finset.mem_sort, hf]
    simp [or_comm]

/-- A helix of three pairs, `qA 0`, contains exactly `3 - 2 + 1 = 2` stacks of two pairs. -/
example : {q : Stack | q.len = 2 ∧ q.pairs ⊆ (qA 0).pairs}.ncard = 2 :=
  (stackTree_eq_of_pairwise_compatible (ι := ℕ) structureA structureB).1 (qA 0)
    (by decide +kernel) 2 (by decide) (by decide)

end DomainsTest.Biology.ComputationalBiology.RNAStackTree
