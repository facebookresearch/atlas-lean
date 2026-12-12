/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.LeafDepthMetaconcept
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Tests for the first-order leaf depth metaconcept

* The metaconcept is the sum over the leaves of `f` at their depths.
* With `f = 0` it vanishes.
-/

namespace LeafDepthMetaconceptTest

open scoped NNReal
open WantedExt.Biology.LeafDepthMetaconceptWanted

example {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r : V) (f : ℝ≥0 → ℝ) :
    leafDepthMetaconcept G r f = ∑ x ∈ G.leaves, f (leafDepth G r x : ℝ≥0) :=
  rfl

example {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r : V) :
    leafDepthMetaconcept G r (fun _ => 0) = 0 := by
  simp [leafDepthMetaconcept]

end LeafDepthMetaconceptTest

/-!
# Tests for the leaf depth metaconcept

Concrete examples in `DomainsTest.Biology.Phylogenetics.LeafDepthMetaconcept` exercise
`WantedExt.Biology.LeafDepthMetaconceptWanted.leafDepthMetaconcept_spec` on the single-vertex tree
and an unequal-depth binary tree, including repeated depths, negative values, and relabeling.

Source: M. Fischer, T. N. Hamann and K. Wicke, "Metaconcepts of rooted tree balance",
Bulletin of Mathematical Biology 87(9) (2025), 134, Section 2.1 (pp. 3–8),
Proposition 3.36 (p. 45), https://doi.org/10.1007/s11538-025-01509-y.
-/

namespace DomainsTest.Biology.Phylogenetics.LeafDepthMetaconcept

open WantedExt.Biology.LeafDepthMetaconceptWanted
open scoped NNReal

private def tree : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 3 ∨ v = 4))

private instance : DecidableRel tree.Adj := fun u v =>
  inferInstanceAs (Decidable ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 3 ∨ v = 4))))

private theorem tree_rooted : tree.IsRootedTree 0 := by
  rw [Digraph.isRootedTree_iff]
  refine ⟨by decide, ?_, ?_⟩
  · intro v hv
    fin_cases v
    · exact (hv rfl).elim
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  intro v
  fin_cases v
  · exact .refl
  · exact .single (by decide)
  · exact .single (by decide)
  · exact (Relation.ReflTransGen.single (show tree.Adj 0 1 by decide)).tail (by decide)
  · exact (Relation.ReflTransGen.single (show tree.Adj 0 1 by decide)).tail (by decide)

private theorem tree_branch : ∀ v, (Finset.univ.filter (tree.Adj v)).card ≠ 1 := by
  decide

private theorem tree_leaves : tree.leaves = {2, 3, 4} := by decide

private theorem tree_positive (x : Fin 5) (hx : x ∈ tree.leaves) :
    1 ≤ leafDepth tree 0 x :=
  (leafDepthMetaconcept_spec (W := Fin 5) tree 0 3 tree_rooted tree_branch
    (by decide) (by rw [tree_leaves]; decide) (fun t => -(t : ℝ))).2.2.2.2.2.2.2.2
      (by decide) x hx

private theorem depth_two (x : Fin 5) (hx : x ∈ tree.leaves) (hne : ¬ tree.Adj 0 x)
    (hp : ∃ p : List (Fin 5), p ∈ tree.paths ∧ p.head? = some 0 ∧
      p.getLast? = some x ∧ p.length = 2 + 1) : leafDepth tree 0 x = 2 := by
  have hu : leafDepth tree 0 x ≤ 2 := Nat.sInf_le hp
  have hl := tree_positive x hx
  suffices leafDepth tree 0 x ≠ 1 by omega
  intro h1
  obtain ⟨p, hc, hr, he, hn⟩ := Nat.sInf_mem
    (s := {d | ∃ p : List (Fin 5), p ∈ tree.paths ∧ p.head? = some 0 ∧
      p.getLast? = some x ∧ p.length = d + 1}) ⟨2, hp⟩
  change p.length = leafDepth tree 0 x + 1 at hn
  rw [h1] at hn
  cases p with
  | nil => simp at hn
  | cons a p =>
      cases p with
      | nil => simp at hn
      | cons b p =>
          cases p with
          | nil =>
              simp only [List.head?_cons, List.getLast?_cons_cons,
                List.getLast?_singleton, Option.some.injEq] at hr he
              subst a
              subst b
              exact hne (List.isChain_cons_cons.mp hc.1).1
          | cons c p => simp only [List.length_cons] at hn; omega

private theorem tree_depths :
    leafDepth tree 0 2 = 1 ∧ leafDepth tree 0 3 = 2 ∧ leafDepth tree 0 4 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have hu : leafDepth tree 0 2 ≤ 1 := Nat.sInf_le
      ⟨[0, 2], ⟨by change List.IsChain tree.Adj _ ∧ List.Nodup _; decide, rfl, rfl, rfl⟩⟩
    exact Nat.le_antisymm hu (tree_positive 2 (by rw [tree_leaves]; decide))
  · exact depth_two 3 (by rw [tree_leaves]; decide) (by decide)
      ⟨[0, 1, 3], ⟨by change List.IsChain tree.Adj _ ∧ List.Nodup _; decide, rfl, rfl, rfl⟩⟩
  · exact depth_two 4 (by rw [tree_leaves]; decide) (by decide)
      ⟨[0, 1, 4], ⟨by change List.IsChain tree.Adj _ ∧ List.Nodup _; decide, rfl, rfl, rfl⟩⟩

example : leafDepthSequence tree 0 = [1, 2, 2] := by
  have h := leafDepthMetaconcept_spec (W := Fin 5) tree 0 3 tree_rooted tree_branch
    (by decide) (by rw [tree_leaves]; decide) (fun t => -(t : ℝ))
  have hm := h.2.2.1
  have hd := tree_depths
  have he : (↑(leafDepthSequence tree 0) : Multiset ℕ) = ↑([1, 2, 2] : List ℕ) := by
    change (↑(leafDepthSequence tree 0) : Multiset ℕ) = {1, 2, 2}
    simpa [tree_leaves, hd.1, hd.2.1, hd.2.2] using hm
  exact List.Perm.eq_of_pairwise' h.1 (by decide) (Quotient.exact he)

example : leafDepthMetaconcept tree 0 (fun t => -(t : ℝ) ^ 2) = -9 := by
  have h := leafDepthMetaconcept_spec (W := Fin 5) tree 0 3 tree_rooted tree_branch
    (by decide) (by rw [tree_leaves]; decide) (fun t => -(t : ℝ) ^ 2)
  rw [h.2.2.2.1, tree_leaves]
  simp [tree_depths.1, tree_depths.2.1, tree_depths.2.2]
  norm_num

private def swap : Fin 5 ≃ Fin 5 := Equiv.swap 0 4

private def relabeled : Digraph (Fin 5) where
  Adj u v := tree.Adj (swap.symm u) (swap.symm v)

private instance : DecidableRel relabeled.Adj := fun u v =>
  inferInstanceAs (Decidable (tree.Adj (swap.symm u) (swap.symm v)))

example : leafDepthSequence tree 0 = leafDepthSequence relabeled 4 ∧
    leafDepthMetaconcept tree 0 (fun t => -(t : ℝ) ^ 2) =
      leafDepthMetaconcept relabeled 4 (fun t => -(t : ℝ) ^ 2) := by
  have h := leafDepthMetaconcept_spec (W := Fin 5) tree 0 3 tree_rooted tree_branch
    (by decide) (by rw [tree_leaves]; decide) (fun t => -(t : ℝ) ^ 2)
  apply h.2.2.2.2.2.1 relabeled 4 swap
  · decide
  · intro u v
    simp [relabeled]

private def singleton : Digraph (Fin 1) where
  Adj _ _ := False

private instance : DecidableRel singleton.Adj := fun _ _ => inferInstanceAs (Decidable False)

example (f : ℝ≥0 → ℝ) : leafDepthMetaconcept singleton 0 f = f 0 ∧
    (∀ x ∈ singleton.leaves, leafDepth singleton 0 x = 0) := by
  have hr : singleton.IsRootedTree 0 := by
    rw [Digraph.isRootedTree_iff]
    refine ⟨by decide, ?_, ?_⟩
    · intro v hv
      exact (hv (Subsingleton.elim v 0)).elim
    intro v
    fin_cases v
    exact .refl
  have h := leafDepthMetaconcept_spec (W := Fin 1) singleton 0 1 hr (by decide)
    (by decide) (by decide) f
  exact ⟨h.2.2.2.2.2.2.1 rfl, fun x hx => (h.2.2.2.2.2.2.2.1 x hx).mpr rfl⟩

end DomainsTest.Biology.Phylogenetics.LeafDepthMetaconcept
