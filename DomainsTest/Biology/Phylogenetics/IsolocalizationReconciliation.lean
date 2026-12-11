/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.IsolocalizationReconciliation
import Mathlib.Tactic.FinCases

/-!
# A three-gene obstruction and a loss boundary

The root (4) speciates into gene 0 and vertex 3. Vertex 3 duplicates into the retainer 1 and
mutant 2. The same duplication no longer survives when 2 is a loss instead of an observed gene.
-/

@[expose] public section

namespace Biology.Phylogenetics.Isolocalization.Tests

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted

private def parent (v : Fin 5) : Option (Fin 5) :=
  if v = 4 then none else if v = 0 ∨ v = 3 then some 4 else some 3

private def tree : RootedBinTree (Fin 5) where
  parent := parent
  root := 4
  parent_root := rfl
  parent_isSome := by decide
  reach_root := by
    intro v
    fin_cases v <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  binary := by
    intro u
    fin_cases u <;> simp [Fin.univ_succ, Finset.filter_insert, parent]

private theorem leaf_of_lt {v : Fin 5} (hv : v.val < 3) : tree.IsLeaf v := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  have hp : parent c = some v := by simpa [RootedBinTree.children, tree] using hc
  fin_cases c <;> simp_all [parent] <;> omega

private def history (n : Fin 4) : History (Fin 5) where
  tree := tree
  extant := {v | v.val < n.val}
  extant_leaf := fun _ hv => leaf_of_lt (Nat.lt_of_lt_of_le hv (Nat.le_of_lt_succ n.isLt))
  mutant d := if d = 3 then some 2 else none
  mutant_child := by
    intro d m hm
    split at hm
    · obtain rfl := Option.some.inj hm
      subst d
      simp [RootedBinTree.children, tree, parent]
    · cases hm

private theorem le_iff (x u : Fin 5) : tree.Le x u ↔
    some x = some u ∨ parent x = some u ∨ (parent x).bind parent = some u := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)
    · have stop : tree.ancestor 3 x = none := by fin_cases x <;> rfl
      have gone : tree.ancestor (k + 3) x = none := by
        rw [RootedBinTree.ancestor, Function.iterate_add_apply]
        change Nat.iterate (fun o => o.bind parent) k (tree.ancestor 3 x) = none
        rw [stop]
        exact Function.iterate_fixed rfl k
      rw [gone] at hk
      cases hk
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

private theorem trace_iff (n : Fin 4) (x m : Fin 5) :
    m ∈ (history n).mutantTrace x ↔ m = 2 ∧ tree.Le x m := by
  change ((∃ d : Fin 5, (if d = 3 then some (2 : Fin 5) else none) = some m) ∧ _) ↔ _
  constructor
  · rintro ⟨⟨d, hd⟩, hx⟩
    split at hd
    · exact ⟨(Option.some.inj hd).symm, hx⟩
    · cases hd
  · rintro ⟨rfl, hx⟩
    exact ⟨⟨3, rfl⟩, hx⟩

private abbrev a : (history 3).extant := ⟨0, show 0 < 3 by decide⟩
private abbrev b : (history 3).extant := ⟨1, show 1 < 3 by decide⟩
private abbrev z : (history 3).extant := ⟨2, show 2 < 3 by decide⟩

private theorem survivingSpeciation : (history 3).IsorthologsAt 4 a b := by
  refine ⟨by decide, rfl, ?_, ?_, ?_⟩
  · change IsPairLCA tree 0 1 4
    simp only [IsPairLCA, le_iff]
    decide
  · ext m
    simp only [trace_iff, le_iff]
    fin_cases m <;> decide
  · ext m
    simp only [trace_iff, le_iff]
    fin_cases m <;> decide

private theorem survivingDuplication : (history 3).ParalogsAt 3 b z := by
  refine ⟨⟨2, rfl⟩, ?_⟩
  change IsPairLCA tree 1 2 3
  simp only [IsPairLCA, le_iff]
  decide

example : ¬ (history 3).IsolocalizedOn (pairClade tree Subtype.val) Set.univ :=
  not_isolocalized_of_surviving_duplication (history 3) ⟨a, b, survivingSpeciation⟩
    ⟨b, z, survivingDuplication⟩ ⟨1, rfl⟩

-- Moving the mutant out of the isorthologs' cluster changes the observed rooted topology.
example : z ∈ pairClade tree Subtype.val a b ∧
    z ∉ pairClade tree (fun i : (history 3).extant => Equiv.swap (0 : Fin 5) 2 i.val) a b := by
  simp only [pairClade, Set.mem_setOf_eq, le_iff]
  decide

example : ¬ ∃ x y, (history 2).ParalogsAt 3 x y := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, _, h⟩
  change x.val < 2 at hx
  change y.val < 2 at hy
  change IsPairLCA tree x y 3 at h
  have noPair (i j : Fin 5) : i.val < 2 → j.val < 2 → ¬ IsPairLCA tree i j 3 := by
    simp only [IsPairLCA, le_iff]
    revert i j
    decide
  exact noPair x y hx hy h

end Biology.Phylogenetics.Isolocalization.Tests
