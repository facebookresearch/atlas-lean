/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.CherryPickingUnrootedHybrid

/-! # Boundary cases for unrooted forest cherry picking -/

@[expose] public section

open MathlibExt.Biology.Phylogenetics.TreeCount Phylogenetics.CherryPicking

private def edge : Drawing Bool := {.node (.leaf true) (.leaf false)}
private def isolates : Drawing Bool := {.leaf false, .leaf true}

example : Picking {false} {.leaf false} {.leaf false} [] false := .last false

example : IsCherry edge true false := by
  refine ⟨by decide, _, Multiset.mem_singleton_self _, ?_, ?_, [], _, rfl, .inl ?_⟩
  all_goals decide

example : ∃ xs z, Picking {true, false} edge isolates xs z := by
  apply exists_picking <;> decide

private abbrev pair (x y : Fin 4) : PlaneTree (Fin 4) := .node (.leaf x) (.leaf y)
private abbrev q₁ : Drawing (Fin 4) := {.node (pair 0 1) (pair 2 3)}
private abbrev q₂ : Drawing (Fin 4) := {.node (pair 0 2) (pair 1 3)}

-- Conflicting quartets: cut the pendant edge of 0 in the first tree, delete the resulting
-- isolate, then delete two common cherries. The repeated pick of 0 costs exactly one cut.
example : Picking {0, 1, 2, 3} q₁ q₂ [(0, true), (0, false), (1, false), (2, false)] 3 := by
  have h₁ : IsCherry q₁ 0 1 := by
    refine ⟨by decide, _, Multiset.mem_singleton_self _, ?_, ?_, [false], _, rfl, .inl ?_⟩
    all_goals decide
  have h₂ : IsCherry q₂ 0 2 := by
    refine ⟨by decide, _, Multiset.mem_singleton_self _, ?_, ?_, [false], _, rfl, .inl ?_⟩
    all_goals decide
  refine .cut (F' := cutPendant q₁ 0) (G' := q₂) (by decide)
    (.inl ⟨1, h₁, .inl ⟨.inl ⟨2, by decide, h₂⟩, rfl, .inl rfl⟩⟩) ?_
  refine .delete (by decide) (.inr (.inl (Multiset.mem_cons_self ..))) ?_
  refine .delete (by decide) (.inl ⟨2, ?_, ?_⟩) ?_
  · change IsCherry ({.node (.leaf 1) (pair 2 3)} : Drawing (Fin 4)) 1 2
    refine ⟨by decide, _, Multiset.mem_singleton_self _, ?_, ?_, [true, true], _, rfl, .inr ?_⟩
    all_goals decide
  · change IsCherry ({.node (.leaf 2) (pair 1 3)} : Drawing (Fin 4)) 1 2
    refine ⟨by decide, _, Multiset.mem_singleton_self _, ?_, ?_, [true, true], _, rfl, .inr ?_⟩
    all_goals decide
  · have hc : IsCherry ({pair 2 3} : Drawing (Fin 4)) 2 3 := by
      refine ⟨by decide, _, Multiset.mem_singleton_self _, ?_, ?_, [], _, rfl, .inl ?_⟩
      all_goals decide
    exact .delete (by decide) (.inl ⟨3, hc, hc⟩) (.last 3)

example : minimumWeight ({()} : Finset Unit) ({.leaf ()} : Drawing Unit) {.leaf ()} = 0 :=
  (singleton_characterization ()).2

end
