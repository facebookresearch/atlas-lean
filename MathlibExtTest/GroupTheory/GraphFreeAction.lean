/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GraphFreeAction
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

open MetaMathlibExt

private abbrev C2 := Multiplicative (ZMod 2)
private abbrev tau : C2 := Multiplicative.ofAdd 1

-- In the regular action, the nonidentity translation swaps the two vertices.
example : ∀ v : C2, tau • v ≠ v := by decide

private theorem tau_swaps : tau • (1 : C2) = tau ∧ tau • tau = 1 := by decide

example : Sym2.map (tau • ·) s((1 : C2), tau) = s((1 : C2), tau) := by
  rw [Sym2.map_mk, Sym2.eq_iff]
  exact Or.inr tau_swaps

-- The edgeless graph imposes no additional constraint on this free vertex action.
example : IsFreeGraphAction C2 (⊥ : SimpleGraph C2) := by
  apply isFreeGraphAction_iff.mpr
  exact ⟨by simp, inferInstance, by simp⟩

-- The action preserves the one-edge graph, but its unordered edge is fixed by `tau`.
example : ∀ g u v : C2, (⊤ : SimpleGraph C2).Adj (g • u) (g • v) ↔ (⊤ : SimpleGraph C2).Adj u v := by
  simp

example : ¬ IsFreeGraphAction C2 (⊤ : SimpleGraph C2) := by
  intro h
  have hAdj : (⊤ : SimpleGraph C2).Adj 1 tau := by simp [show (1 : C2) ≠ tau by decide]
  exact (isFreeGraphAction_iff.mp h).2.2 tau hAdj tau_swaps.1 tau_swaps.2

section

local instance : MulAction C2 PUnit where
  smul _ _ := PUnit.unit
  one_smul _ := Subsingleton.elim _ _
  mul_smul _ _ _ := rfl

-- Even an edgeless graph cannot be free when a nonidentity element fixes a vertex.
example : ¬ IsFreeGraphAction C2 (⊥ : SimpleGraph PUnit) := by
  intro h
  have := (isFreeGraphAction_iff.mp h).2.1
  exact (by decide : tau ≠ (1 : C2)) (IsCancelSMul.eq_one_of_smul (g := tau) (x := PUnit.unit) rfl)

end

private abbrev C4 := Multiplicative (ZMod 4)
private abbrev step4 : C4 := Multiplicative.ofAdd 1
private abbrev shift4 : C4 := Multiplicative.ofAdd 2
private def singleEdge4 : SimpleGraph C4 := SimpleGraph.fromEdgeSet {s(1, step4)}

-- Translation by 2 sends the edge {0,1} to the non-edge {2,3}.
example : ¬ IsFreeGraphAction C4 singleEdge4 := by
  have hEdge : singleEdge4.Adj 1 step4 := by
    simp [singleEdge4, SimpleGraph.fromEdgeSet_adj, show (1 : C4) ≠ step4 by decide]
  have hNonedge : ¬ singleEdge4.Adj (shift4 • 1) (shift4 • step4) := by
    simp only [singleEdge4, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    decide
  intro h
  exact hNonedge (((isFreeGraphAction_iff.mp h).1 shift4 1 step4).mpr hEdge)

-- With no vertices, even a nontrivial group acts freely on the empty graph.
example [MulAction C2 Empty] : IsFreeGraphAction C2 (⊥ : SimpleGraph Empty) := by
  apply isFreeGraphAction_iff.mpr
  refine ⟨fun _ u => u.elim, isCancelSMul_iff_stabilizer_eq_bot.mpr fun u => u.elim, ?_⟩
  intro _ u
  exact u.elim
