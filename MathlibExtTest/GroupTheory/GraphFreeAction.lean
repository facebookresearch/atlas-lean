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

open MetaMathlibExt CerednikDrinfeld.Mumford

private abbrev C2 := Multiplicative (ZMod 2)
private abbrev tau : C2 := Multiplicative.ofAdd 1

local instance {V : Type*} [MulAction C2 V] : GraphAction C2 (⊥ : SimpleGraph V) where
  smul_adj := by simp

local instance : GraphAction C2 (⊤ : SimpleGraph C2) where
  smul_adj g {_ _} h := by simpa using h

-- In the regular action, the nonidentity translation swaps the two vertices.
example : ∀ v : C2, tau • v ≠ v := by decide

private theorem tau_swaps : tau • (1 : C2) = tau ∧ tau • tau = 1 := by decide

private def edge01 : (⊤ : SimpleGraph C2).Dart :=
  ⟨(1, tau), by simp [show (1 : C2) ≠ tau by decide]⟩

private theorem tau_reverses : tau • edge01 = edge01.symm := by
  apply SimpleGraph.Dart.ext
  refine Prod.ext ?_ ?_
  · simpa only [smul_dart_fst, SimpleGraph.Dart.fst_symm, edge01] using tau_swaps.1
  · rw [smul_dart_snd]
    exact tau_swaps.2

example : (tau • edge01).edge = edge01.edge := by rw [tau_reverses, SimpleGraph.Dart.edge_symm]

-- The edgeless graph imposes no additional constraint on this free vertex action.
example : IsFreeGraphAction C2 (⊥ : SimpleGraph C2) := by
  refine isFreeGraphAction_iff.mpr ⟨inferInstance, fun _ d => ?_⟩
  exact ((SimpleGraph.bot_adj _ _).mp d.adj).elim

-- The same action on the one-edge graph fails freeness because it reverses the dart.
example : ¬ IsFreeGraphAction C2 (⊤ : SimpleGraph C2) := by
  intro h
  exact (isFreeGraphAction_iff.mp h).2 tau edge01 tau_reverses

section

local instance : MulAction C2 PUnit where
  smul _ _ := PUnit.unit
  one_smul _ := Subsingleton.elim _ _
  mul_smul _ _ _ := rfl

-- Even an edgeless graph cannot be free when a nonidentity element fixes a vertex.
example : ¬ IsFreeGraphAction C2 (⊥ : SimpleGraph PUnit) := by
  intro h
  have := (isFreeGraphAction_iff.mp h).1
  exact (by decide : tau ≠ (1 : C2)) (IsCancelSMul.eq_one_of_smul (g := tau) (x := PUnit.unit) rfl)

end

-- With no vertices, even a nontrivial group acts freely on the empty graph.
example [MulAction C2 Empty] : IsFreeGraphAction C2 (⊥ : SimpleGraph Empty) := by
  refine isFreeGraphAction_iff.mpr ⟨isCancelSMul_iff_stabilizer_eq_bot.mpr fun u => u.elim, ?_⟩
  intro _ d
  exact d.fst.elim
