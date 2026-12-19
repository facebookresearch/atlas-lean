/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.MuCalculusBasicEmbedding

open Cslib.Modal Cslib.Modal.MuCalculus

private def oneEdge : KripkeModel Bool Unit :=
  ⟨⟨false⟩, fun x y => x = false ∧ y = true, fun x _ => x = false⟩

private def notBox : Formula Unit := .imp (.box (.atom ())) .bot

-- The implication's antecedent is translated negatively, so its box becomes diamond.
example : embedBasic true notBox = .or (.dia (.natom ())) .bot := rfl

example : (embedBasic true notBox).neg = .and (.box (.atom ())) .top :=
  neg_embedBasic true notBox

-- At the source the box fails because the unique successor falsifies the atom.
example (env : Nat → Bool → Prop) : sat oneEdge env (embedBasic true notBox) false := by
  apply (sat_embedBasic oneEdge notBox env false).1.mpr
  intro hBox
  exact Bool.noConfusion (hBox true ⟨rfl, rfl⟩)

-- At the dead end the box is vacuously true, so the negative translation holds.
example (env : Nat → Bool → Prop) : sat oneEdge env (embedBasic false notBox) true := by
  apply (sat_embedBasic oneEdge notBox env true).2.mpr
  intro hImp
  apply hImp
  intro w edge
  exact Bool.noConfusion edge.1
