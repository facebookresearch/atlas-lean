/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.UnaryNegationFixedPoint

open FirstOrder UnaryNegation

local instance : Language.empty.Structure Bool := Language.emptyStructure
local instance : Language.empty.Structure (Bool × Bool) := Language.emptyStructure

private def seedBody : Formula Language.empty 2 1 := .disj (.pred 0 0) (.pred 1 0)
private def source : Fin 1 → Set (Bool × Bool) := fun _ => {a | a.1 = true}
private def target : Fin 1 → Set Bool := fun _ => {true}

private theorem seed_positive : seedBody.HasPolarity (Fin.last 1) true :=
  ⟨fun _ => rfl, fun _ => rfl⟩

private theorem source_seed (bit : Bool) :
    (Formula.lfp seedBody (0 : Fin 1)).Realize source (fun _ => (true, bit)) := by
  intro S hS
  exact hS (true, bit) (Or.inl rfl)

-- A noninjective projection transfers both representatives of the same output bit.
private theorem project_seed (bit : Bool) :
    (Formula.lfp seedBody (0 : Fin 1)).Realize target (fun _ => true) :=
  (seedBody.realize_lfp_map seedBody source target Prod.fst (fun _ => (true, bit)) 0
    (fun _ _ h => h)) (source_seed bit)

-- The fixed-point application unfolds to the body on its actual least fixed point.
example : seedBody.Realize (Fin.snoc target (seedBody.fixedPointOperator target seed_positive).lfp)
    (fun _ => true) :=
  (seedBody.realize_lfp_unfold target (fun _ : Fin 1 => true) 0 seed_positive).mp (project_seed true)

-- Membership is not indiscriminate: the singleton seed is already pre-fixed.
example : ¬ (Formula.lfp seedBody (0 : Fin 1)).Realize target (fun _ => false) := by
  intro h
  exact Bool.noConfusion (h {true} (fun _ hbody => hbody.elim id id))
