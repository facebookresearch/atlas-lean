/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.UnaryNegationEquiv

open FirstOrder UnaryNegation

local instance : Language.empty.Structure Bool := Language.emptyStructure

private def boolComplementIso : Language.empty.Equiv Bool Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not
  map_fun' f _ := Empty.elim f
  map_rel' r _ := Empty.elim r

private def sourcePredicate : Fin 1 → Set Bool := fun _ => {true}
private def targetPredicate : Fin 1 → Set Bool := fun _ => {false}

private theorem predicates_agree (j : Fin 1) (b : Bool) :
    b ∈ sourcePredicate j ↔ boolComplementIso b ∈ targetPredicate j := by
  change (b = true) ↔ (Bool.not b = false)
  cases b <;> decide

private def existential : Formula Language.empty 1 0 := .ex (.pred 0 0)

-- The witness changes from true to false along the isomorphism.
example : existential.Realize targetPredicate (fun i => Fin.elim0 i) := by
  have h : existential.Realize sourcePredicate (fun i => Fin.elim0 i) := ⟨true, rfl⟩
  exact (existential.realize_iff_of_equiv boolComplementIso _ _ _ _ predicates_agree
    (fun i => Fin.elim0 i)).mp h

private def withFixedPoint : Formula Language.empty 1 1 :=
  .lfp (.disj (.pred 0 0) (.pred 1 0)) 0

-- The body sees both the transported external predicate and the bound pre-fixed set.
example : withFixedPoint.Realize targetPredicate (fun _ => false) := by
  have h : withFixedPoint.Realize sourcePredicate (fun _ => true) := by
    intro S hS
    exact hS true (Or.inl rfl)
  exact (withFixedPoint.realize_iff_of_equiv boolComplementIso _ _ _ _ predicates_agree
    (fun _ => rfl)).mp h
