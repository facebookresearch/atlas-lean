/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.TwoVariable

open scoped ENat

namespace Cslib.Logic.TwoVariableTest

open Cslib.Logic.TwoVariable

private def equalityModel (D : Type) [Nonempty D] : Model Empty Empty D where
  domain_nonempty := inferInstance
  unary := Empty.elim
  binary := Empty.elim

private def differentValues : Variable → Bool
  | .x => false
  | .y => true

-- The inner quantifier shadows the outer x, but cannot overwrite y.
example : (Formula.all .x (.ex .x (.equal .x .y)) : Formula Empty Empty).Realize
    (equalityModel Bool) differentValues := by
  intro d
  refine ⟨true, ?_⟩
  simp [Formula.Realize, differentValues]

example : (Formula.ex .x (.equal .y .x) : Formula Empty Empty).IsCountingFree := trivial

example : ¬ (Formula.count .atLeast 1 .x (.equal .y .x) : Formula Empty Empty).IsCountingFree :=
  id

private def exactlyTwo : Sentence Empty Empty where
  formula := .count .exactly 2 .x (.equal .x .x)
  closed := by simp [Formula.freeVars]

private theorem exactlyTwo_bool (σ : Variable → Bool) :
    exactlyTwo.formula.Realize (equalityModel Bool) σ := by
  simp [exactlyTwo, Formula.Realize, CountComparison.Holds, Set.encard_insert_of_notMem]
  decide

example : exactlyTwo.Realize (equalityModel Bool) := exactlyTwo_bool

-- An infinite fiber is not a fiber of cardinality zero.
example : ¬ (Formula.count .exactly 0 .x (.equal .x .x) : Formula Empty Empty).Realize
    (equalityModel ℕ) (fun _ => 0) := by
  simp [Formula.Realize, CountComparison.Holds]

example : (Formula.count .atLeast 10 .x (.equal .x .x) : Formula Empty Empty).Realize
    (equalityModel ℕ) (fun _ => 0) := by
  simp [Formula.Realize, CountComparison.Holds]

example : ¬ (Formula.count .atMost 10 .x (.equal .x .x) : Formula Empty Empty).Realize
    (equalityModel ℕ) (fun _ => 0) := by
  simp [Formula.Realize, CountComparison.Holds]

-- The witness must change x alone: for any given y there is exactly one equal x.
example : (Formula.count .exactly 1 .x (.equal .x .y) : Formula Empty Empty).Realize
    (equalityModel Bool) differentValues := by
  simp [Formula.Realize, CountComparison.Holds, differentValues]

private def unrestricted : Vocabulary Empty := ⟨Empty.elim, none, none⟩

example : FinitelySatisfiable.{0, 0, 0} unrestricted exactlyTwo := by
  refine ⟨by simp [Vocabulary.AllowsSignature, unrestricted], Bool, equalityModel Bool,
    inferInstance, ?_, exactlyTwo_bool⟩
  intro s
  exact s.elim

private inductive Symbol
  | lt | next | extra

private def finiteStructure : Model Unit Symbol (Fin 3) where
  domain_nonempty := inferInstance
  unary := fun _ _ => True
  binary
    | .lt => (· < ·)
    | .next => fun a b => a < b ∧ ¬ ∃ c, a < c ∧ c < b
    | .extra => fun _ _ => True

private def policy : Vocabulary Symbol where
  role
    | .lt => .strictOrder
    | .next => .successorOf .lt
    | .extra => .arbitrary
  unaryBound := some 1
  binaryBound := some 1

example : finiteStructure.Obeys policy := by
  have hlt : IsStrictTotalOrder (Fin 3) (fun a b => a < b) := inferInstance
  intro s
  cases s with
  | lt => exact hlt
  | next => exact ⟨hlt, fun _ _ => Iff.rfl⟩
  | extra => trivial

example : policy.AllowsSignature Unit := by
  have h : {s : Symbol | policy.role s = .arbitrary} = {Symbol.extra} := by
    ext s
    cases s <;> simp [policy]
  constructor
  · intro k hk
    have ek : 1 = k := Option.some.inj hk
    subst k
    simp [ENat.card_eq_coe_fintype_card]
  · intro k hk
    have ek : 1 = k := Option.some.inj hk
    subst k
    simp [h]

end Cslib.Logic.TwoVariableTest
