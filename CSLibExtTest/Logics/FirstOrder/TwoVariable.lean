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

private def unrestricted : Vocabulary Empty where
  role := Empty.elim
  successorOf_strict s := s.elim

private theorem finiteTwo : FinitelySatisfiable unrestricted exactlyTwo := by
  apply (finitelySatisfiable_iff unrestricted exactlyTwo).mpr
  refine ⟨by simp [Vocabulary.AllowsSignature, unrestricted], Bool, equalityModel Bool,
    inferInstance, ?_, exactlyTwo_bool⟩
  intro s
  exact s.elim

example : Satisfiable unrestricted exactlyTwo := finiteTwo.satisfiable

example : ∃ (D : Type 1) (M : Model Empty Empty D), Finite D ∧ M.Obeys unrestricted ∧
    exactlyTwo.Realize M :=
  ((finitelySatisfiable_iff.{0, 0, 1} unrestricted exactlyTwo).mp finiteTwo).2

private inductive Symbol
  | lt | next | le | pre | standalone | extra

private def concreteNext (a b : Fin 3) : Prop := b.val = a.val + 1

private theorem concreteNext_ok : IsSuccessorOf concreteNext ((· < ·) : Fin 3 → Fin 3 → Prop) := by
  intro a b
  change b.val = a.val + 1 ↔ a.val < b.val ∧
    ¬ ∃ c : Fin 3, a.val < c.val ∧ c.val < b.val
  constructor
  · intro h
    refine ⟨by omega, ?_⟩
    rintro ⟨c, ha, hb⟩
    omega
  · rintro ⟨h, hgap⟩
    by_contra hne
    have hb : a.val + 1 < b.val := by omega
    let c : Fin 3 := ⟨a.val + 1, by omega⟩
    exact hgap ⟨c, Nat.lt_succ_self _, hb⟩

private def coarseOrder (a b : Fin 3) : Prop := a.val / 2 ≤ b.val / 2

private def finiteStructure : Model Unit Symbol (Fin 3) where
  domain_nonempty := inferInstance
  unary := fun _ _ => True
  binary
    | .lt => (· < ·)
    | .next => concreteNext
    | .le => (· ≤ ·)
    | .pre => coarseOrder
    | .standalone => concreteNext
    | .extra => fun _ _ => True

private def policy : Vocabulary Symbol where
  role
    | .lt => .strictOrder
    | .next => .successorOf .lt
    | .le => .linearOrder
    | .pre => .totalPreorder
    | .standalone => .successor
    | .extra => .arbitrary
  successorOf_strict := by
    intro s t h
    cases s <;> cases t <;> cases h
    rfl
  unaryBound := some 1
  binaryBound := some 1

private theorem finiteStructure_ok : finiteStructure.Obeys policy := by
  have hlt : IsStrictTotalOrder (Fin 3) (fun a b => a < b) := inferInstance
  intro s
  cases s with
  | lt => exact hlt
  | next => exact concreteNext_ok
  | le => exact (by infer_instance : IsLinearOrder (Fin 3) (· ≤ ·))
  | pre =>
    change IsPreorder (Fin 3) coarseOrder ∧ Std.Total coarseOrder
    exact ⟨{ refl := fun _ => le_rfl, trans := fun _ _ _ h k => le_trans h k },
      ⟨fun _ _ => le_total _ _⟩⟩
  | standalone => exact ⟨(· < ·), hlt, concreteNext_ok⟩
  | extra => trivial

example : coarseOrder 0 1 ∧ coarseOrder 1 0 ∧ (0 : Fin 3) ≠ 1 := by
  unfold coarseOrder
  decide

example : ¬ IsSuccessorOf ((· < ·) : Fin 3 → Fin 3 → Prop) (· < ·) := by
  intro h
  have h02 : (0 : Fin 3) < 2 := by decide
  exact ((h 0 2).mp h02).2 ⟨1, by decide, by decide⟩

example : IsStrictTotalOrder (Fin 3) (finiteStructure.binary .lt) :=
  finiteStructure_ok.strictOrder_of_successorOf (s := .next) rfl

example : (finiteStructure.transport (Equiv.ulift.symm : Fin 3 ≃ ULift.{1} (Fin 3))).Obeys policy :=
  finiteStructure_ok.transport _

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
