/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.BlameCalculus

/-! # Tests for the blame calculus -/

namespace Cslib.Languages.LambdaCalculus.BlameCalculus

private def sig : Signature Bool := {}

private def labels : LabelOps Bool := ⟨Bool.not, by intro p; cases p <;> rfl⟩

private def natPred : Term Bool := .app (.app (.const .ge) (.var 0)) (.const (.int 0))

private def natTy : Ty Bool := .refine .int natPred

private def num (i : Int) : Term Bool := .const (.int i)

private def tt : Term Bool := .const (.bool true)

private def ff : Term Bool := .const (.bool false)

-- Substitution crosses a lambda without capturing a free variable in its argument.
example : (Term.lam (intTy : Ty Bool) (.var 1)).instantiate (.var 0) = .lam intTy (.var 1) := rfl

-- A refinement has exactly its base-typed binder available in its predicate.
example : WellFormedTy sig labels natTy :=
  .refine (.app (.app (.const _) (.var _)) (.const _))
    (.app (.app (.const rfl) (.var rfl)) (.const rfl))

example : ¬ WellFormedTy sig labels (.refine .bool (.var 1)) := by
  intro h
  cases h with
  | refine _ ht =>
    cases ht with
    | var hx => cases hx

-- The figures' examples: ordinary subtyping reverses the domain; naive subtyping does not.
private theorem nat_subtype_int : Subtype sig labels natTy intTy := .refineLeft (.base .int)

private theorem nat_naive_int : NaiveSubtype sig labels natTy intTy := .refineLeft (.base .int)

example : Subtype sig labels (.arrow intTy natTy) (.arrow natTy intTy) :=
  .arrow nat_subtype_int nat_subtype_int

example : NaiveSubtype sig labels (.arrow natTy natTy) (.arrow intTy intTy) :=
  .arrow nat_naive_int nat_naive_int

example : Compatible (.arrow (intTy : Ty Bool) natTy) (.arrow natTy intTy) :=
  (Subtype.arrow nat_subtype_int nat_subtype_int).compatible

example : Compatible (.arrow natTy natTy) (.arrow intTy intTy) :=
  (NaiveSubtype.arrow nat_naive_int nat_naive_int).compatible

-- Both arrows are well formed, but positive subtyping cannot justify a cast between them.
example : WellFormedTy sig labels (.arrow boolTy intTy) ∧
    WellFormedTy sig labels (.arrow intTy intTy) :=
  ⟨.arrow (.base .bool) (.base .int), .arrow (.base .int) (.base .int)⟩

example : PosSubtype sig labels (.arrow boolTy intTy) (.arrow intTy intTy) :=
  (PosSubtype.incompatible_example (sig := sig) (labels := labels)).1

example : ¬ HasType sig labels .source []
    (.cast (.arrow intTy intTy) (.arrow boolTy intTy) true (.lam boolTy (num 0)))
    (.arrow intTy intTy) := by
  intro h
  cases h with
  | cast _ hc => exact (PosSubtype.incompatible_example (sig := sig) (labels := labels)).2 hc

-- The right-refinement premise actually checks reductions and is not always true.
private theorem entails_true : Entails sig labels intTy intTy tt :=
  ⟨.base .int, fun _ _ _ _ _ _ _ _ => .refl tt⟩

example : PosSubtype sig labels intTy (.refine .int tt) := .refineRight (.base .int) entails_true

example : NegSubtype sig labels intTy (.refine .int ff) := .refineRight (.base .int)

example : ¬ Entails sig labels intTy intTy ff := by
  intro h
  have bad := h.2 true (num 4) (num 4) (.const _) (.const _) (.const rfl) (.const rfl)
    (.next (.baseCast (.const _)) (.refl _))
  change Steps sig labels ff (.term tt) at bad
  cases bad with
  | next step _ => cases step

-- The paper's nonnegative-integer refinement accepts 4 and blames the original label for -4.
example : Steps sig labels (.cast natTy intTy true (num 4))
    (.term (.tagRefine .int natPred (num 4))) := by
  refine .next (.toRefine (.const _)) ?_
  refine .next (.appArg (.lam _ _) (.baseCast (.const _))) ?_
  refine .next (.beta (.const _)) ?_
  refine .next (.testCond (.const _) (.appFn (.primitive (.const _) rfl))) ?_
  refine .next (.testCond (.const _) (.primitive (.const _) rfl)) ?_
  exact .next (.testTrue (.const _)) (.refl _)

example : Steps sig labels (.cast natTy intTy true (num (-4))) (.blame true) := by
  refine .next (.toRefine (.const _)) ?_
  refine .next (.appArg (.lam _ _) (.baseCast (.const _))) ?_
  refine .next (.beta (.const _)) ?_
  refine .next (.testCond (.const _) (.appFn (.primitive (.const _) rfl))) ?_
  refine .next (.testCond (.const _) (.primitive (.const _) rfl)) ?_
  exact .blame (.testFalse (.const _))

private def castsFunction : Term Bool :=
  .app (.cast (.arrow .dyn intTy) (.arrow intTy intTy) true (.lam intTy (.var 0)))
    (.tagDyn boolTy ff)

-- The function cast is compatible and well typed, but a bad argument blames the complement.
example : HasType sig labels .runtime [] castsFunction intTy :=
  .app (.cast (.lam (.var rfl)) (.arrow (.dynRight _) (.base .int)))
    (.tagDyn (.base .bool) (.const _) (.const rfl))

example : Steps sig labels castsFunction (.blame false) := by
  refine .next (.arrowCast (.lam _ _) (.tagDyn (.base .bool) (.const _))) ?_
  refine .blame (.castArg (.appArg (.lam _ _) (.fromDynBlame (.base .bool) (.const _) ?_)))
  intro h
  cases h

end Cslib.Languages.LambdaCalculus.BlameCalculus
