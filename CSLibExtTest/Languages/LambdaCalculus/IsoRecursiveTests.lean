/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.IsoRecursive

/-!
# Tests for iso-recursive types

* Term substitution under a nested `lam` leaves the inner bound variable alone,
  shifts the substituted term, and lowers free variables; beta reduction uses it.
  Substitution at a nonzero index replaces exactly that variable.
* Type substitution under a nested `mu` leaves the inner bound variable alone,
  shifts the substituted type, and lowers free variables, also at a nonzero
  index.
* Unfolding a recursive type, and `progress` on a closed `unfold (fold unit)`.
* Products and sums: shifting and substitution pass through pairs, projections, injections and
  `case` without binding; the contractions for `fst`, `snd` and `case`; typing of a `case`; and
  `progress` on a closed projection.
* The reduction strategy: a `case` never reduces inside its branches, a pair reduces its right
  component only once its left component is a value, and a projection of a pair waits until both
  components are values.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.IsoRecursive.Tests

/-- The unit term is a value. -/
example : Value Tm.unit := Value.unit

/-- Unfolding a folded unit steps to the unit. -/
example : Step (Tm.unfold (Tm.fold Tm.unit)) Tm.unit :=
  Step.unfoldFold Value.unit

/-! ### Term substitution -/

/-- `(λ. λ. 0) unit` reduces to `λ. 0`: the inner bound variable is kept. -/
example : Step (.app (.lam (.lam (.var 0))) .unit) (.lam (.var 0)) :=
  Step.beta Value.unit

/-- `(λ. λ. 1) (λ. 0)` reduces to `λ. λ. 0`: the outer variable is replaced. -/
example :
    Step (.app (.lam (.lam (.var 1))) (.lam (.var 0))) (.lam (.lam (.var 0))) :=
  Step.beta (Value.lam _)

/-- Substituting the free variable `0` under a `lam` shifts it to `1`. -/
example : Tm.subst (.lam (.var 1)) (.var 0) = .lam (.var 1) := by decide

/-- Free variables above the substituted one are lowered, also under `lam`. -/
example : Tm.subst (.app (.var 3) (.lam (.var 2))) .unit =
    .app (.var 2) (.lam (.var 1)) := by decide

/-- Substituting `var 0` for index `1` in `var 1` gives `var 0`. -/
example : Tm.substAt (.var 1) 1 (.var 0) = .var 0 := by decide

/-- At index `1`, variable `0` is kept and variable `2` is lowered. -/
example : Tm.substAt (.app (.var 0) (.var 2)) 1 .unit =
    .app (.var 0) (.var 1) := by decide

/-- At index `1` under a `lam`, the target is `var 2` and the substituted
`var 0` becomes `var 1`. -/
example : Tm.substAt (.lam (.app (.var 2) (.var 1))) 1 (.var 0) =
    .lam (.app (.var 1) (.var 1)) := by decide

/-! ### Type substitution -/

/-- The inner bound variable of `μ. 0` is kept. -/
example : Ty.subst (.mu (.var 0)) .unit = .mu (.var 0) := by decide

/-- The outer variable under `mu` is replaced. -/
example : Ty.subst (.mu (.arr (.var 1) (.var 0))) .unit =
    .mu (.arr .unit (.var 0)) := by decide

/-- A substituted free type variable is shifted under `mu`. -/
example : Ty.subst (.mu (.var 1)) (.var 0) = .mu (.var 1) := by decide

/-- Free type variables above the substituted one are lowered. -/
example : Ty.subst (.arr (.var 2) (.mu (.var 3))) .unit =
    .arr (.var 1) (.mu (.var 2)) := by decide

/-- Substituting `var 0` for index `1` in `var 1` gives `var 0`. -/
example : Ty.substAt (.var 1) 1 (.var 0) = .var 0 := by decide

/-- At index `1` under a `mu`, the target is `var 2`, the substituted `var 0`
becomes `var 1`, and `var 3` is lowered to `var 2`. -/
example : Ty.substAt (.mu (.arr (.var 2) (.var 3))) 1 (.var 0) =
    .mu (.arr (.var 1) (.var 2)) := by decide

/-- Unfolding `μX. X → unit` gives `(μX. X → unit) → unit`. -/
example : Ty.unfold (.arr (.var 0) .unit) =
    .arr (.mu (.arr (.var 0) .unit)) .unit := by decide

/-! ### Progress -/

/-- `unfold (fold unit)` is closed and well typed at `unit`, through `μX. unit`. -/
theorem unfold_fold_unit_hasType : HasType [] (.unfold (.fold .unit)) .unit :=
  HasType.unfold (a := .unit) (HasType.fold HasType.unit)

example : Value (.unfold (.fold .unit)) ∨ ∃ t', Step (.unfold (.fold .unit)) t' :=
  progress unfold_fold_unit_hasType

/-! ### Products and sums -/

/-- Shifting passes through pairs and injections without binding. -/
example : Tm.shift (.pair (.var 0) (.inl (.var 1))) 1 1 = .pair (.var 0) (.inl (.var 2)) := by
  decide

/-- Substitution reaches the scrutinee and both branches of a `case`; only the `lam` of a branch
raises the index. -/
example : Tm.subst (.case (.var 0) (.lam (.var 1)) (.var 2)) .unit =
    .case .unit (.lam .unit) (.var 1) := by decide

/-- Shifting reaches the scrutinee, both branches and the components of projections and
injections, in order; under the `lam` of a branch the cutoff rises. -/
example : Tm.shift (.case (.fst (.var 0)) (.snd (.var 1)) (.inr (.inl (.lam (.var 2))))) 1 1 =
    .case (.fst (.var 0)) (.snd (.var 2)) (.inr (.inl (.lam (.var 3)))) := by decide

/-- Substitution reaches both components of a pair, in order. -/
example : Tm.subst (.pair (.var 0) (.inr (.var 1))) .unit = .pair .unit (.inr (.var 0)) := by
  decide

/-- Substitution reaches the arguments of projections and injections. -/
example : Tm.subst (.case (.fst (.var 0)) (.snd (.var 1)) (.inr (.inl (.var 0)))) .unit =
    .case (.fst .unit) (.snd (.var 0)) (.inr (.inl .unit)) := by decide

/-- Type shifting passes through products and sums, in order. -/
example : Ty.shift (.prod (.var 0) (.sum (.var 1) .unit)) 1 1 =
    .prod (.var 0) (.sum (.var 2) .unit) := by decide

/-- Type substitution passes through products and sums, also under `mu`. -/
example : Ty.subst (.mu (.sum .unit (.prod (.var 1) (.var 0)))) .unit =
    .mu (.sum .unit (.prod .unit (.var 0))) := by decide

/-- A pair of values and an injection of a value are values. -/
example : Value (.pair .unit (.inr (.lam (.var 0)))) :=
  Value.pair Value.unit (Value.inr (Value.lam _))

/-- `fst (pair unit (λ. 0))` steps to `unit`. -/
example : Step (.fst (.pair .unit (.lam (.var 0)))) .unit :=
  Step.fstPair Value.unit (Value.lam _)

/-- `snd (pair unit (λ. 0))` steps to `λ. 0`. -/
example : Step (.snd (.pair .unit (.lam (.var 0)))) (.lam (.var 0)) :=
  Step.sndPair Value.unit (Value.lam _)

/-- `case (inl unit) f g` steps to `app f unit`. -/
example : Step (.case (.inl .unit) (.lam (.var 0)) (.lam .unit)) (.app (.lam (.var 0)) .unit) :=
  Step.caseInl Value.unit

/-- `case (inr unit) f g` steps to `app g unit`. -/
example : Step (.case (.inr .unit) (.lam (.var 0)) (.lam .unit)) (.app (.lam .unit) .unit) :=
  Step.caseInr Value.unit

/-- `case (inl unit) (λ. 0) (λ. unit)` has type `unit`. -/
theorem case_inl_hasType :
    HasType [] (.case (.inl .unit) (.lam (.var 0)) (.lam .unit)) .unit :=
  HasType.case (a := .unit) (b := .unit) (HasType.inl HasType.unit) (HasType.lam (HasType.var rfl))
    (HasType.lam HasType.unit)

/-- `fst (pair unit unit)` has type `unit`. -/
theorem fst_pair_hasType : HasType [] (.fst (.pair .unit .unit)) .unit :=
  HasType.fst (HasType.pair HasType.unit HasType.unit)

example : Value (.fst (.pair .unit .unit)) ∨ ∃ t', Step (.fst (.pair .unit .unit)) t' :=
  progress fst_pair_hasType

/-! ### Reduction strategy -/

/-- A `case` does not reduce inside its first branch. -/
example : ¬ Step (.case (.inl .unit) (.app (.lam (.var 0)) .unit) (.lam .unit))
    (.case (.inl .unit) .unit (.lam .unit)) := by
  intro h
  cases h

/-- A `case` does not reduce inside its second branch. -/
example : ¬ Step (.case (.inl .unit) (.lam .unit) (.app (.lam (.var 0)) .unit))
    (.case (.inl .unit) (.lam .unit) .unit) := by
  intro h
  cases h

/-- A pair does not reduce its right component while its left component is not a value. -/
example : ¬ Step (.pair (.app (.lam (.var 0)) .unit) (.app (.lam (.var 0)) .unit))
    (.pair (.app (.lam (.var 0)) .unit) .unit) := by
  intro h
  cases h with
  | pairR hv _ => cases hv

/-- A pair reduces its right component once its left component is a value. -/
example : Step (.pair .unit (.app (.lam (.var 0)) .unit)) (.pair .unit .unit) :=
  Step.pairR Value.unit (Step.beta Value.unit)

/-- A projection of a pair whose right component is not a value does not contract. -/
example : ¬ Step (.fst (.pair .unit (.app (.lam (.var 0)) .unit))) .unit := by
  intro h
  cases h with
  | fstPair _ hw => cases hw

end Cslib.Languages.LambdaCalculus.IsoRecursive.Tests
