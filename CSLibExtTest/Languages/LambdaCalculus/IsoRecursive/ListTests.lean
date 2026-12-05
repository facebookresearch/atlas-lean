/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.IsoRecursive.Divergence

/-!
# Tests for iso-recursive types: lists

Harper, *Practical Foundations for Programming Languages* (2nd ed.), Section 20.2: with eager
sums and products, the recursive type `NatList = μL. 1 + Nat × L` holds finite lists of natural
numbers, where `Nat = μN. 1 + N`.

* `Nat` and `NatList`, their unfoldings, and the difference between `NatList` and its unfolding.
* `zero`, `one`, `nil = fold (inl unit)` and `cons = λn. λl. fold (inr (pair n l))` have types
  `Nat`, `Nat`, `NatList` and `Nat → NatList → NatList`; the list `[1, 0]` has type `NatList`.
* `isNil` and `head`, by case analysis on `unfold l`, reduce to the expected values on `nil` and
  on `cons one nil`, and preservation holds along those runs.
* `fix{τ}(x.x)` at type `NatList`.
* Negative control: swapping the branches of the `case` in `head` changes its result on
  `cons one nil`.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.IsoRecursive.Tests.List

/-! ### Types -/

/-- `Nat = μN. 1 + N`. -/
def natTy : Ty := .mu (.sum .unit (.var 0))

/-- `NatList = μL. 1 + Nat × L`; `Nat` is closed, so it needs no shift under the binder. -/
def natListTy : Ty := .mu (.sum .unit (.prod natTy (.var 0)))

/-- Booleans as `1 + 1`: `true = inl unit` and `false = inr unit`. -/
def boolTy : Ty := .sum .unit .unit

/-- The unfolding of `Nat` is `1 + Nat`. -/
theorem natTy_unfold : (Ty.sum .unit (.var 0)).unfold = .sum .unit natTy := by decide

/-- The unfolding of `NatList` is `1 + Nat × NatList`. -/
theorem natListTy_unfold :
    (Ty.sum .unit (.prod natTy (.var 0))).unfold = .sum .unit (.prod natTy natListTy) := by
  decide

/-- `NatList` is not its unfolding: the two are only isomorphic, through `fold` and `unfold`. -/
example : natListTy ≠ .sum .unit (.prod natTy natListTy) := by decide

/-! ### Terms -/

/-- Zero, `fold (inl unit)`. -/
def zero : Tm := .fold (.inl .unit)

/-- The successor of `n`, `fold (inr n)`. -/
def succ (n : Tm) : Tm := .fold (.inr n)

/-- One. -/
def one : Tm := succ zero

/-- The empty list `fold (inl unit)`: the same term as `zero`, at another type. -/
def nil : Tm := .fold (.inl .unit)

/-- `cons = λn. λl. fold (inr (pair n l))`. -/
def cons : Tm := .lam (.lam (.fold (.inr (.pair (.var 1) (.var 0)))))

/-- The list `[1, 0]`. -/
def list10 : Tm := .app (.app cons one) (.app (.app cons zero) nil)

/-- `isNil = λl. case (unfold l) (λ_. true) (λ_. false)`. -/
def isNil : Tm := .lam (.case (.unfold (.var 0)) (.lam (.inl .unit)) (.lam (.inr .unit)))

/-- `head = λl. case (unfold l) (λ_. zero) (λp. fst p)`: the first element of a nonempty list,
and `zero` on the empty list. -/
def head : Tm := .lam (.case (.unfold (.var 0)) (.lam zero) (.lam (.fst (.var 0))))

/-- `head` with the branches of its `case` swapped. -/
def headSwap : Tm := .lam (.case (.unfold (.var 0)) (.lam (.fst (.var 0))) (.lam zero))

/-- `zero` is a value. -/
theorem zero_value : Value zero := Value.fold (Value.inl Value.unit)

/-- `one` is a value. -/
theorem one_value : Value one := Value.fold (Value.inr zero_value)

/-- `nil` is a value. -/
theorem nil_value : Value nil := Value.fold (Value.inl Value.unit)

/-- `zero` and `one` are different terms. -/
theorem zero_ne_one : zero ≠ one := by decide

/-! ### Typing -/

/-- `zero` has type `Nat`. -/
theorem zero_hasType {Γ : List Ty} : HasType Γ zero natTy := by
  refine HasType.fold ?_
  rw [natTy_unfold]
  exact HasType.inl HasType.unit

/-- `one` has type `Nat`. -/
theorem one_hasType {Γ : List Ty} : HasType Γ one natTy := by
  refine HasType.fold ?_
  rw [natTy_unfold]
  exact HasType.inr zero_hasType

/-- `nil` has type `NatList`. -/
theorem nil_hasType {Γ : List Ty} : HasType Γ nil natListTy := by
  refine HasType.fold ?_
  rw [natListTy_unfold]
  exact HasType.inl HasType.unit

/-- `cons` has type `Nat → NatList → NatList`. -/
theorem cons_hasType {Γ : List Ty} : HasType Γ cons (.arr natTy (.arr natListTy natListTy)) := by
  refine HasType.lam (HasType.lam (HasType.fold ?_))
  rw [natListTy_unfold]
  exact HasType.inr (HasType.pair (HasType.var rfl) (HasType.var rfl))

/-- The list `[1, 0]` has type `NatList`. -/
theorem list10_hasType : HasType [] list10 natListTy :=
  HasType.app (HasType.app cons_hasType one_hasType)
    (HasType.app (HasType.app cons_hasType zero_hasType) nil_hasType)

/-- `cons one nil` has type `NatList`. -/
theorem consOneNil_hasType : HasType [] (.app (.app cons one) nil) natListTy :=
  HasType.app (HasType.app cons_hasType one_hasType) nil_hasType

/-- `isNil` has type `NatList → Bool`. -/
theorem isNil_hasType {Γ : List Ty} : HasType Γ isNil (.arr natListTy boolTy) := by
  refine HasType.lam (HasType.case (a := .unit) (b := .prod natTy natListTy) ?_ ?_ ?_)
  · rw [← natListTy_unfold]
    exact HasType.unfold (HasType.var rfl)
  · exact HasType.lam (HasType.inl HasType.unit)
  · exact HasType.lam (HasType.inr HasType.unit)

/-- `head` has type `NatList → Nat`. -/
theorem head_hasType {Γ : List Ty} : HasType Γ head (.arr natListTy natTy) := by
  refine HasType.lam (HasType.case (a := .unit) (b := .prod natTy natListTy) ?_ ?_ ?_)
  · rw [← natListTy_unfold]
    exact HasType.unfold (HasType.var rfl)
  · exact HasType.lam zero_hasType
  · exact HasType.lam (HasType.fst (HasType.var rfl))

/-! ### Runs -/

/-- `cons one nil` evaluates to the value `fold (inr (pair one nil))`. -/
theorem consOneNil_run :
    Relation.ReflTransGen Step (.app (.app cons one) nil) (.fold (.inr (.pair one nil))) := by
  refine .head (Step.appL (Step.beta one_value)) ?_
  exact .single (Step.beta nil_value)

/-- `isNil nil` evaluates to `true`. -/
theorem isNil_nil_run : Relation.ReflTransGen Step (.app isNil nil) (.inl .unit) := by
  refine .head (Step.beta nil_value) ?_
  refine .head (Step.caseL (Step.unfoldFold (Value.inl Value.unit))) ?_
  refine .head (Step.caseInl Value.unit) ?_
  exact .single (Step.beta Value.unit)

/-- `isNil (cons one nil)` evaluates to `false`. -/
theorem isNil_cons_run :
    Relation.ReflTransGen Step (.app isNil (.app (.app cons one) nil)) (.inr .unit) := by
  refine .head (Step.appR (Value.lam _) (Step.appL (Step.beta one_value))) ?_
  refine .head (Step.appR (Value.lam _) (Step.beta nil_value)) ?_
  refine .head (Step.beta (Value.fold (Value.inr (Value.pair one_value nil_value)))) ?_
  refine .head (Step.caseL (Step.unfoldFold (Value.inr (Value.pair one_value nil_value)))) ?_
  refine .head (Step.caseInr (Value.pair one_value nil_value)) ?_
  exact .single (Step.beta (Value.pair one_value nil_value))

/-- `head nil` evaluates to `zero`. -/
theorem head_nil_run : Relation.ReflTransGen Step (.app head nil) zero := by
  refine .head (Step.beta nil_value) ?_
  refine .head (Step.caseL (Step.unfoldFold (Value.inl Value.unit))) ?_
  refine .head (Step.caseInl Value.unit) ?_
  exact .single (Step.beta Value.unit)

/-- `head (cons one nil)` evaluates to `one`. -/
theorem head_cons_run :
    Relation.ReflTransGen Step (.app head (.app (.app cons one) nil)) one := by
  refine .head (Step.appR (Value.lam _) (Step.appL (Step.beta one_value))) ?_
  refine .head (Step.appR (Value.lam _) (Step.beta nil_value)) ?_
  refine .head (Step.beta (Value.fold (Value.inr (Value.pair one_value nil_value)))) ?_
  refine .head (Step.caseL (Step.unfoldFold (Value.inr (Value.pair one_value nil_value)))) ?_
  refine .head (Step.caseInr (Value.pair one_value nil_value)) ?_
  refine .head (Step.beta (Value.pair one_value nil_value)) ?_
  exact .single (Step.fstPair one_value nil_value)

/-- Preservation along the run of `head (cons one nil)`: its value `one` has type `Nat`. -/
example : HasType [] one natTy :=
  preservation_steps (HasType.app head_hasType consOneNil_hasType) head_cons_run

/-- Preservation along the run of `isNil (cons one nil)`: its value `false` has type `Bool`. -/
example : HasType [] (.inr .unit) boolTy :=
  preservation_steps (HasType.app isNil_hasType consOneNil_hasType) isNil_cons_run

/-- Safety along the run of `head nil`. -/
example : Value zero ∨ ∃ t'', Step zero t'' :=
  safety (HasType.app head_hasType nil_hasType) head_nil_run

/-! ### Divergence at a list type -/

/-- `fix{τ}(x.x)` at type `NatList`. -/
example : HasType [] fixSelf natListTy := fixSelf_hasType natListTy

/-! ### Negative control -/

/-- `head` with swapped branches evaluates `cons one nil` to `zero`. -/
theorem headSwap_cons_run :
    Relation.ReflTransGen Step (.app headSwap (.app (.app cons one) nil)) zero := by
  refine .head (Step.appR (Value.lam _) (Step.appL (Step.beta one_value))) ?_
  refine .head (Step.appR (Value.lam _) (Step.beta nil_value)) ?_
  refine .head (Step.beta (Value.fold (Value.inr (Value.pair one_value nil_value)))) ?_
  refine .head (Step.caseL (Step.unfoldFold (Value.inr (Value.pair one_value nil_value)))) ?_
  refine .head (Step.caseInr (Value.pair one_value nil_value)) ?_
  exact .single (Step.beta (Value.pair one_value nil_value))

/-- Swapping the branches of the `case` in `head` changes its result on `cons one nil`: `zero`
instead of `one`. -/
theorem headSwap_changes_result :
    Relation.ReflTransGen Step (.app headSwap (.app (.app cons one) nil)) zero ∧
      Relation.ReflTransGen Step (.app head (.app (.app cons one) nil)) one ∧ zero ≠ one :=
  ⟨headSwap_cons_run, head_cons_run, zero_ne_one⟩

end Cslib.Languages.LambdaCalculus.IsoRecursive.Tests.List
