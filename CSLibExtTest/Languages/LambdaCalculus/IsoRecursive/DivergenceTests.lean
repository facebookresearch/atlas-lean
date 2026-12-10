/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.IsoRecursive.Divergence

/-!
# Tests for iso-recursive types: divergence

* Statement pins for every result of `IsoRecursive.Divergence`.
* The definitions computed on examples: `self(unit)` and its unfolding, and the two steps of
  `fix{τ}(x.x)` taken directly with the rules of `Step`.
* `fix{τ}(x.x)` at the types `unit` and `unit → unit`.
* Negative control: `fix{τ}(x.x)` is not a value and reduces to no value.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.IsoRecursive.Tests.Divergence

/-! ### Statement pins -/

section Pins

variable {Γ : List Ty} {e : Tm} {τ : Ty}

example (a : Ty) (c : ℕ) (s : Ty) : (a.shift 1 c).substAt c s = a := Ty.substAt_shift a c s

example : (Ty.arr (.var 0) (τ.shift 1 0)).unfold = .arr (selfTy τ) τ := selfTy_unfold τ

example : HasType (selfTy τ :: Γ) e τ → HasType Γ (selfIntro e) (selfTy τ) := HasType.selfIntro

example : HasType Γ e (selfTy τ) → HasType Γ (unroll e) τ := HasType.unroll

example : Relation.ReflTransGen Step (unroll (selfIntro e)) (e.subst (selfIntro e)) :=
  unroll_selfIntro e

example : HasType [] fixSelf τ := fixSelf_hasType τ

example : Step fixSelf (.app (.lam (unroll (.var 0))) (selfIntro (unroll (.var 0)))) ∧
    Step (.app (.lam (unroll (.var 0))) (selfIntro (unroll (.var 0)))) fixSelf :=
  fixSelf_steps

example : ¬ Relation.Normalizable Step fixSelf := fixSelf_not_normalizable

example : ¬ Relation.SN Step fixSelf := fixSelf_not_SN

example : ¬ ∀ (t : Tm) (a : Ty), HasType [] t a → Relation.SN Step t := typed_not_terminating

example :
    (∀ (Γ : List Ty) (t t' : Tm) (a : Ty), HasType Γ t a → Step t t' → HasType Γ t' a) ∧
      (∀ (t : Tm) (a : Ty), HasType [] t a → Value t ∨ ∃ t', Step t t') ∧
      (∀ τ : Ty, HasType [] fixSelf τ) ∧ ¬ Relation.Normalizable Step fixSelf :=
  safety_without_normalization

end Pins

/-! ### The definitions on examples -/

/-- `self(unit)` is `μX. X → unit`. -/
example : selfTy .unit = .mu (.arr (.var 0) .unit) := by decide

/-- The unfolding of `self(unit)` is `self(unit) → unit`. -/
example : (Ty.arr (.var 0) (Ty.unit.shift 1 0)).unfold = .arr (selfTy .unit) .unit := by decide

/-- A free type variable of `τ` is shifted under the binder of `self(τ)`. -/
example : selfTy (.var 0) = .mu (.arr (.var 0) (.var 1)) := by decide

/-- The first step of `fix{τ}(x.x)` cancels its `unfold` against the `fold` of `self{τ}`. -/
example : Step fixSelf (.app (.lam (unroll (.var 0))) (selfIntro (unroll (.var 0)))) :=
  Step.appL (Step.unfoldFold (Value.lam _))

/-- The second step is a beta step back to `fix{τ}(x.x)`. -/
example : Step (.app (.lam (unroll (.var 0))) (selfIntro (unroll (.var 0)))) fixSelf :=
  Step.beta (Value.fold (Value.lam _))

/-- `fix{τ}(x.x)` at type `unit`. -/
example : HasType [] fixSelf .unit := fixSelf_hasType .unit

/-- `fix{τ}(x.x)` at type `unit → unit`. -/
example : HasType [] fixSelf (.arr .unit .unit) := fixSelf_hasType (.arr .unit .unit)

/-! ### Negative control -/

/-- `fix{τ}(x.x)` is an application, not a value. -/
theorem fixSelf_not_value : ¬ Value fixSelf := by
  intro h
  cases h

/-- `fix{τ}(x.x)` reduces to no value: a value would be a normal form that it reaches. -/
theorem fixSelf_reaches_no_value (t : Tm) (h : Relation.ReflTransGen Step fixSelf t) :
    ¬ Value t := fun hv =>
  fixSelf_not_normalizable ⟨t, h, fun ⟨_, hs⟩ => Value.not_step hv hs⟩

end Cslib.Languages.LambdaCalculus.IsoRecursive.Tests.Divergence
