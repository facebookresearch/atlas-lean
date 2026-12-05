/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.PCF.CallByValue

/-!
# Tests for call-by-value PCF and the call-by-name counterexample

Statement pins restate every public declaration of `PCF.CallByValue`, one pin per rule of
`CbvStep`. Boundary tests:
* call by name contracts `(λx. 0) Ω` to `0` in one step;
* the only call-by-value step from `Ω` is to `Ω` itself, and the only call-by-value step from
  `(λx. 0) Ω` is to `(λx. 0) Ω` itself, since its argument is not a value;
* the fixed point of the constant function `λself. 0` steps to `0` by call by value;
* `fix` unfolds only an abstraction: `fix ((λf. f) (λx. x))` first reduces its argument;
* an argument is not reduced before the function is a value;
* on `(λx. succ x) 0` both strategies take the same step.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.PCF.CallByValueTests

open scoped CslibStlc
open Tm

/-! ### Statement pins -/

example {A B : Ty} {f f' : Tm [] (A ⇒ B)} {a : Tm [] A} (h : CbvStep f f') :
    CbvStep (.app f a) (.app f' a) := .appLeft h
example {A B : Ty} {f : Tm [] (A ⇒ B)} {a a' : Tm [] A} (hf : f.Value) (h : CbvStep a a') :
    CbvStep (.app f a) (.app f a') := .appRight hf h
example {A B : Ty} {body : Tm [A] B} {a : Tm [] A} (ha : a.Value) :
    CbvStep (.app (.lam body) a) (body.instantiate a) := .beta ha
example {t t' : Tm [] .nat} (h : CbvStep t t') : CbvStep (.succ t) (.succ t') := .succ h
example {t t' : Tm [] .nat} (h : CbvStep t t') : CbvStep (.pred t) (.pred t') := .pred h
example : CbvStep (.pred .zero) .zero := .predZero
example (n : Nat) : CbvStep (.pred (numeral (n + 1))) (numeral n) := .predSucc n
example {t t' s₁ s₂ : Tm [] .nat} (h : CbvStep t t') :
    CbvStep (.ifz t s₁ s₂) (.ifz t' s₁ s₂) := .ifz h
example {s₁ s₂ : Tm [] .nat} : CbvStep (.ifz .zero s₁ s₂) s₁ := .ifzZero
example (n : Nat) {s₁ s₂ : Tm [] .nat} : CbvStep (.ifz (numeral (n + 1)) s₁ s₂) s₂ :=
  .ifzSucc n
example {A : Ty} {t t' : Tm [] (A ⇒ A)} (h : CbvStep t t') : CbvStep (.fix t) (.fix t') :=
  .fixArg h
example {A : Ty} {body : Tm [A] A} :
    CbvStep (.fix (.lam body)) (body.instantiate (.fix (.lam body))) :=
  .fix

example {A : Ty} : (CbvSteps : Tm [] A → Tm [] A → Prop) = Relation.ReflTransGen CbvStep := rfl
example : loopNat = .fix (.lam (.var .zero)) := rfl
example : discardLoop = .app (.lam .zero) loopNat := rfl
example : Eval discardLoop .zero := eval_discardLoop
example : ¬ ∃ v, CbvSteps discardLoop v ∧ v.Value := not_cbvSteps_value_discardLoop
example {u : Tm [] .nat} (hu : CbvSteps discardLoop u) : ∃ u', CbvStep u u' :=
  cbvSteps_discardLoop_step hu

/-! ### Boundary tests -/

/-- `λx. x` at type nat. -/
private abbrev idNat : Tm [] (Ty.nat ⇒ Ty.nat) := .lam (.var .zero)

/-- `λf. f` at type `nat ⇒ nat`. -/
private abbrev idFun : Tm [] ((Ty.nat ⇒ Ty.nat) ⇒ (Ty.nat ⇒ Ty.nat)) := .lam (.var .zero)

private theorem not_value_fix {t : Tm [] (Ty.nat ⇒ Ty.nat)} : ¬ (Tm.fix t).Value := fun h => by
  obtain ⟨n, hn⟩ := h.eq_numeral
  cases n <;> cases hn

/-- Call by name contracts `(λx. 0) Ω` to `0` in one step. -/
example : Step discardLoop .zero := Step.beta

/-- `Ω` steps to itself by call by value. -/
example : CbvStep loopNat loopNat := .fix

/-- The only call-by-value step from `Ω` is to `Ω` itself. -/
example {u : Tm [] .nat} (h : CbvStep loopNat u) : u = loopNat := by
  cases h with
  | fixArg h => cases h
  | fix => rfl

/-- The only call-by-value step from `(λx. 0) Ω` is to `(λx. 0) Ω` itself. -/
example {u : Tm [] .nat} (h : CbvStep discardLoop u) : u = discardLoop := by
  cases h with
  | appLeft h => cases h
  | appRight _ h =>
    cases h with
    | fixArg h => cases h
    | fix => rfl
  | beta ha => exact absurd ha not_value_fix

/-- Regression: the fixed point of the constant function `λself. 0` steps to `0` by call by
value, and so reaches a value. -/
example : CbvStep (.fix (.lam .zero)) (.zero : Tm [] .nat) := .fix

example : ∃ v, CbvSteps (.fix (.lam .zero) : Tm [] .nat) v ∧ v.Value :=
  ⟨.zero, .single .fix, Value.numeral 0⟩

/-- `fix` unfolds only a value: `fix ((λf. f) (λx. x))` first reduces its argument. -/
example {u : Tm [] .nat} (h : CbvStep (.fix (.app idFun idNat)) u) : u = .fix idNat := by
  cases h with
  | fixArg h =>
    cases h with
    | appLeft h => cases h
    | appRight _ h => cases h
    | beta _ => rfl

/-- An argument is not reduced before the function is a value. -/
example {u : Tm [] .nat} (h : CbvStep (.app (.app idFun idNat) (.app idNat .zero)) u) :
    u = .app idNat (.app idNat .zero) := by
  cases h with
  | appLeft h =>
    cases h with
    | appLeft h => cases h
    | appRight _ h => cases h
    | beta _ => rfl
  | appRight hf _ => cases hf

/-- On `(λx. succ x) 0` both strategies take the same step, to `succ 0`. -/
example : CbvStep (.app (.lam (.succ (.var .zero))) .zero) (.succ .zero) :=
  .beta (Value.numeral 0)

example : Step (.app (.lam (.succ (.var .zero))) .zero) (.succ .zero) := Step.beta

end Cslib.Languages.LambdaCalculus.PCF.CallByValueTests
