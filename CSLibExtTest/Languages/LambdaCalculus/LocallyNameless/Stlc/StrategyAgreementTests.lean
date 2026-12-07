/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.LocallyNameless.Stlc.StrategyAgreement

/-!
# Tests for call-by-value and call-by-name agreement on simply typed terms

Statement pins restate every public declaration of `StrategyAgreement` with exactly the instance
assumptions of its declaration, so an added hypothesis or a drifted statement fails here.

Boundary tests:
* the two strategies stop at different values of `(λx. λy. x) ((λz. z) (λz. z))`, and the two
  values share a β-reduct, so agreement holds only up to β;
* call by value does not fire a β-redex whose argument is not a value;
* call by value does not reduce an argument before the function is a value;
* nothing reduces under an abstraction;
* call by value does not reduce the function of an application whose argument is a dangling
  bound index, even when the function can step;
* the agreement theorem applies to a concrete closed typed term.
-/

@[expose] public section

universe u v

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc.StrategyAgreementTests

open Untyped Untyped.Term StrategyAgreement

/-! ### Statement pins -/

section Pins

variable {Var : Type u} {Base : Type v}

example {M N : Term Var} (hM : LC (abs M)) (hN : Value N) : CBV (app (abs M) N) (M ^ N) :=
  CBV.beta hM hN

example {M M' N : Term Var} (hN : LC N) (h : CBV M M') : CBV (app M N) (app M' N) :=
  CBV.appFun hN h

example {V N N' : Term Var} (hV : Value V) (h : CBV N N') : CBV (app V N) (app V N') :=
  CBV.appArg hV h

example {a b : Term Var} (h : CBV a b) : FullBeta a b := h.fullBeta

example {a b : Term Var} (h : CBN a b) : FullBeta a b := cbn_fullBeta h

example {t : Term Var} {τ : Ty Base} (ht : Typing [] t τ) : t.Value ∨ ∃ t', CBV t t' :=
  cbv_progress ht

example {t : Term Var} {τ : Ty Base} (ht : Typing [] t τ) : t.Value ∨ ∃ t', CBN t t' :=
  cbn_progress ht

example [HasFresh Var] {t : Term Var} {τ : Ty Base} (ht : Typing [] t τ) :
    ∃ v, Relation.ReflTransGen CBV t v ∧ v.Value :=
  cbv_terminates ht

example [HasFresh Var] {t : Term Var} {τ : Ty Base} (ht : Typing [] t τ) :
    ∃ w, Relation.ReflTransGen CBN t w ∧ w.Value :=
  cbn_terminates ht

example [HasFresh Var] {t n n' : Term Var} (hn : Relation.ReflTransGen FullBeta t n)
    (hnorm : Relation.Normal FullBeta n) (hn' : Relation.ReflTransGen FullBeta t n')
    (hnorm' : Relation.Normal FullBeta n') : n = n' :=
  normalForm_unique hn hnorm hn' hnorm'

example [HasFresh Var] {t : Term Var} {τ : Ty Base} (ht : Typing [] t τ) :
    ∃ v w n, Relation.ReflTransGen CBV t v ∧ v.Value ∧ Relation.ReflTransGen CBN t w ∧
      w.Value ∧ Relation.ReflTransGen FullBeta t n ∧ Relation.Normal FullBeta n ∧
      Relation.ReflTransGen FullBeta v n ∧ Relation.ReflTransGen FullBeta w n :=
  agreement ht

end Pins

/-! ### Boundary tests -/

section Boundary

variable {Var : Type u} {Base : Type v}

/-- `λx. x`. -/
private abbrev idTm : Term Var := abs (bvar 0)

/-- `λx. λy. x`. -/
private abbrev constTm : Term Var := abs (abs (bvar 1))

/-- `(λx. λy. x) ((λz. z) (λz. z))`. -/
private abbrev twoValues : Term Var := app constTm (app idTm idTm)

private theorem idTm_lc : LC (idTm : Term Var) :=
  LC.abs ∅ _ fun x _ => by exact LC.fvar x

private theorem constTm_lc : LC (constTm : Term Var) :=
  LC.abs ∅ _ fun x _ => LC.abs {x} _ fun _ _ => by exact LC.fvar x

private theorem idTm_typed (σ : Ty Base) : Typing ([] : Context Var (Ty Base)) idTm (σ ⤳ σ) :=
  Typing.abs ∅ fun _ _ => by
    exact Typing.var (List.nodupKeys_singleton _) (List.mem_singleton_self _)

/-- Call by value reduces the argument first and stops at `λy. λz. z`. -/
example : Relation.ReflTransGen CBV (twoValues : Term Var) (abs idTm) :=
  .tail (.single (CBV.appArg (Value.abs _ constTm_lc) (CBV.beta idTm_lc (Value.abs _ idTm_lc))))
    (CBV.beta constTm_lc (Value.abs _ idTm_lc))

/-- Call by name fires the outer redex at once and stops at `λy. (λz. z) (λz. z)`. -/
example : CBN (twoValues : Term Var) (abs (app idTm idTm)) :=
  CBN.base (Beta.beta constTm_lc (LC.app idTm_lc idTm_lc))

/-- Both stopping points are values. -/
example : (abs idTm : Term Var).Value ∧ (abs (app idTm idTm) : Term Var).Value :=
  ⟨Value.abs _ (LC.abs ∅ _ fun _ _ => by exact idTm_lc),
    Value.abs _ (LC.abs ∅ _ fun _ _ => by exact LC.app idTm_lc idTm_lc)⟩

/-- The two values differ. -/
example : (abs idTm : Term Var) ≠ abs (app idTm idTm) := by
  intro h
  cases h

/-- The two values share the β-reduct `λy. λz. z`. -/
example : FullBeta (abs (app idTm idTm) : Term Var) (abs idTm) :=
  Xi.abs ∅ fun _ _ => by exact Xi.base (Beta.beta idTm_lc idTm_lc)

/-- Call by value does not fire `(λx. λy. x) ((λz. z) (λz. z))` while its argument is not a value:
its only step reduces the argument. -/
example {w : Term Var} (h : CBV (twoValues : Term Var) w) : w = app constTm idTm := by
  cases h with
  | beta _ hv => cases hv
  | appFun _ h => cases h
  | appArg _ h =>
    cases h with
    | beta _ _ => rfl
    | appFun _ h => cases h
    | appArg _ h => cases h

/-- Call by value reduces the function of `((λz. z) (λz. z)) ((λz. z) (λz. z))` before its
argument. -/
example {w : Term Var} (h : CBV (app (app idTm idTm) (app idTm idTm) : Term Var) w) :
    w = app idTm (app idTm idTm) := by
  cases h with
  | appFun _ h =>
    cases h with
    | beta _ _ => rfl
    | appFun _ h => cases h
    | appArg _ h => cases h
  | appArg hV _ => cases hV

/-- Nothing reduces under an abstraction. -/
example {w : Term Var} (h : CBV (abs (app idTm idTm) : Term Var) w) : False := by
  cases h

/-- Call by value does not reduce the function `(λz. z) (λz. z)` of an application whose argument
is the dangling bound index `0`, though the function alone steps. -/
example {w : Term Var} (h : CBV (app (app idTm idTm) (bvar 0) : Term Var) w) : False := by
  cases h with
  | appFun hN _ => cases hN
  | appArg hV _ => cases hV

/-- The agreement theorem on the closed typed term `(λx. x) (λx. x)`. -/
example [HasFresh Var] (σ : Ty Base) :
    ∃ v w n, Relation.ReflTransGen CBV (app idTm idTm : Term Var) v ∧ v.Value ∧
      Relation.ReflTransGen CBN (app idTm idTm) w ∧ w.Value ∧
      Relation.ReflTransGen FullBeta (app idTm idTm) n ∧ Relation.Normal FullBeta n ∧
      Relation.ReflTransGen FullBeta v n ∧ Relation.ReflTransGen FullBeta w n :=
  agreement (Typing.app (idTm_typed (σ ⤳ σ)) (idTm_typed σ))

end Boundary

end Cslib.LambdaCalculus.LocallyNameless.Stlc.StrategyAgreementTests
