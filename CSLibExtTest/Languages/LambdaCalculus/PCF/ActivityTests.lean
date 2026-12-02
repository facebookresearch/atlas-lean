/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.PCF.Activity

/-!
# Tests for the activity lemma for PCF

* `λx. zero` ignores its argument, so the second alternative of `diverges_or_ignores₁` can
  hold.
* `λx. x`, `λx y. ifz x 0 y` and `λf. f 0` are strict: applied to `loop`, they diverge. For
  the last one the argument has a function type.
* `λy. loop nat` is a value of function type that denotes `⊥`. `λf. f 0` applied to it
  diverges as well, which uses the hypothesis on denotations rather than on `loop` itself.
* The uniform alternative of `activity` can fail: it fails for the term `x`.
* `x` is active in `pred x`, but not in `(λy. y) x`, although the latter is strict in `x`: the
  variable `activity` selects need not be active in the original term.
* `λx y. y` is strict in its second argument and not in its first, which pins the direction from
  binders to arguments in `activity_app₂`.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.PCF.ActivityTests

open scoped CslibStlc
open Tm

/-- The identity function `λx. x` on natural numbers. -/
def idNat : Tm [] (Ty.nat ⇒ Ty.nat) := .lam (.var .zero)

/-- The function `λx y. ifz x 0 y`, strict in its first argument. -/
def ifzTm : Tm [] (Ty.nat ⇒ Ty.nat ⇒ Ty.nat) :=
  .lam (.lam (.ifz (.var (.succ .zero)) .zero (.var .zero)))

/-- The function `λf. f 0`, which applies its argument to zero. -/
def applyZero : Tm [] ((Ty.nat ⇒ Ty.nat) ⇒ Ty.nat) := .lam (.app (.var .zero) .zero)

/-- The function `λy. fix (λx. x)`: a value of function type that denotes `⊥`. -/
def lamLoop : Tm [] (Ty.nat ⇒ Ty.nat) := .lam (.fix (.lam (.var .zero)))

/-- `λx. zero` applied to any closed term evaluates to the same numeral. -/
theorem const_zero_ignores :
    ∃ n : ℕ, ∀ P : Tm [] .nat, Eval (.app (.lam .zero) P) (numeral n) := by
  exact ⟨0, fun P => .app .lam .zero⟩

/-- `λx. x` applied to `loop nat` has no evaluation. -/
theorem idNat_strict : ¬ ∃ v, Eval (.app idNat (loop .nat)) v := by
  rcases diverges_or_ignores₁ idNat with h | ⟨n, hn⟩
  · exact h
  · have h0 : Eval (.app idNat (numeral 0)) (numeral 0) := .app .lam (Eval.numeral 0)
    have h1 : Eval (.app idNat (numeral 1)) (numeral 1) := .app .lam (Eval.numeral 1)
    exact absurd (numeral_injective ((Eval.deterministic (hn _) h0).symm.trans
      (Eval.deterministic (hn _) h1))) Nat.zero_ne_one

/-- `λx y. ifz x 0 y` applied to `loop nat` and any closed term has no evaluation. -/
theorem ifzTm_strict_first (P : Tm [] .nat) :
    ¬ ∃ v, Eval (.app (.app ifzTm (loop .nat)) P) v := by
  have h : Eval (.app (.app ifzTm (numeral 0)) (numeral 1)) (numeral 0) :=
    .app (.app .lam .lam) (.ifzZero .zero .zero)
  rcases activity_app₂ ifzTm (numeral 0) (numeral 1) h with hall | hdiv | hdiv
  · have h1 : Eval (.app (.app ifzTm (numeral 1)) (numeral 1)) (numeral 1) :=
      .app (.app .lam .lam) (.ifzSucc (Eval.numeral 1) (Eval.numeral 1))
    exact absurd (numeral_injective (Eval.deterministic (hall _ _) h1)) Nat.zero_ne_one
  · exact hdiv (loop .nat) P (denote_loop .nat)
  · exact absurd ⟨_, .app (.app .lam .lam) (.ifzZero .zero .zero)⟩
      (hdiv (numeral 0) (loop .nat) (denote_loop .nat))

/-- `λf. f 0` applied to `loop (nat → nat)` has no evaluation. -/
theorem applyZero_loop : ¬ ∃ v, Eval (.app applyZero (loop (Ty.nat ⇒ Ty.nat))) v := by
  rcases diverges_or_ignores₁ applyZero with h | ⟨n, hn⟩
  · exact h
  · have h0 : Eval (.app applyZero idNat) (numeral 0) := .app .lam (.app .lam .zero)
    have h1 : Eval (.app applyZero (.lam (.succ .zero))) (numeral 1) :=
      .app .lam (.app .lam (.succ .zero))
    exact absurd (numeral_injective ((Eval.deterministic (hn _) h0).symm.trans
      (Eval.deterministic (hn _) h1))) Nat.zero_ne_one

/-- The value `λy. fix (λx. x)` denotes `⊥`. -/
theorem denote_lamLoop : denote lamLoop PUnit.unit = ⊥ := by
  refine OmegaCompletePartialOrder.ContinuousHom.ext _ _ fun a => ?_
  change denote (.fix (.lam (.var .zero)) : Tm [Ty.nat] Ty.nat) ((PUnit.unit, a) : Env [Ty.nat]) =
    (⊥ : Ty.dom .nat)
  rw [denote_fix]
  exact le_bot_iff.mp (OmegaCompletePartialOrder.ContinuousHom.lfp_le _ le_rfl)

/-- `λf. f 0` applied to the value `λy. fix (λx. x)` has no evaluation. -/
theorem applyZero_lamLoop : ¬ ∃ v, Eval (.app applyZero lamLoop) v := by
  have h0 : Eval (.app applyZero idNat) (numeral 0) := .app .lam (.app .lam .zero)
  rcases activity_app₁ applyZero idNat h0 with hall | hdiv
  · have h1 : Eval (.app applyZero (.lam (.succ .zero))) (numeral 1) :=
      .app .lam (.app .lam (.succ .zero))
    exact absurd (numeral_injective (Eval.deterministic (hall _) h1)) Nat.zero_ne_one
  · exact hdiv lamLoop denote_lamLoop

/-- Not every closed instance of the term `x : nat` evaluates to `0`. -/
theorem var_not_uniform :
    ¬ ∀ σ' : Sub [Ty.nat] [], Eval (subst σ' (.var .zero)) (numeral 0) := by
  intro h
  exact Nat.one_ne_zero
    (numeral_injective (Eval.deterministic (Eval.numeral 1) (h (Sub.single (numeral 1)))))

/-- `x` is active in `pred x`. -/
theorem active_pred_var :
    Active (.zero : Var [Ty.nat] Ty.nat) (.pred (.var .zero) : Tm [Ty.nat] Ty.nat) :=
  .pred .var

/-- The term `(λy. y) x` of type `nat` in the context `[nat]`. -/
def idApVar : Tm [Ty.nat] .nat := .app (.lam (.var .zero)) (.var .zero)

/-- `x` is not active in `(λy. y) x`: activity does not look inside the argument. -/
theorem not_active_idApVar : ¬ Active (.zero : Var [Ty.nat] Ty.nat) idApVar := by
  intro h
  cases h with
  | app hf => nomatch hf

/-- `(λy. y) x` is nevertheless strict in `x`: filling `x` with `loop nat` gives a term with no
evaluation. -/
theorem idApVar_strict : ¬ ∃ v, Eval (subst (Sub.single (loop .nat)) idApVar) v := by
  have h0 : Eval (subst (Sub.single (numeral 0)) idApVar) (numeral 0) :=
    .app .lam (Eval.numeral 0)
  rcases activity idApVar (Sub.single (numeral 0)) h0 with hall | ⟨B, x, hx⟩
  · have h1 : Eval (subst (Sub.single (numeral 1)) idApVar) (numeral 1) :=
      .app .lam (Eval.numeral 1)
    exact absurd (numeral_injective (Eval.deterministic (hall _) h1)) Nat.zero_ne_one
  · cases x with
    | zero => exact hx (Sub.single (loop .nat)) (denote_loop .nat)
    | succ y => exact nomatch y

/-- The function `λx y. y`, which returns its second argument. -/
def secondTm : Tm [] (Ty.nat ⇒ Ty.nat ⇒ Ty.nat) := .lam (.lam (.var .zero))

/-- `λx y. y` gives different results on second arguments `0` and `1`. -/
theorem secondTm_zero_one :
    Eval (.app (.app secondTm (numeral 0)) (numeral 0)) (numeral 0) ∧
      Eval (.app (.app secondTm (numeral 0)) (numeral 1)) (numeral 1) :=
  ⟨.app (.app .lam .lam) (Eval.numeral 0), .app (.app .lam .lam) (Eval.numeral 1)⟩

/-- `λx y. y` applied to `loop nat` and `0` evaluates to `0`: it is not strict in its first
argument. -/
theorem secondTm_loop_zero : Eval (.app (.app secondTm (loop .nat)) (numeral 0)) (numeral 0) :=
  .app (.app .lam .lam) (Eval.numeral 0)

/-- `λx y. y` applied to any closed term and `loop nat` has no evaluation. The first and second
alternatives of `activity_app₂` are refuted by the two examples above, so the third one, about
the second argument, must hold. -/
theorem secondTm_strict_second (P : Tm [] .nat) :
    ¬ ∃ v, Eval (.app (.app secondTm P) (loop .nat)) v := by
  rcases activity_app₂ secondTm (numeral 0) (numeral 0) secondTm_zero_one.1 with
    hall | hdiv | hdiv
  · exact absurd (numeral_injective (Eval.deterministic (hall _ _) secondTm_zero_one.2))
      Nat.zero_ne_one
  · exact absurd ⟨_, secondTm_loop_zero⟩ (hdiv (loop .nat) (numeral 0) (denote_loop .nat))
  · exact hdiv P (loop .nat) (denote_loop .nat)

end Cslib.Languages.LambdaCalculus.PCF.ActivityTests
