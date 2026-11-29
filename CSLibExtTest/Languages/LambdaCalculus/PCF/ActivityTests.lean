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

end Cslib.Languages.LambdaCalculus.PCF.ActivityTests
