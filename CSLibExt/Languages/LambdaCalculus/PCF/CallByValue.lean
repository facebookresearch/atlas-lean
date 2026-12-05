/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.PCF.SmallStep

/-!
# Small-step call-by-value evaluation, and where it disagrees with call by name

`CbvStep t t'` is the call-by-value reduction of closed PCF terms. It reduces the function of an
application and then its argument, contracts a β-redex only when the argument is a value, reduces
the argument of `succ` and `pred` and the test of `ifz`, computes `pred` and `ifz` on numerals,
reduces the argument of `fix` to an abstraction `λb`, and then unfolds `fix (λb)` to the body `b`
with `fix (λb)` substituted for its bound variable. Unfolding to the application
`(λb) (fix (λb))` instead would not work under call by value: that application contracts only
once its argument is a value, and `fix (λb)` never is, so even `fix (λx. 0)` would diverge.

On closed terms of the pure simply typed lambda calculus, with no constants, the two strategies
agree up to β. In PCF they do not. Let `loopNat` be the term `fix (λx. x)` at type nat. Call by
name evaluates `(λx. 0) loopNat` to `0` (`eval_discardLoop`). Call by value must first evaluate
`loopNat`, which only unfolds to itself: no reduct of `(λx. 0) loopNat` is a value
(`not_cbvSteps_value_discardLoop`), and every reduct takes another step
(`cbvSteps_discardLoop_step`).

## References

* G. D. Plotkin, *Call-by-name, call-by-value and the λ-calculus*, Theoretical Computer Science
  1(2):125-159, 1975, Section 1 (the two calling mechanisms and terms on which they differ).
* G. D. Plotkin, *LCF considered as a programming language*, Theoretical Computer Science
  5(3):223-255, 1977 (PCF, with call-by-name evaluation).
* B. C. Pierce et al., *Programming Language Foundations*, Software Foundations vol. 2, chapter
  "More on the simply typed lambda-calculus", section "General recursion" (the call-by-value
  rules for `fix`: reduce its argument, then unfold `fix (λx. t)` to `t` with `fix (λx. t)`
  substituted for `x`).
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.PCF

open scoped CslibStlc

namespace Tm

/-- **Call-by-value reduction step of PCF.** Write $\underline{n}$ for the numeral
$\mathrm{succ}^n\,\mathrm{zero}$, and $b[a]$ for the result of substituting the closed term $a$
for the bound variable of an abstraction body $b$. A value is an abstraction or a numeral.
One-step call-by-value reduction $t \to_v t'$ between closed PCF terms of the same type is the
least relation closed under these rules: $f\,a \to_v f'\,a$ whenever $f \to_v f'$;
$f\,a \to_v f\,a'$ whenever $f$ is a value and $a \to_v a'$; $(\lambda b)\,a \to_v b[a]$ whenever
$a$ is a value; $\mathrm{succ}\,t \to_v \mathrm{succ}\,t'$, $\mathrm{pred}\,t \to_v
\mathrm{pred}\,t'$ and $\mathrm{ifz}\,t\,s_1\,s_2 \to_v \mathrm{ifz}\,t'\,s_1\,s_2$ whenever
$t \to_v t'$; $\mathrm{pred}\,\mathrm{zero} \to_v \mathrm{zero}$ and
$\mathrm{pred}\,\underline{n+1} \to_v \underline{n}$ for every natural number $n$;
$\mathrm{ifz}\,\mathrm{zero}\,s_1\,s_2 \to_v s_1$ and
$\mathrm{ifz}\,\underline{n+1}\,s_1\,s_2 \to_v s_2$ for every natural number $n$;
$\mathrm{fix}\,t \to_v \mathrm{fix}\,t'$ whenever $t \to_v t'$; and
$\mathrm{fix}\,(\lambda b) \to_v b[\mathrm{fix}\,(\lambda b)]$ for every abstraction body $b$. -/
inductive CbvStep : {A : Ty} → Tm [] A → Tm [] A → Prop
  | appLeft {A B : Ty} {f f' : Tm [] (A ⇒ B)} {a : Tm [] A} (h : CbvStep f f') :
      CbvStep (.app f a) (.app f' a)
  | appRight {A B : Ty} {f : Tm [] (A ⇒ B)} {a a' : Tm [] A} (hf : f.Value)
      (h : CbvStep a a') : CbvStep (.app f a) (.app f a')
  | beta {A B : Ty} {body : Tm [A] B} {a : Tm [] A} (ha : a.Value) :
      CbvStep (.app (.lam body) a) (body.instantiate a)
  | succ {t t' : Tm [] .nat} (h : CbvStep t t') : CbvStep (.succ t) (.succ t')
  | pred {t t' : Tm [] .nat} (h : CbvStep t t') : CbvStep (.pred t) (.pred t')
  | predZero : CbvStep (.pred .zero) .zero
  | predSucc (n : Nat) : CbvStep (.pred (numeral (n + 1))) (numeral n)
  | ifz {t t' s₁ s₂ : Tm [] .nat} (h : CbvStep t t') :
      CbvStep (.ifz t s₁ s₂) (.ifz t' s₁ s₂)
  | ifzZero {s₁ s₂ : Tm [] .nat} : CbvStep (.ifz .zero s₁ s₂) s₁
  | ifzSucc (n : Nat) {s₁ s₂ : Tm [] .nat} : CbvStep (.ifz (numeral (n + 1)) s₁ s₂) s₂
  | fixArg {A : Ty} {t t' : Tm [] (A ⇒ A)} (h : CbvStep t t') : CbvStep (.fix t) (.fix t')
  | fix {A : Ty} {body : Tm [A] A} :
      CbvStep (.fix (.lam body)) (body.instantiate (.fix (.lam body)))

/-- **Multi-step call-by-value reduction of PCF.** For closed PCF terms $t$ and $t'$ of the same
type, $t \to_v^* t'$ holds when $t$ reduces to $t'$ in finitely many, possibly zero, one-step
call-by-value reductions; that is, $\to_v^*$ is the reflexive transitive closure of one-step
call-by-value reduction. -/
abbrev CbvSteps {A : Ty} : Tm [] A → Tm [] A → Prop := Relation.ReflTransGen CbvStep

/-- **The term $\Omega$.** $\Omega$ is the closed term $\mathrm{fix}\,(\lambda x.\,x)$ of type
nat. Its call-by-value behaviour is a separate result: it steps only to itself, so
`not_cbvSteps_value_discardLoop` shows that a term containing it reaches no value. -/
abbrev loopNat : Tm [] .nat := .fix (.lam (.var .zero))

/-- **The term $(\lambda x.\,0)\,\Omega$.** The closed term $(\lambda x.\,0)\,\Omega$ of type
nat, where $\Omega = \mathrm{fix}\,(\lambda x.\,x)$. That the two strategies disagree on it is
proved separately, by `eval_discardLoop` and `not_cbvSteps_value_discardLoop`. -/
abbrev discardLoop : Tm [] .nat := .app (.lam .zero) loopNat

private theorem not_value_app_nat {A : Ty} {f : Tm [] (A ⇒ Ty.nat)} {a : Tm [] A} :
    ¬ (Tm.app f a).Value := fun h => by
  obtain ⟨n, hn⟩ := h.eq_numeral
  cases n <;> cases hn

private theorem not_value_fix_nat {t : Tm [] (Ty.nat ⇒ Ty.nat)} : ¬ (Tm.fix t).Value := fun h => by
  obtain ⟨n, hn⟩ := h.eq_numeral
  cases n <;> cases hn

/-- The only call-by-value step from $\Omega$ is to $\Omega$ itself. -/
private theorem loopNat_step {m : Tm [] Ty.nat} (h : CbvStep loopNat m) : m = loopNat := by
  cases h with
  | fixArg h => cases h
  | fix => rfl

private theorem discardLoop_reducts {u : Tm [] Ty.nat} (hu : CbvSteps discardLoop u) :
    u = discardLoop := by
  induction hu with
  | refl => rfl
  | tail _ hs ih =>
    subst ih
    cases hs with
    | appLeft h => cases h
    | appRight _ h => rw [loopNat_step h]
    | beta ha => exact absurd ha not_value_fix_nat

/-- **Call by name evaluates $(\lambda x.\,0)\,\Omega$ to $0$.** With
$\Omega = \mathrm{fix}\,(\lambda x.\,x)$ at type nat, the closed term $(\lambda x.\,0)\,\Omega$
evaluates to $0$ in the call-by-name big-step semantics. The proof uses the single outer
call-by-name β-step, which needs no premise about the argument. -/
theorem eval_discardLoop : Eval discardLoop .zero := by
  exact eval_iff_steps.mpr ⟨.single Step.beta, Value.numeral 0⟩

/-- **Call by value reaches no value from $(\lambda x.\,0)\,\Omega$.** With
$\Omega = \mathrm{fix}\,(\lambda x.\,x)$ at type nat, no closed term reached from
$(\lambda x.\,0)\,\Omega$ by call-by-value reduction is a value. -/
theorem not_cbvSteps_value_discardLoop : ¬ ∃ v, CbvSteps discardLoop v ∧ v.Value := by
  rintro ⟨v, hsteps, hv⟩
  rw [discardLoop_reducts hsteps] at hv
  exact not_value_app_nat hv

/-- **Call by value never stops on $(\lambda x.\,0)\,\Omega$.** With
$\Omega = \mathrm{fix}\,(\lambda x.\,x)$ at type nat, every closed term reached from
$(\lambda x.\,0)\,\Omega$ by call-by-value reduction takes another call-by-value step. -/
theorem cbvSteps_discardLoop_step {u : Tm [] .nat} (hu : CbvSteps discardLoop u) :
    ∃ u', CbvStep u u' := by
  rw [discardLoop_reducts hu]
  exact ⟨_, CbvStep.appRight (Value.lam _) CbvStep.fix⟩

end Tm

end Cslib.Languages.LambdaCalculus.PCF
