/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.CallByName
public import CSLibExt.Languages.LambdaCalculus.LocallyNameless.Untyped.OmegaExamples

/-!
# Lazy call-by-name convergence for locally nameless λ-terms

Lazy evaluation of CSLib's locally nameless untyped λ-terms
(`Cslib.LambdaCalculus.LocallyNameless.Untyped.Term`) as an inductive big-step relation `M ⇓ V`
(`Eval`), following Abramsky's evaluation relation of the lazy λ-calculus and Pitts' call-by-name
rules: an abstraction evaluates to itself, and an application `M N` evaluates to `V` when `M`
evaluates to an abstraction `λ. P` and the body `P`, instantiated with the unevaluated argument
`N`, evaluates to `V`. Evaluation never goes under a binder. A term converges (`Converges`) when
it evaluates to some term.

A term is closed (`Closed`) when it is locally closed and has no free names. On closed terms,
evaluation agrees with CSLib's call-by-name reduction `⭢ₙ`
(`Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.CBN`): a closed term `M` evaluates to `V`
exactly when `M ↠ₙ V` and `V` is an abstraction (`eval_iff_cbn`).

Names come from a type with fresh elements (`HasFresh Var`) wherever closedness has to survive
instantiation: over a one-element name type, local closure of an abstraction holds vacuously.

## Main definitions

- `Closed` : closed terms.
- `Eval` : lazy big-step evaluation, written `M ⇓ V`.
- `Converges` : convergence.

## Main results

- `Eval.isAbs`, `eval_abs_iff` and `Eval.deterministic` : every value is an abstraction, an
  abstraction evaluates only to itself, and evaluation is deterministic.
- `closed_open`, `Eval.closed` and `closed_app_iff` : closedness of instantiated bodies, of
  values and of applications.
- `eval_iff_cbn` : on closed terms, evaluation is call-by-name reduction to an abstraction.
- `not_converges_Omega` : `Ω` does not converge.

## References

- S. Abramsky, *The lazy lambda calculus*, in D. A. Turner (ed.), *Research Topics in Functional
  Programming*, Addison-Wesley, 1990, Definition 2.2.
- A. M. Pitts, *Howe's method for higher-order languages*, in D. Sangiorgi and J. Rutten (eds.),
  *Advanced Topics in Bisimulation and Coinduction*, Cambridge University Press, 2011,
  Section 5.9.
-/

@[expose] public section

namespace Cslib.LambdaCalculus.LocallyNameless.Untyped.LazyConvergence

open Term OmegaExamples
open scoped Term

universe u

variable {Var : Type u}

/-- **Closed terms.** When names have decidable equality, a locally nameless term `M` is closed
when it is locally closed and has no free names. -/
def Closed [DecidableEq Var] (M : Term Var) : Prop := M.LC ∧ M.fv = ∅

/-- **Lazy evaluation.** The big-step evaluation relation `M ⇓ V` of the lazy λ-calculus. An
abstraction evaluates to itself, and an application `M N` evaluates to `V` when `M` evaluates to
an abstraction `λ. P` and the body `P` instantiated with the unevaluated argument `N` evaluates to
`V`. -/
inductive Eval : Term Var → Term Var → Prop
  /-- An abstraction evaluates to itself. -/
  | abs {M : Term Var} : Eval (.abs M) (.abs M)
  /-- An application evaluates through its function part and then the instantiated body. -/
  | app {M N P V : Term Var} : Eval M (.abs P) → Eval (P ^ N) V → Eval (.app M N) V

@[inherit_doc]
scoped infix:50 " ⇓ " => Eval

/-- **Convergence.** A term `M` converges when it evaluates to some term. -/
def Converges (M : Term Var) : Prop := ∃ V, M ⇓ V

/-- **Values are abstractions.** If a term `M` evaluates to `V`, then `V` is an abstraction. -/
theorem Eval.isAbs {M V : Term Var} (h : M ⇓ V) : V.IsAbs := by
  induction h with
  | abs => exact IsAbs.abs _
  | app _ _ _ ih => exact ih

/-- **Abstractions evaluate to themselves.** An abstraction `λ. M` evaluates to `V` if and only if
`V` is `λ. M`. -/
theorem eval_abs_iff {M V : Term Var} : Term.abs M ⇓ V ↔ V = Term.abs M := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Eval.abs

/-- **Evaluation is deterministic.** If a term `M` evaluates to `V` and to `V'`, then `V = V'`. -/
theorem Eval.deterministic {M V V' : Term Var} (h : M ⇓ V) (h' : M ⇓ V') : V = V' := by
  induction h generalizing V' with
  | abs =>
    cases h'
    rfl
  | app _ _ ih₁ ih₂ =>
    cases h' with
    | app h₁' h₂' =>
      cases ih₁ h₁'
      exact ih₂ h₂'

/-- **Instantiated bodies of closed abstractions are closed.** When a fresh name can be chosen
outside every finite set of names (`HasFresh Var`) and names have decidable equality, if the
abstraction `λ. M` and the term `P` are closed, then the body `M` instantiated with `P` is
closed. -/
theorem closed_open [HasFresh Var] [DecidableEq Var] {M P : Term Var}
    (hM : Closed (Term.abs M)) (hP : Closed P) : Closed (M ^ P) := by
  refine ⟨beta_lc hM.1 hP.1, ?_⟩
  have hM₂ : M.fv = ∅ := hM.2
  change (M⟦0 ↝ P⟧).fv = ∅
  rcases open_preserve_not_fvar 0 M P with h | h <;> rw [h]
  · rw [hM₂, hP.2, Finset.empty_union]
  · exact hM₂

/-- **Evaluation preserves closedness.** When a fresh name can be chosen outside every finite set
of names (`HasFresh Var`) and names have decidable equality, if a closed term `M` evaluates to
`V`, then `V` is closed. -/
theorem Eval.closed [HasFresh Var] [DecidableEq Var] {M V : Term Var} (hM : Closed M)
    (h : M ⇓ V) : Closed V := by
  induction h with
  | abs => exact hM
  | app _ _ ih₁ ih₂ =>
    obtain ⟨hlc, hfv⟩ := hM
    cases hlc with
    | app hlc₁ hlc₂ =>
      rw [fv, Finset.union_eq_empty] at hfv
      exact ih₂ (closed_open (ih₁ ⟨hlc₁, hfv.1⟩) ⟨hlc₂, hfv.2⟩)

/-- **Closed applications.** When names have decidable equality, an application `M N` is closed
if and only if `M` and `N` are closed. -/
theorem closed_app_iff [DecidableEq Var] {M N : Term Var} :
    Closed (Term.app M N) ↔ Closed M ∧ Closed N := by
  constructor
  · rintro ⟨hlc, hfv⟩
    rw [fv, Finset.union_eq_empty] at hfv
    cases hlc with
    | app hlc₁ hlc₂ => exact ⟨⟨hlc₁, hfv.1⟩, ⟨hlc₂, hfv.2⟩⟩
  · rintro ⟨⟨hlc₁, hfv₁⟩, ⟨hlc₂, hfv₂⟩⟩
    refine ⟨LC.app hlc₁ hlc₂, ?_⟩
    rw [fv, hfv₁, hfv₂, Finset.empty_union]

/-- **Evaluation is call-by-name reduction to an abstraction.** When a fresh name can be chosen
outside every finite set of names (`HasFresh Var`) and names have decidable equality, a closed
term `M` evaluates to `V` if and only if `M` reduces to `V` by call-by-name reduction and `V` is an
abstraction. -/
theorem eval_iff_cbn [HasFresh Var] [DecidableEq Var] {M V : Term Var} (hM : Closed M) :
    M ⇓ V ↔ (M ↠ₙ V ∧ V.IsAbs) := by
  constructor
  · intro h
    induction h with
    | abs => exact ⟨.refl, IsAbs.abs _⟩
    | app h₁ _ ih₁ ih₂ =>
      obtain ⟨hM₁, hN⟩ := closed_app_iff.mp hM
      have hP := h₁.closed hM₁
      obtain ⟨hs₂, hV⟩ := ih₂ (closed_open hP hN)
      refine ⟨(CBN.steps_app_l_cong (ih₁ hM₁).1 hN.1).trans (.head ?_ hs₂), hV⟩
      exact CBN.base (Beta.beta hP.1 hN.1)
  · have expand : ∀ {A B W : Term Var}, A ⭢ₙ B → B ⇓ W → A ⇓ W := by
      intro A B W hAB hB
      induction hAB generalizing W with
      | base hβ =>
        cases hβ
        exact Eval.app Eval.abs hB
      | app _ _ ih =>
        cases hB with
        | app hB₁ hB₂ => exact Eval.app (ih hB₁) hB₂
    clear hM
    rintro ⟨hs, hV⟩
    induction hs using Relation.ReflTransGen.head_induction_on with
    | refl =>
      cases hV
      exact Eval.abs
    | head hstep _ ih => exact expand hstep ih

/-- **`Ω` diverges.** The term `Ω = (λx. x x) (λx. x x)` does not converge. -/
theorem not_converges_Omega : ¬ Converges (Omega : Term Var) := by
  have key : ∀ {M V : Term Var}, M ⇓ V → M ≠ Omega := by
    intro M V h
    induction h with
    | abs =>
      intro hEq
      simp only [Omega, reduceCtorEq] at hEq
    | app h₁ _ _ ih₂ =>
      intro hEq
      obtain ⟨rfl, rfl⟩ := Term.app.inj hEq
      cases h₁
      exact ih₂ rfl
  rintro ⟨V, h⟩
  exact key h rfl

end Cslib.LambdaCalculus.LocallyNameless.Untyped.LazyConvergence
