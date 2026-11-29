/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.DeBruijn.StlcExtended.SubstitutionLaws
public import CSLibExt.Languages.LambdaCalculus.DeBruijn.StlcExtended.Semantics

/-!
# Termination of the extended simply typed lambda calculus

Every closed term of the extended simply typed lambda calculus evaluates, in finitely many
call-by-value steps of `CSLibExt.Languages.LambdaCalculus.DeBruijn.StlcExtended.Semantics`, to a
value (`terminates_closed`). The proof is Tait's reducibility method. Reducibility of a closed
term is defined by recursion on its type (`Reducible`):
* at a base type, at the unit type and at the boolean type, a term is reducible when it
  terminates;
* at a function type, a term is reducible when it terminates and its application to every
  reducible argument is reducible;
* at a product type, a term is reducible when it evaluates to a pair of reducible values;
* at a sum type, a term is reducible when it evaluates to a left or a right injection of a
  reducible value.

Reducibility is invariant under evaluation. The fundamental lemma (`fundamental`) shows that a
term becomes reducible when all of its free variables are replaced by reducible closed terms.
Its binder cases use `Tm.subst_cons` of
`CSLibExt.Languages.LambdaCalculus.DeBruijn.StlcExtended.SubstitutionLaws`.

The statement is termination of call-by-value evaluation, not strong normalization of full
reduction. The calculus has no recursive types, no fixed-point operator and no eta rules.

## References

* Software Foundations, volume 2 (*Programming Language Foundations*), chapter *Norm*: Tait's
  method for the simply typed lambda calculus with booleans and products.
* P. Sewell, *Semantics of Programming Languages*, lecture notes, University of Cambridge,
  2025-26: §5.1 (products and sums) and Theorem 21 (normalization).
* W. W. Tait, *Intensional interpretations of functionals of finite type I*, Journal of Symbolic
  Logic 32 (1967), 198-212.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.StlcExtended

open scoped CslibStlcExtended

universe u

namespace Steps

/-- **Evaluation to a value passes through every reduct.** Let $t$ evaluate to a value $v$ in
zero or more steps. Since evaluation is deterministic and values do not reduce, every term $t'$
that $t$ evaluates to also evaluates to $v$. -/
theorem suffix_of_value {Base : Type u} {A : Ty Base} {Γ : List (Ty Base)} {t t' v : Tm Γ A}
    (htv : Steps t v) (hv : Value v) (h : Steps t t') : Steps t' v :=
  by
    induction htv using Relation.ReflTransGen.head_induction_on generalizing t' with
    | refl =>
        cases h using Relation.ReflTransGen.head_induction_on with
        | refl => exact .refl
        | head hstep _ _ => exact (Step.value_irreducible hv hstep).elim
    | @head t middle hstep hrest ih =>
        cases h using Relation.ReflTransGen.head_induction_on with
        | refl => exact (Relation.ReflTransGen.single hstep).trans hrest
        | @head _ middle' hstep' hrest' =>
            have hmiddle : middle = middle' := Step.deterministic hstep hstep'
            subst middle'
            exact ih hrest'

end Steps

/-- **Termination of a closed term.** A closed term $t$ of type $A$ terminates when it evaluates
in zero or more call-by-value steps to a value. -/
def Terminates {Base : Type u} {A : Ty Base} (t : Tm [] A) : Prop :=
  ∃ v, Steps t v ∧ Value v

namespace Terminates

/-- **Values terminate.** Every closed value terminates, in zero steps. -/
theorem of_value {Base : Type u} {A : Ty Base} {v : Tm [] A} (hv : Value v) : Terminates v :=
  ⟨v, .refl, hv⟩

/-- **Termination is closed under backward evaluation.** If $t$ evaluates to $t'$ and $t'$
terminates, then $t$ terminates. -/
theorem anti {Base : Type u} {A : Ty Base} {t t' : Tm [] A} (h : Steps t t')
    (ht' : Terminates t') : Terminates t :=
  by
    rcases ht' with ⟨v, ht'v, hv⟩
    exact ⟨v, h.trans ht'v, hv⟩

/-- **Termination is closed under forward evaluation.** If $t$ terminates and $t$ evaluates to
$t'$, then $t'$ terminates. -/
theorem forward {Base : Type u} {A : Ty Base} {t t' : Tm [] A} (ht : Terminates t)
    (h : Steps t t') : Terminates t' :=
  by
    rcases ht with ⟨v, htv, hv⟩
    exact ⟨v, Steps.suffix_of_value htv hv h, hv⟩

end Terminates

/-- **Tait reducibility for closed terms of the extended calculus.** Reducibility of a closed
term is defined by recursion on its type. At a base type, the unit type and the boolean type, a
term is reducible when it terminates. At a function type $A \Rightarrow B$, a term $f$ is
reducible when it terminates and $f\,a$ is reducible for every reducible closed term $a$ of type
$A$. At a product type $A \times B$, a term is reducible when it evaluates to a pair
$\langle a, b\rangle$ of values with $a$ and $b$ reducible. At a sum type $A + B$, a term is
reducible when it evaluates to $\mathsf{inl}\,a$ for a reducible value $a$ or to
$\mathsf{inr}\,b$ for a reducible value $b$. -/
def Reducible {Base : Type u} : {A : Ty Base} → Tm [] A → Prop
  | .base _, t => Terminates t
  | .unit, t => Terminates t
  | .bool, t => Terminates t
  | .arr A _, f => Terminates f ∧ ∀ a : Tm [] A, Reducible a → Reducible (.app f a)
  | .prod A B, p => ∃ (a : Tm [] A) (b : Tm [] B),
      Steps p (.pair a b) ∧ Value a ∧ Value b ∧ Reducible a ∧ Reducible b
  | .sum A B, s => (∃ a : Tm [] A, Steps s (.inl a) ∧ Value a ∧ Reducible a) ∨
      (∃ b : Tm [] B, Steps s (.inr b) ∧ Value b ∧ Reducible b)

namespace Reducible

/-- **Reducible terms terminate.** Every reducible closed term terminates. -/
theorem terminates {Base : Type u} {A : Ty Base} {t : Tm [] A} (h : Reducible t) :
    Terminates t :=
  by
    cases A with
    | base _ => exact h
    | arr _ _ => exact h.1
    | unit => exact h
    | prod _ _ =>
        obtain ⟨a, b, hs, ha, hb, -, -⟩ := h
        exact ⟨.pair a b, hs, .pair ha hb⟩
    | sum _ _ =>
        rcases h with ⟨a, hs, ha, -⟩ | ⟨b, hs, hb, -⟩
        · exact ⟨.inl a, hs, .inl ha⟩
        · exact ⟨.inr b, hs, .inr hb⟩
    | bool => exact h

/-- **Reducibility is closed under forward evaluation.** If $t$ evaluates to $t'$ and $t$ is
reducible, then $t'$ is reducible. -/
theorem forward {Base : Type u} {A : Ty Base} {t t' : Tm [] A} (h : Steps t t')
    (ht : Reducible t) : Reducible t' :=
  by
    induction A with
    | base _ => exact Terminates.forward ht h
    | arr _ _ _ ihB =>
        exact ⟨Terminates.forward ht.1 h, fun a ha ↦ ihB (Steps.appFun h) (ht.2 a ha)⟩
    | unit => exact Terminates.forward ht h
    | prod _ _ _ _ =>
        obtain ⟨a, b, hs, ha, hb, hra, hrb⟩ := ht
        exact ⟨a, b, Steps.suffix_of_value hs (.pair ha hb) h, ha, hb, hra, hrb⟩
    | sum _ _ _ _ =>
        rcases ht with ⟨a, hs, ha, hra⟩ | ⟨b, hs, hb, hrb⟩
        · exact Or.inl ⟨a, Steps.suffix_of_value hs (.inl ha) h, ha, hra⟩
        · exact Or.inr ⟨b, Steps.suffix_of_value hs (.inr hb) h, hb, hrb⟩
    | bool => exact Terminates.forward ht h

/-- **Reducibility is closed under backward evaluation.** If $t$ evaluates to $t'$ and $t'$ is
reducible, then $t$ is reducible. -/
theorem anti {Base : Type u} {A : Ty Base} {t t' : Tm [] A} (h : Steps t t')
    (ht' : Reducible t') : Reducible t :=
  by
    induction A with
    | base _ => exact Terminates.anti h ht'
    | arr _ _ _ ihB =>
        exact ⟨Terminates.anti h ht'.1, fun a ha ↦ ihB (Steps.appFun h) (ht'.2 a ha)⟩
    | unit => exact Terminates.anti h ht'
    | prod _ _ _ _ =>
        obtain ⟨a, b, hs, ha, hb, hra, hrb⟩ := ht'
        exact ⟨a, b, h.trans hs, ha, hb, hra, hrb⟩
    | sum _ _ _ _ =>
        rcases ht' with ⟨a, hs, ha, hra⟩ | ⟨b, hs, hb, hrb⟩
        · exact Or.inl ⟨a, h.trans hs, ha, hra⟩
        · exact Or.inr ⟨b, h.trans hs, hb, hrb⟩
    | bool => exact Terminates.anti h ht'

end Reducible

/-- **Reducible substitutions.** A substitution $\sigma$ that replaces each variable of a context
$\Gamma$ by a closed term of the same type is reducible when, for every variable $x$ of
$\Gamma$, the term $\sigma(x)$ is reducible. -/
def ReducibleSub {Base : Type u} {Γ : List (Ty Base)} (σ : Sub Γ []) : Prop :=
  ∀ {A} (x : Var Γ A), Reducible (σ x)

namespace ReducibleSub

/-- **Substitutions on the empty context are reducible.** Every substitution from the empty
context to closed terms is reducible, since the empty context has no variables. -/
theorem empty {Base : Type u} (σ : Sub ([] : List (Ty Base)) []) : ReducibleSub σ :=
  by
    intro A x
    nomatch x

/-- **Extending a reducible substitution by a reducible term.** If $\sigma$ is a reducible
substitution from $\Gamma$ to closed terms and $a$ is a reducible closed term of type $A$, then
the extension of $\sigma$ by $a$ is a reducible substitution from $A :: \Gamma$. -/
theorem cons {Base : Type u} {A : Ty Base} {Γ : List (Ty Base)} {σ : Sub Γ []}
    (hσ : ReducibleSub σ) {a : Tm [] A} (ha : Reducible a) : ReducibleSub (Sub.cons a σ) :=
  by
    intro B x
    cases x with
    | zero => exact ha
    | succ x => exact hσ x

end ReducibleSub

/-- **Fundamental lemma of reducibility.** Let $t$ be a term of type $A$ in a context $\Gamma$
and $\sigma$ a reducible substitution sending each variable of $\Gamma$ to a closed term of the
same type. Then the closed term obtained by applying $\sigma$ to $t$ is reducible. -/
theorem fundamental {Base : Type u} {A : Ty Base} {Γ : List (Ty Base)} (t : Tm Γ A)
    (σ : Sub Γ []) (hσ : ReducibleSub σ) : Reducible (Tm.subst σ t) :=
  by
    induction t with
    | var x => exact hσ x
    | lam body ih =>
        refine ⟨Terminates.of_value (.lam _), ?_⟩
        intro a ha
        obtain ⟨v, hav, hv⟩ := ha.terminates
        have hbeta : Steps (Tm.app (.lam (Tm.subst (Sub.lift σ) body)) a)
            (Tm.instantiate (Tm.subst (Sub.lift σ) body) v) :=
          (Steps.appArg (.lam _) hav).tail (.beta hv)
        apply Reducible.anti hbeta
        rw [← Tm.subst_cons]
        exact ih (Sub.cons v σ) (hσ.cons (ha.forward hav))
    | app f a ihf iha => exact (ihf σ hσ).2 _ (iha σ hσ)
    | unit => exact Terminates.of_value .unit
    | pair a b iha ihb =>
        obtain ⟨va, hsa, hva⟩ := (iha σ hσ).terminates
        obtain ⟨vb, hsb, hvb⟩ := (ihb σ hσ).terminates
        exact ⟨va, vb, (Steps.pairL hsa).trans (Steps.pairR hva hsb), hva, hvb,
          (iha σ hσ).forward hsa, (ihb σ hσ).forward hsb⟩
    | fst p ih =>
        obtain ⟨a, b, hs, ha, hb, hra, -⟩ := ih σ hσ
        exact Reducible.anti ((Steps.fst hs).tail (.fstPair ha hb)) hra
    | snd p ih =>
        obtain ⟨a, b, hs, ha, hb, -, hrb⟩ := ih σ hσ
        exact Reducible.anti ((Steps.snd hs).tail (.sndPair ha hb)) hrb
    | inl a ih =>
        obtain ⟨v, hs, hv⟩ := (ih σ hσ).terminates
        exact Or.inl ⟨v, Steps.inl hs, hv, (ih σ hσ).forward hs⟩
    | inr b ih =>
        obtain ⟨v, hs, hv⟩ := (ih σ hσ).terminates
        exact Or.inr ⟨v, Steps.inr hs, hv, (ih σ hσ).forward hs⟩
    | case s l r ihs ihl ihr =>
        rcases ihs σ hσ with ⟨a, hs, ha, hra⟩ | ⟨b, hs, hb, hrb⟩
        · apply Reducible.anti ((Steps.case hs).tail (.caseInl ha))
          rw [← Tm.subst_cons]
          exact ihl (Sub.cons a σ) (hσ.cons hra)
        · apply Reducible.anti ((Steps.case hs).tail (.caseInr hb))
          rw [← Tm.subst_cons]
          exact ihr (Sub.cons b σ) (hσ.cons hrb)
    | tt => exact Terminates.of_value .tt
    | ff => exact Terminates.of_value .ff
    | ite c tb eb ihc iht ihe =>
        obtain ⟨v, hs, hv⟩ := (ihc σ hσ).terminates
        rcases closed_value_bool hv with rfl | rfl
        · exact Reducible.anti ((Steps.ite hs).tail .iteTt) (iht σ hσ)
        · exact Reducible.anti ((Steps.ite hs).tail .iteFf) (ihe σ hσ)
    | letIn a b iha ihb =>
        obtain ⟨v, hs, hv⟩ := (iha σ hσ).terminates
        apply Reducible.anti ((Steps.letL hs).tail (.letValue hv))
        rw [← Tm.subst_cons]
        exact ihb (Sub.cons v σ) (hσ.cons ((iha σ hσ).forward hs))

/-- **Closed terms are reducible.** Every closed term of the extended calculus is reducible. -/
theorem reducible_closed {Base : Type u} {A : Ty Base} (t : Tm [] A) : Reducible t :=
  by
    rw [← Tm.subst_id t]
    exact fundamental t Sub.id (ReducibleSub.empty Sub.id)

/-- **Termination of the call-by-value extended simply typed lambda calculus.** Every closed term
of the extended calculus evaluates, in finitely many call-by-value steps, to a value. -/
theorem terminates_closed {Base : Type u} {A : Ty Base} (t : Tm [] A) : Terminates t :=
  (reducible_closed t).terminates

end Cslib.Languages.LambdaCalculus.StlcExtended
