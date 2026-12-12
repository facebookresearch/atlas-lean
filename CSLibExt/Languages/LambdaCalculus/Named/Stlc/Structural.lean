/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Basic

/-!
# Structural lemmas for the simply typed lambda calculus

A named presentation of the simply typed lambda calculus with booleans, arrow types and contexts
as partial maps. `Term.subst` accepts any replacement term; `substitution_preserves_typing` uses it
only with a term typed in the empty context. Such a replacement is closed, so descending under a
different binder cannot capture one of its variables.

The main results are the canonical forms lemmas, `free_in_context`, `context_invariance` and
`substitution_preserves_typing`. The theorem `structural_lemmas_for_typing_judgments` packages
exactly these results.

## Reference

* B. C. Pierce et al., *Software Foundations*, chapter `StlcProp`, version 4.0: lemmas
  `canonical_forms_bool`, `canonical_forms_fun`, `free_in_context`, `context_invariance` and
  `substitution_preserves_typing`.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.Named.Stlc

universe u

variable {Var : Type u}

/-- **Types of the simply typed lambda calculus with booleans.** -/
inductive Ty where
  | bool : Ty
  | arr : Ty → Ty → Ty
  deriving DecidableEq, Repr

namespace Ty

end Ty

/-- **Arrow types.** `A ⇒ B` is the type of functions from `A` to `B`. -/
scoped infixr:60 " ⇒ " => Ty.arr

/-- **Named terms of the simply typed lambda calculus with booleans.** -/
inductive Term (Var : Type u) where
  | var : Var → Term Var
  | abs : Var → Ty → Term Var → Term Var
  | app : Term Var → Term Var → Term Var
  | tru : Term Var
  | fls : Term Var
  | ite : Term Var → Term Var → Term Var → Term Var
  deriving Repr

/-- **Typing contexts as partial maps from names to types.** -/
abbrev Context (Var : Type u) := Var → Option Ty

namespace Context

/-- **The empty typing context.** -/
def empty : Context Var := fun _ ↦ none

/-- **Extend or shadow a typing context.** `bind Γ x A` maps `x` to `A` and agrees with `Γ`
elsewhere. -/
def bind [DecidableEq Var] (Γ : Context Var) (x : Var) (A : Ty) : Context Var :=
  Function.update Γ x (some A)

@[simp] theorem empty_apply (x : Var) : (empty : Context Var) x = none := rfl

@[simp] theorem bind_self [DecidableEq Var] (Γ : Context Var) (x : Var) (A : Ty) :
    bind Γ x A x = some A := by
  exact Function.update_self x (some A) Γ

@[simp] theorem bind_of_ne [DecidableEq Var] (Γ : Context Var) {x y : Var} (A : Ty)
    (h : y ≠ x) : bind Γ x A y = Γ y := by
  exact Function.update_of_ne h (some A) Γ

/-- **Shadowing the same name keeps the latest binding.** -/
theorem bind_shadow [DecidableEq Var] (Γ : Context Var) (x : Var) (A B : Ty) :
    bind (bind Γ x A) x B = bind Γ x B := by
  exact Function.update_idem (a := x) (some A) (some B) Γ

/-- **Bindings of distinct names commute.** -/
theorem bind_comm [DecidableEq Var] (Γ : Context Var) {x y : Var} (A B : Ty) (h : x ≠ y) :
    bind (bind Γ x A) y B = bind (bind Γ y B) x A := by
  exact Function.update_comm h (some A) (some B) Γ

end Context

namespace Term

/-- **Free variables of a named term.** -/
def freeVars [DecidableEq Var] : Term Var → Finset Var
  | .var x => {x}
  | .abs x _ t => (freeVars t).erase x
  | .app f a => freeVars f ∪ freeVars a
  | .tru => ∅
  | .fls => ∅
  | .ite c t e => freeVars c ∪ freeVars t ∪ freeVars e

/-- **Substitution of a closed term for a free name.** `subst x v t` replaces every free
occurrence of `x` in `t` by `v`. This is capture avoiding when `v` is closed, which is the case
used by `substitution_preserves_typing`. -/
def subst [DecidableEq Var] (x : Var) (v : Term Var) : Term Var → Term Var
  | .var y => if y = x then v else .var y
  | .abs y A t => if y = x then .abs y A t else .abs y A (subst x v t)
  | .app f a => .app (subst x v f) (subst x v a)
  | .tru => .tru
  | .fls => .fls
  | .ite c t e => .ite (subst x v c) (subst x v t) (subst x v e)

end Term

/-- **Values of the call-by-value simply typed lambda calculus.** -/
inductive Value : Term Var → Prop where
  | abs (x : Var) (A : Ty) (body : Term Var) : Value (.abs x A body)
  | tru : Value (.tru : Term Var)
  | fls : Value (.fls : Term Var)

/-- **Typing judgment for the named simply typed lambda calculus with booleans.** -/
inductive HasType [DecidableEq Var] : Context Var → Term Var → Ty → Prop where
  | var {Γ : Context Var} {x : Var} {A : Ty} : Γ x = some A → HasType Γ (.var x) A
  | abs {Γ : Context Var} {x : Var} {A B : Ty} {body : Term Var} :
      HasType (Context.bind Γ x A) body B → HasType Γ (.abs x A body) (A ⇒ B)
  | app {Γ : Context Var} {A B : Ty} {f a : Term Var} :
      HasType Γ f (A ⇒ B) → HasType Γ a A → HasType Γ (.app f a) B
  | tru {Γ : Context Var} : HasType Γ .tru .bool
  | fls {Γ : Context Var} : HasType Γ .fls .bool
  | ite {Γ : Context Var} {A : Ty} {c t e : Term Var} :
      HasType Γ c .bool → HasType Γ t A → HasType Γ e A → HasType Γ (.ite c t e) A

/-- **Canonical forms for booleans.** A closed value of boolean type is `tru` or `fls`.

Source: Software Foundations 4.0, `StlcProp.canonical_forms_bool`. -/
theorem canonical_forms_bool [DecidableEq Var] {v : Term Var}
    (ht : HasType Context.empty v .bool) (hv : Value v) : v = .tru ∨ v = .fls := by
  cases hv with
  | abs => cases ht
  | tru => exact .inl rfl
  | fls => exact .inr rfl

/-- **Canonical forms for functions.** A closed value of type `A ⇒ B` is an abstraction whose
parameter has type `A`.

Source: Software Foundations 4.0, `StlcProp.canonical_forms_fun`. -/
theorem canonical_forms_arr [DecidableEq Var] {A B : Ty} {v : Term Var}
    (ht : HasType Context.empty v (A ⇒ B)) (hv : Value v) :
    ∃ (x : Var) (body : Term Var), v = .abs x A body := by
  cases hv with
  | abs x C body =>
      cases ht with
      | abs => exact ⟨x, body, rfl⟩
  | tru => cases ht
  | fls => cases ht

/-- **Free variables are typed.** If `x` is free in a term typed under `Γ`, then `Γ` assigns a
type to `x`.

Source: Software Foundations 4.0, `StlcProp.free_in_context`. -/
theorem free_in_context [DecidableEq Var] {Γ : Context Var} {t : Term Var} {A : Ty}
    (ht : HasType Γ t A) {x : Var} (hx : x ∈ t.freeVars) : ∃ B, Γ x = some B := by
  induction ht with
  | var hlookup =>
      simp only [Term.freeVars, Finset.mem_singleton] at hx
      subst x
      exact ⟨_, hlookup⟩
  | @abs Γ y B C body _ ih =>
      rw [Term.freeVars, Finset.mem_erase] at hx
      obtain ⟨hxy, hxbody⟩ := hx
      obtain ⟨D, hD⟩ := ih hxbody
      exact ⟨D, by simpa [Context.bind, hxy] using hD⟩
  | app _ _ ihf iha =>
      rw [Term.freeVars, Finset.mem_union] at hx
      exact hx.elim ihf iha
  | tru => simp [Term.freeVars] at hx
  | fls => simp [Term.freeVars] at hx
  | ite _ _ _ ihc iht ihe =>
      rw [Term.freeVars, Finset.mem_union, Finset.mem_union] at hx
      rcases hx with (hc | ht) | he
      · exact ihc hc
      · exact iht ht
      · exact ihe he

/-- **Context invariance.** Typing is unchanged when the context changes only away from the free
variables of the term.

Source: Software Foundations 4.0, `StlcProp.context_invariance`. -/
theorem context_invariance [DecidableEq Var] {Γ Γ' : Context Var} {t : Term Var} {A : Ty}
    (ht : HasType Γ t A) (hagree : ∀ x, x ∈ t.freeVars → Γ x = Γ' x) : HasType Γ' t A := by
  induction ht generalizing Γ' with
  | var hlookup =>
      apply HasType.var
      rw [← hagree _ (by simp [Term.freeVars])]
      exact hlookup
  | @abs Γ x B C body hbody ih =>
      apply HasType.abs
      apply ih
      intro y hy
      by_cases hyx : y = x
      · subst y
        simp
      · simp only [Context.bind_of_ne _ _ hyx]
        apply hagree y
        exact Finset.mem_erase.mpr ⟨hyx, hy⟩
  | app _ _ ihf iha =>
      apply HasType.app
      · exact ihf fun x hx => hagree x (Finset.mem_union_left _ hx)
      · exact iha fun x hx => hagree x (Finset.mem_union_right _ hx)
  | tru => exact HasType.tru
  | fls => exact HasType.fls
  | ite _ _ _ ihc iht ihe =>
      apply HasType.ite
      · exact ihc fun x hx => hagree x (by simp [Term.freeVars, hx])
      · exact iht fun x hx => hagree x (by simp [Term.freeVars, hx])
      · exact ihe fun x hx => hagree x (by simp [Term.freeVars, hx])

/-- **A closed typed term is typed in every context.** -/
theorem typing_of_closed [DecidableEq Var] {v : Term Var} {A : Ty}
    (hv : HasType Context.empty v A) (Γ : Context Var) : HasType Γ v A := by
  apply context_invariance hv
  intro x hx
  obtain ⟨B, hB⟩ := free_in_context hv hx
  simp at hB

/-- **Substitution preserves typing.** If `t` has type `A` under `Γ` extended by `x : U`, and
`v` is a closed term of type `U`, then replacing the free occurrences of `x` in `t` by `v`
has type `A` under `Γ`.

Source: Software Foundations 4.0, `StlcProp.substitution_preserves_typing`. -/
theorem substitution_preserves_typing [DecidableEq Var] {Γ : Context Var} {x : Var} {U A : Ty}
    {t v : Term Var} (ht : HasType (Context.bind Γ x U) t A)
    (hv : HasType Context.empty v U) : HasType Γ (Term.subst x v t) A := by
  induction t generalizing Γ A with
  | var y =>
      cases ht with
      | var hlookup =>
          by_cases hyx : y = x
          · subst y
            have hUA : U = A := Option.some.inj (by simpa using hlookup)
            subst A
            simpa only [Term.subst, ite_eq_left rfl, ite_true] using typing_of_closed hv Γ
          · have hvar : HasType Γ (.var y) A :=
              HasType.var (by simpa [Context.bind, hyx] using hlookup)
            simpa only [Term.subst, ite_eq_right hyx] using hvar
  | abs y B body ih =>
      cases ht with
      | @abs _ _ _ C _ hbody =>
          by_cases hyx : y = x
          · subst y
            have habs : HasType Γ (.abs x B body) (B ⇒ C) :=
              HasType.abs (by simpa [Context.bind_shadow] using hbody)
            simpa only [Term.subst, ite_eq_left rfl, ite_true] using habs
          · rw [Context.bind_comm Γ U B (Ne.symm hyx)] at hbody
            have habs : HasType Γ (.abs y B (Term.subst x v body)) (B ⇒ C) :=
              HasType.abs (ih hbody)
            simpa only [Term.subst, ite_eq_right hyx] using habs
  | app f a ihf iha =>
      cases ht with
      | app hf ha => exact HasType.app (ihf hf) (iha ha)
  | tru =>
      cases ht
      exact HasType.tru
  | fls =>
      cases ht
      exact HasType.fls
  | ite c t e ihc iht ihe =>
      cases ht with
      | ite hc ht he => exact HasType.ite (ihc hc) (iht ht) (ihe he)

/-- **Structural lemmas for typing judgments.** In the named simply typed lambda calculus with
booleans, a value typed `bool` in the empty context is `tru` or `fls`, and a value typed `A ⇒ B`
in the empty context is `abs x A body` for some `x` and `body`. If `x ∈ t.freeVars` and
`HasType Γ t A`, then `Γ x = some B` for some `B`. If `HasType Γ t A` and `Γ'` agrees with `Γ`
on every name in `t.freeVars`, then `HasType Γ' t A`. Finally, if
`HasType (Context.bind Γ x U) t A` and `v` has type `U` in the empty context, then
`HasType Γ (Term.subst x v t) A`: the substitution replaces the free occurrences of `x`, and it
causes no capture because `v` is closed.

Source: Software Foundations 4.0, chapter `StlcProp`. -/
theorem structural_lemmas_for_typing_judgments [DecidableEq Var] :
    (∀ {v : Term Var}, HasType Context.empty v .bool → Value v → v = .tru ∨ v = .fls) ∧
    (∀ {A B : Ty} {v : Term Var}, HasType Context.empty v (A ⇒ B) → Value v →
      ∃ (x : Var) (body : Term Var), v = .abs x A body) ∧
    (∀ {Γ : Context Var} {t : Term Var} {A : Ty} {x : Var},
      HasType Γ t A → x ∈ t.freeVars → ∃ B, Γ x = some B) ∧
    (∀ {Γ Γ' : Context Var} {t : Term Var} {A : Ty},
      HasType Γ t A → (∀ x, x ∈ t.freeVars → Γ x = Γ' x) → HasType Γ' t A) ∧
    (∀ {Γ : Context Var} {x : Var} {U A : Ty} {t v : Term Var},
      HasType (Context.bind Γ x U) t A → HasType Context.empty v U →
      HasType Γ (Term.subst x v t) A) := by
  exact ⟨fun ht hv => canonical_forms_bool ht hv,
    fun ht hv => canonical_forms_arr ht hv,
    fun ht hx => free_in_context ht hx,
    fun ht hagree => context_invariance ht hagree,
    fun ht hv => substitution_preserves_typing ht hv⟩

end Cslib.Languages.LambdaCalculus.Named.Stlc
