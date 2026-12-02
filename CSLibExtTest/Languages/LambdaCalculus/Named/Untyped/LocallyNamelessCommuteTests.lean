/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.Named.Untyped.LocallyNamelessCommute

/-!
# Tests for the commutation of the locally nameless translation with substitution and β

Concrete cases over `Var := ℕ`: a substitution that must rename a binder, the boundary cases of
substitution (the binder is the substituted name; the substituted name is not free), a β-step at
the root that renames a binder, a β-step under a binder, and the reflection of that step, both
from the translated step and from a locally nameless step built directly with the ξ- and β-rules;
two controls (a substitution that captures free names does not commute with the translation, and
a variable takes no step); and the signature of every public declaration.

Over `Unit` no name is fresh, so CSLib's named substitution cannot rename a binder: every
statement about substitution or β-reduction here assumes `[HasFresh Var]`, and none is made over
`Unit`, as in the tests of the translation itself.
-/

namespace Cslib.LambdaCalculus.Named.Untyped.LocallyNamelessCommuteTests

open LocallyNamelessBridge
open scoped LocallyNameless.Untyped.Term

universe u

/-! ### Substitution -/

/-- T1: substituting `1` for `0` in `λ1. 0` must rename the binder `1`; the translation of the
result is `abs (fvar 1)`. -/
example : toLocallyNameless ((Term.abs 1 (.var 0) : Term ℕ)[0 := (.var 1 : Term ℕ)]) =
    .abs (.fvar 1) := by
  rw [toLocallyNameless_subst]
  rfl

/-- T1: the locally nameless substitution of the translation of `1` for `0` in the translation of
`λ1. 0` is also `abs (fvar 1)`. -/
example :
    (toLocallyNameless (Term.abs 1 (.var 0) : Term ℕ))[0 := toLocallyNameless (.var 1 : Term ℕ)] =
      .abs (.fvar 1) := by
  rfl

/-- T2: when the binder is the substituted name, substituting any `r` for `0` in `λ0. 0` leaves a
term whose translation is `abs (bvar 0)`. -/
example (r : Term ℕ) :
    toLocallyNameless ((Term.abs 0 (.var 0) : Term ℕ)[0 := r]) = .abs (.bvar 0) := by
  rw [toLocallyNameless_subst]
  rfl

/-- T2: the locally nameless substitution for `0` in the translation of `λ0. 0` leaves it
unchanged. -/
example (r : Term ℕ) :
    (toLocallyNameless (Term.abs 0 (.var 0) : Term ℕ))[0 := toLocallyNameless r] =
      .abs (.bvar 0) := by
  rfl

/-- T2: the name `0` is not free in `λ1. 1`; substituting the variable `1` for it renames the
binder, and the translation is still `abs (bvar 0)`. -/
example : toLocallyNameless ((Term.abs 1 (.var 1) : Term ℕ)[0 := (.var 1 : Term ℕ)]) =
    .abs (.bvar 0) := by
  rw [toLocallyNameless_subst]
  rfl

/-! ### One-step β-reduction -/

/-- T3: the β-step `(λ0. λ1. 0) 1 ⟶ λ2. 1` at the root renames the binder `1`. -/
example : NamedBeta (.app (.abs 0 (.abs 1 (.var 0))) (.var 1) : Term ℕ) (.abs 2 (.var 1)) := by
  exact NamedBeta.alpha (n' := .abs 2 (.var 1)) (Term.AlphaEquiv.refl _)
    (alphaEquiv_of_toLocallyNameless_eq (by rw [toLocallyNameless_subst]; rfl))
    (NamedBeta.beta 0 (.abs 1 (.var 0)) (.var 1))

/-- T3: its locally nameless image is a step of full β-reduction. -/
example : toLocallyNameless (.app (.abs 0 (.abs 1 (.var 0))) (.var 1) : Term ℕ) ⭢βᶠ
    toLocallyNameless (.abs 2 (.var 1) : Term ℕ) := by
  exact toLocallyNameless_beta (NamedBeta.alpha (n' := .abs 2 (.var 1)) (Term.AlphaEquiv.refl _)
      (alphaEquiv_of_toLocallyNameless_eq (by rw [toLocallyNameless_subst]; rfl))
      (NamedBeta.beta 0 (.abs 1 (.var 0)) (.var 1)))

/-- T4: the β-step `λ0. (λ1. 1) 0 ⟶ λ0. 0` under a binder. -/
example : NamedBeta (.abs 0 (.app (.abs 1 (.var 1)) (.var 0)) : Term ℕ) (.abs 0 (.var 0)) := by
  exact NamedBeta.abs 0 (NamedBeta.alpha (n' := .var 0) (Term.AlphaEquiv.refl _)
    (alphaEquiv_of_toLocallyNameless_eq (by rw [toLocallyNameless_subst]; rfl))
    (NamedBeta.beta 1 (.var 1) (.var 0)))

/-- T4: the translation of `λ0. (λ1. 1) 0` is `abs (app (abs (bvar 0)) (bvar 0))`. -/
example : toLocallyNameless (.abs 0 (.app (.abs 1 (.var 1)) (.var 0)) : Term ℕ) =
    .abs (.app (.abs (.bvar 0)) (.bvar 0)) := by
  rfl

/-- T4: the image of the step under the binder is a step of full β-reduction. -/
example : (.abs (.app (.abs (.bvar 0)) (.bvar 0)) : LocallyNameless.Untyped.Term ℕ) ⭢βᶠ
    .abs (.bvar 0) := by
  exact toLocallyNameless_beta
    (NamedBeta.abs 0 (NamedBeta.alpha (n' := .var 0) (Term.AlphaEquiv.refl _)
      (alphaEquiv_of_toLocallyNameless_eq (by rw [toLocallyNameless_subst]; rfl))
      (NamedBeta.beta 1 (.var 1) (.var 0))))

/-- T5: reflection of that step: `λ0. (λ1. 1) 0` reduces in one β-step to a named term whose
translation is `abs (bvar 0)`. -/
example : ∃ m', NamedBeta (.abs 0 (.app (.abs 1 (.var 1)) (.var 0)) : Term ℕ) m' ∧
    toLocallyNameless m' = .abs (.bvar 0) := by
  exact exists_namedBeta_of_toLocallyNameless_beta (toLocallyNameless_beta
    (NamedBeta.abs 0 (NamedBeta.alpha (n' := .var 0) (Term.AlphaEquiv.refl _)
      (alphaEquiv_of_toLocallyNameless_eq (by rw [toLocallyNameless_subst]; rfl))
      (NamedBeta.beta 1 (.var 1) (.var 0)))))

/-- T6: the step `λ. (λ. 0) 0 ⟶ λ. 0` built directly in locally nameless syntax: open the outer
binder at any name `x`, then contract the identity applied to `fvar x`. -/
theorem ln_step_abs_id_app :
    (.abs (.app (.abs (.bvar 0)) (.bvar 0)) : LocallyNameless.Untyped.Term ℕ) ⭢βᶠ
      .abs (.bvar 0) := by
  open LocallyNameless.Untyped.Term in
  exact Xi.abs ∅ fun x _ => Xi.base (Beta.beta (LC.abs ∅ _ fun y _ => LC.fvar y) (LC.fvar x))

/-- T6: reflection of that locally nameless step, by the reverse implication of
`namedBeta_iff_toLocallyNameless_beta`: `λ0. (λ1. 1) 0` reduces in one named β-step to the chosen
α-representative `λ2. 2`. -/
example : NamedBeta (.abs 0 (.app (.abs 1 (.var 1)) (.var 0)) : Term ℕ) (.abs 2 (.var 2)) := by
  apply namedBeta_iff_toLocallyNameless_beta.mpr
  exact ln_step_abs_id_app

/-! ### Controls -/

/-- Substitution without renaming, which captures free names. -/
private def naiveSubst : Term ℕ → ℕ → Term ℕ → Term ℕ
  | .var y, x, r => if y = x then r else .var y
  | .abs y m, x, r => if y = x then .abs y m else .abs y (naiveSubst m x r)
  | .app m n, x, r => .app (naiveSubst m x r) (naiveSubst n x r)

/-- N1 (control): substituting `1` for `0` in `λ1. 0` without renaming captures the `1`; the
translation of the result is not the locally nameless substitution. -/
example : toLocallyNameless (naiveSubst (.abs 1 (.var 0)) 0 (.var 1)) ≠
    (toLocallyNameless (Term.abs 1 (.var 0) : Term ℕ))[0 :=
      toLocallyNameless (.var 1 : Term ℕ)] := by
  decide

/-- N2 (control): a variable takes no named β-step. -/
example (m' : Term ℕ) : ¬ NamedBeta (.var 0 : Term ℕ) m' := by
  intro h
  have h' := toLocallyNameless_beta h
  simp only [toLocallyNameless] at h'
  cases h' with
  | base hb => cases hb

/-- N2 (control): a free variable takes no step of full β-reduction. -/
example (M : LocallyNameless.Untyped.Term ℕ) :
    ¬ (.fvar 0 : LocallyNameless.Untyped.Term ℕ) ⭢βᶠ M := by
  intro h
  cases h with
  | base hb => cases hb

/-! ### Signatures of the public declarations -/

example : ∀ {Var : Type u} [DecidableEq Var] {x y : Var} {k : ℕ}
    {s t : LocallyNameless.Untyped.Term Var},
    y ≠ x → y ∉ s.fv → (t[x := s])⟦k ↜ y⟧ = (t⟦k ↜ y⟧)[x := s] :=
  @closeRec_subst_of_ne

example : ∀ {Var : Type u} [DecidableEq Var] [HasFresh Var] (m r : Term Var) (x : Var),
    toLocallyNameless (m[x := r]) = (toLocallyNameless m)[x := toLocallyNameless r] :=
  @toLocallyNameless_subst

example : ∀ {Var : Type u} [DecidableEq Var] [HasFresh Var], Term Var → Term Var → Prop :=
  @NamedBeta

example : ∀ {Var : Type u} [DecidableEq Var] [HasFresh Var] (x : Var) (m n : Term Var),
    NamedBeta (.app (.abs x m) n) (m[x := n]) :=
  @NamedBeta.beta

example : ∀ {Var : Type u} [DecidableEq Var] [HasFresh Var] {m m' : Term Var} (n : Term Var),
    NamedBeta m m' → NamedBeta (.app m n) (.app m' n) :=
  @NamedBeta.appL

example : ∀ {Var : Type u} [DecidableEq Var] [HasFresh Var] (m : Term Var) {n n' : Term Var},
    NamedBeta n n' → NamedBeta (.app m n) (.app m n') :=
  @NamedBeta.appR

example : ∀ {Var : Type u} [DecidableEq Var] [HasFresh Var] (x : Var) {m m' : Term Var},
    NamedBeta m m' → NamedBeta (.abs x m) (.abs x m') :=
  @NamedBeta.abs

example : ∀ {Var : Type u} [DecidableEq Var] [HasFresh Var] {m m' n n' : Term Var},
    m =α m' → n =α n' → NamedBeta m n → NamedBeta m' n' :=
  @NamedBeta.alpha

example : ∀ {Var : Type u} [DecidableEq Var] [HasFresh Var] {m m' : Term Var},
    NamedBeta m m' → toLocallyNameless m ⭢βᶠ toLocallyNameless m' :=
  @toLocallyNameless_beta

example : ∀ {Var : Type u} [DecidableEq Var] [HasFresh Var] {m : Term Var}
    {M' : LocallyNameless.Untyped.Term Var}, toLocallyNameless m ⭢βᶠ M' →
    ∃ m', NamedBeta m m' ∧ toLocallyNameless m' = M' :=
  @exists_namedBeta_of_toLocallyNameless_beta

example : ∀ {Var : Type u} [DecidableEq Var] [HasFresh Var] {m m' : Term Var},
    NamedBeta m m' ↔ toLocallyNameless m ⭢βᶠ toLocallyNameless m' :=
  @namedBeta_iff_toLocallyNameless_beta

end Cslib.LambdaCalculus.Named.Untyped.LocallyNamelessCommuteTests
