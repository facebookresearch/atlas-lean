/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.PTS.Syntax

/-!
# Tests for pseudo-terms of pure type systems

* Signature pins for every public declaration of `CSLibExt.Languages.LambdaCalculus.PTS.Syntax`
  and for the constructors of `Tm` and `Step`.
* T1: de Bruijn controls: instantiation at the bound variable and at an outer variable, renaming
  under a binder fixes the bound variable, and substitution under a product shifts the
  substituted pseudo-term.
* T2: the β-steps of Barendregt's Examples 5.1.15(2), with a constant `s` in place of `∗`.
* T3: constants are β-normal.
* T4: β-conversion relates the two sides of a β-step in both directions.
* T10: β-conversion is, by definition, the equivalence closure of one-step β-reduction.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.PTS.Tests

universe u

open Tm

/-! ### Signature pins -/

example : (C : Type u) → ℕ → Type u := Tm
example {C : Type u} {n : ℕ} : Fin n → Tm C n := Tm.var
example {C : Type u} {n : ℕ} : C → Tm C n := Tm.const
example {C : Type u} {n : ℕ} : Tm C n → Tm C n → Tm C n := Tm.app
example {C : Type u} {n : ℕ} : Tm C n → Tm C (n + 1) → Tm C n := Tm.lam
example {C : Type u} {n : ℕ} : Tm C n → Tm C (n + 1) → Tm C n := Tm.pi

example {C : Type u} {n k : ℕ} : (Fin n → Fin k) → Tm C n → Tm C k := Tm.rename
example {C : Type u} {n k : ℕ} : (Fin n → Tm C k) → Fin (n + 1) → Tm C (k + 1) := Tm.liftSub
example {C : Type u} {n k : ℕ} : (Fin n → Tm C k) → Tm C n → Tm C k := Tm.subst
example {C : Type u} {n : ℕ} : Tm C (n + 1) → Tm C n → Tm C n := Tm.instantiate

example {C : Type u} {n : ℕ} (t : Tm C n) : t.rename id = t := Tm.rename_id t
example {C : Type u} {n k l : ℕ} (ρ : Fin n → Fin k) (τ : Fin k → Fin l) (t : Tm C n) :
    (t.rename ρ).rename τ = t.rename (τ ∘ ρ) := Tm.rename_comp ρ τ t
example {C : Type u} {n k : ℕ} (σ : Fin n → Tm C k) : Tm.liftSub σ 0 = .var 0 :=
  Tm.liftSub_zero σ
example {C : Type u} {n k : ℕ} (σ : Fin n → Tm C k) (i : Fin n) :
    Tm.liftSub σ i.succ = (σ i).rename Fin.succ := Tm.liftSub_succ σ i
example {C : Type u} {n : ℕ} : Tm.liftSub (Tm.var : Fin n → Tm C n) = Tm.var := Tm.liftSub_var
example {C : Type u} {n : ℕ} (t : Tm C n) : t.subst Tm.var = t := Tm.subst_id t
example {C : Type u} {n k : ℕ} (ρ : Fin n → Fin k) (t : Tm C n) :
    t.subst (Tm.var ∘ ρ) = t.rename ρ := Tm.subst_var_rename ρ t
example {C : Type u} {n k l : ℕ} (ρ : Fin n → Fin k) (σ : Fin k → Tm C l) (t : Tm C n) :
    (t.rename ρ).subst σ = t.subst (σ ∘ ρ) := Tm.subst_rename ρ σ t
example {C : Type u} {n k l : ℕ} (σ : Fin n → Tm C k) (ρ : Fin k → Fin l) (t : Tm C n) :
    (t.subst σ).rename ρ = t.subst (Tm.rename ρ ∘ σ) := Tm.rename_subst σ ρ t
example {C : Type u} {n k l : ℕ} (σ : Fin n → Tm C k) (τ : Fin k → Tm C l) (t : Tm C n) :
    (t.subst σ).subst τ = t.subst (Tm.subst τ ∘ σ) := Tm.subst_comp σ τ t
example {C : Type u} {n : ℕ} (t a : Tm C n) : (t.rename Fin.succ).instantiate a = t :=
  Tm.instantiate_rename_succ t a
example {C : Type u} {n k : ℕ} (ρ : Fin n → Fin k) (b : Tm C (n + 1)) (a : Tm C n) :
    (b.instantiate a).rename ρ = (b.rename (SystemF.liftRen ρ)).instantiate (a.rename ρ) :=
  Tm.rename_instantiate ρ b a
example {C : Type u} {n k : ℕ} (σ : Fin n → Tm C k) (b : Tm C (n + 1)) (a : Tm C n) :
    (b.instantiate a).subst σ = (b.subst (Tm.liftSub σ)).instantiate (a.subst σ) :=
  Tm.subst_instantiate σ b a

example {C : Type u} {n : ℕ} : Tm C n → Tm C n → Prop := Step
example {C : Type u} {n : ℕ} (A : Tm C n) (b : Tm C (n + 1)) (a : Tm C n) :
    Step (.app (.lam A b) a) (b.instantiate a) := .beta
example {C : Type u} {n : ℕ} {f f' : Tm C n} (a : Tm C n) (h : Step f f') :
    Step (.app f a) (.app f' a) := .appL h
example {C : Type u} {n : ℕ} (f : Tm C n) {a a' : Tm C n} (h : Step a a') :
    Step (.app f a) (.app f a') := .appR h
example {C : Type u} {n : ℕ} {A A' : Tm C n} (b : Tm C (n + 1)) (h : Step A A') :
    Step (.lam A b) (.lam A' b) := .lamA h
example {C : Type u} {n : ℕ} (A : Tm C n) {b b' : Tm C (n + 1)} (h : Step b b') :
    Step (.lam A b) (.lam A b') := .lamB h
example {C : Type u} {n : ℕ} {A A' : Tm C n} (B : Tm C (n + 1)) (h : Step A A') :
    Step (.pi A B) (.pi A' B) := .piA h
example {C : Type u} {n : ℕ} (A : Tm C n) {B B' : Tm C (n + 1)} (h : Step B B') :
    Step (.pi A B) (.pi A B') := .piB h
example {C : Type u} {n : ℕ} : Tm C n → Tm C n → Prop := Conv
example {C : Type u} {n k : ℕ} (ρ : Fin n → Fin k) {t t' : Tm C n} (h : Step t t') :
    Step (t.rename ρ) (t'.rename ρ) := Step.rename ρ h
example {C : Type u} {n k : ℕ} (σ : Fin n → Tm C k) {t t' : Tm C n} (h : Step t t') :
    Step (t.subst σ) (t'.subst σ) := Step.subst σ h
example {C : Type u} {n k : ℕ} (ρ : Fin n → Fin k) {t t' : Tm C n} (h : Conv t t') :
    Conv (t.rename ρ) (t'.rename ρ) := Conv.rename ρ h
example {C : Type u} {n k : ℕ} (σ : Fin n → Tm C k) {t t' : Tm C n} (h : Conv t t') :
    Conv (t.subst σ) (t'.subst σ) := Conv.subst σ h

/-! ### T1: de Bruijn controls -/

/-- **T1: instantiation at the bound variable.** Instantiating the variable $0$ with $a$ gives
$a$. -/
theorem instantiate_var_zero {C : Type u} {n : ℕ} (a : Tm C n) :
    (var 0 : Tm C (n + 1)).instantiate a = a := rfl

/-- **T1: instantiation at an outer variable.** Instantiating a body that is the variable $1$
lowers it to the variable $0$. -/
theorem instantiate_var_one {C : Type u} {n : ℕ} (a : Tm C (n + 1)) :
    (var (Fin.succ 0) : Tm C (n + 2)).instantiate a = var 0 := rfl

/-- **T1: renaming fixes the bound variable.** Shifting $\lambda x{:}A.\,x$ shifts the annotation
$A$ and leaves the bound variable $0$ of the body unchanged. -/
theorem rename_succ_lam_var {C : Type u} {n : ℕ} (A : Tm C n) :
    (lam A (var 0)).rename Fin.succ = lam (A.rename Fin.succ) (var 0) := rfl

/-- **T1: substitution under a product shifts.** Substituting $\sigma$ into a product whose
codomain applies the bound variable to the outer variable $i$ keeps the bound variable and
replaces the outer variable by $\sigma(i)$ with its free variables shifted up by one. -/
theorem subst_pi_shift {C : Type u} {n k : ℕ} (σ : Fin n → Tm C k) (A : Tm C n) (i : Fin n) :
    (pi A (app (var 0) (var i.succ))).subst σ =
      pi (A.subst σ) (app (var 0) ((σ i).rename Fin.succ)) := rfl

/-! ### T2: β-steps -/

/-- **T2: the polymorphic identity applied to a type.** With a constant $s$ in place of $*$,
$(\lambda\alpha{:}s.\,\lambda a{:}\alpha.\,a)\,X \to \lambda a{:}X.\,a$ (Barendregt, *Lambda
calculi with types*, Examples 5.1.15(2)). -/
theorem step_polyId_type {C : Type u} {n : ℕ} (s : C) (X : Tm C n) :
    Step (app (lam (const s) (lam (var 0) (var 0))) X) (lam X (var 0)) := .beta

/-- **T2: the identity applied to a term.** $(\lambda a{:}A.\,a)\,b \to b$. -/
theorem step_id_app {C : Type u} {n : ℕ} (A b : Tm C n) : Step (app (lam A (var 0)) b) b :=
  .beta

/-- **T2: reduction in function position.** The first step of
$(\lambda\alpha{:}s.\,\lambda a{:}\alpha.\,a)\,A\,b \to (\lambda a{:}A.\,a)\,b \to b$. -/
theorem step_polyId_app {C : Type u} {n : ℕ} (s : C) (A b : Tm C n) :
    Step (app (app (lam (const s) (lam (var 0) (var 0))) A) b) (app (lam A (var 0)) b) :=
  .appL .beta

/-! ### T3: normal forms -/

/-- **T3: constants are β-normal.** A constant does not reduce. -/
theorem const_normal {C : Type u} {n : ℕ} (c : C) (t : Tm C n) : ¬ Step (const c) t := by
  intro h
  cases h

/-! ### T4: conversion -/

/-- **T4: an instance of symmetry of conversion.** The reduct $\lambda a{:}X.\,a$ is
β-convertible to $(\lambda\alpha{:}s.\,\lambda a{:}\alpha.\,a)\,X$. -/
theorem conv_polyId_type_symm {C : Type u} {n : ℕ} (s : C) (X : Tm C n) :
    Conv (lam X (var 0)) (app (lam (const s) (lam (var 0) (var 0))) X) :=
  .symm _ _ (.rel _ _ (step_polyId_type s X))

/-! ### T10: conversion is the equivalence closure of reduction -/

/-- **T10: conversion is the equivalence closure of reduction.** By definition, β-conversion is
the equivalence closure `Relation.EqvGen` of one-step β-reduction. -/
theorem conv_eq_eqvGen {C : Type u} {n : ℕ} : @Conv C n = Relation.EqvGen (@Step C n) := rfl

end Cslib.Languages.LambdaCalculus.PTS.Tests
