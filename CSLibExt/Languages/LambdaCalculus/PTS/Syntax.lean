/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.SystemF.TypeSubstitution
public import Mathlib.Logic.Relation

/-!
# Pseudo-terms of pure type systems

The pure type systems of Barendregt (*Lambda calculi with types*, 1992, §5.2) share one set of
pseudo-terms, built from variables, constants, application, abstraction $\lambda x{:}A.\,b$ and
the product $\Pi x{:}A.\,B$ (Definition 5.1.10(1)); types are pseudo-terms as well. Here they are
well-scoped de Bruijn terms: a pseudo-term `Tm C n` has constants from `C` and its free variables
among the de Bruijn indices `Fin n`, and the body of a binder lies in scope `n + 1`, where the
index `0` is the bound variable. Pseudo-terms that differ only in the names of their bound
variables are therefore equal (Notation 2.1.4), and the scope bounds the free variables.

This file defines simultaneous renaming and substitution, the instantiation $b[x := a]$ of the
bound variable of a body, one-step β-reduction as the compatible closure of the contraction
$(\lambda x{:}A.\,b)\,a \to b[x := a]$ (Definition 5.1.10(2)), which also reduces inside the type
annotation of a binder, and β-conversion as the equivalence closure of one-step β-reduction. It
states the composition laws of renaming and substitution, including the de Bruijn form of the
substitution lemma (Proposition 2.1.6), and the stability of reduction and conversion under
renaming and substitution.

## References

* H. P. Barendregt, *Lambda calculi with types*, in S. Abramsky, D. M. Gabbay and
  T. S. E. Maibaum (eds.), *Handbook of Logic in Computer Science*, Vol. 2, Oxford University
  Press, 1992: Notation 2.1.4, Definition 2.1.5 and Proposition 2.1.6 (substitution),
  Definition 5.1.10 (pseudo-terms and β-reduction), §5.2 (pure type systems).
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.PTS

universe u

/-- **Pseudo-terms of pure type systems.** For a type $C$ of constants and a natural number $n$,
the pseudo-terms in scope $n$ are generated as follows: every de Bruijn index $i < n$ is a
variable; every constant $c \in C$ is a pseudo-term; if $f$ and $a$ are pseudo-terms, so is the
application $f\,a$; and if $A$ is a pseudo-term in scope $n$ and $b$ and $B$ are pseudo-terms in
scope $n + 1$, then the abstraction $\lambda x{:}A.\,b$ and the product $\Pi x{:}A.\,B$ are
pseudo-terms in scope $n$, whose bound variable $x$ is the index $0$ of $b$ and of $B$
(Barendregt, *Lambda calculi with types*, Definition 5.1.10(1), with de Bruijn indices for the
variables). -/
inductive Tm (C : Type u) : ℕ → Type u where
  | var {n : ℕ} : Fin n → Tm C n
  | const {n : ℕ} : C → Tm C n
  | app {n : ℕ} : Tm C n → Tm C n → Tm C n
  | lam {n : ℕ} : Tm C n → Tm C (n + 1) → Tm C n
  | pi {n : ℕ} : Tm C n → Tm C (n + 1) → Tm C n

namespace Tm

variable {C : Type u}

/-- **Renaming of pseudo-terms.** For a map $\rho$ from the indices below $n$ to the indices below
$k$, renaming sends a pseudo-term in scope $n$ to the pseudo-term in scope $k$ that replaces each
free variable $i$ by $\rho(i)$. Under a binder it renames along the lift of $\rho$, which fixes
the bound variable $0$ and sends $i + 1$ to $\rho(i) + 1$. -/
def rename {n k : ℕ} (ρ : Fin n → Fin k) : Tm C n → Tm C k
  | var i => var (ρ i)
  | const c => const c
  | app f a => app (rename ρ f) (rename ρ a)
  | lam A b => lam (rename ρ A) (rename (SystemF.liftRen ρ) b)
  | pi A B => pi (rename ρ A) (rename (SystemF.liftRen ρ) B)

/-- **Lifting a substitution under a binder.** For a substitution $\sigma$ that assigns to each
index below $n$ a pseudo-term in scope $k$, the lifted substitution assigns to the bound variable
$0$ the variable $0$ and to the index $i + 1$ the pseudo-term $\sigma(i)$ with its free variables
shifted up by one. -/
def liftSub {n k : ℕ} (σ : Fin n → Tm C k) : Fin (n + 1) → Tm C (k + 1) :=
  Fin.cases (var 0) (fun i => rename Fin.succ (σ i))

/-- **Substitution in pseudo-terms.** For a substitution $\sigma$ that assigns to each index below
$n$ a pseudo-term in scope $k$, simultaneous substitution sends a pseudo-term in scope $n$ to the
pseudo-term in scope $k$ that replaces each free variable $i$ by $\sigma(i)$. Under a binder it
substitutes along the lifted substitution, so no variable is captured. -/
def subst {n k : ℕ} (σ : Fin n → Tm C k) : Tm C n → Tm C k
  | var i => σ i
  | const c => const c
  | app f a => app (subst σ f) (subst σ a)
  | lam A b => lam (subst σ A) (subst (liftSub σ) b)
  | pi A B => pi (subst σ A) (subst (liftSub σ) B)

/-- **Instantiating the bound variable.** For a body $b$ in scope $n + 1$ and a pseudo-term $a$ in
scope $n$, the instantiation $b[x := a]$ substitutes $a$ for the bound variable $0$ of $b$ and
lowers the other indices by one: the de Bruijn form of the substitution of Barendregt, *Lambda
calculi with types*, Definition 2.1.5. -/
def instantiate {n : ℕ} (b : Tm C (n + 1)) (a : Tm C n) : Tm C n :=
  subst (Fin.cases a var) b

/-- **Renaming along the identity.** Renaming a pseudo-term along the identity map leaves it
unchanged. -/
@[simp] theorem rename_id {n : ℕ} (t : Tm C n) : rename id t = t := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | app _ _ ihf iha => simp only [rename, ihf, iha]
  | lam _ _ ihA ihb => simp only [rename, SystemF.liftRen_id, ihA, ihb]
  | pi _ _ ihA ihB => simp only [rename, SystemF.liftRen_id, ihA, ihB]

/-- **Composition of renamings.** Renaming along $\rho$ and then along $\tau$ is renaming along
$\tau \circ \rho$. -/
theorem rename_comp {n k l : ℕ} (ρ : Fin n → Fin k) (τ : Fin k → Fin l) (t : Tm C n) :
    rename τ (rename ρ t) = rename (τ ∘ ρ) t := by
  induction t generalizing k l with
  | var _ => rfl
  | const _ => rfl
  | app _ _ ihf iha => simp only [rename, ihf, iha]
  | lam _ _ ihA ihb => simp only [rename, SystemF.liftRen_comp, ihA, ihb]
  | pi _ _ ihA ihB => simp only [rename, SystemF.liftRen_comp, ihA, ihB]

/-- **Lifted substitution at the bound variable.** A substitution lifted under a binder sends the
bound variable $0$ to the variable $0$. -/
@[simp] theorem liftSub_zero {n k : ℕ} (σ : Fin n → Tm C k) : liftSub σ 0 = var 0 := by
  rfl

/-- **Lifted substitution at an outer variable.** A substitution $\sigma$ lifted under a binder
sends the index $i + 1$ to $\sigma(i)$ with its free variables shifted up by one. -/
@[simp] theorem liftSub_succ {n k : ℕ} (σ : Fin n → Tm C k) (i : Fin n) :
    liftSub σ i.succ = rename Fin.succ (σ i) := by
  rfl

/-- **Lifting the variable substitution.** Lifting the substitution that sends each index to its
variable gives the substitution that sends each index of the larger scope to its variable. -/
@[simp] theorem liftSub_var {n : ℕ} : liftSub (var : Fin n → Tm C n) = var := by
  funext i
  induction i using Fin.cases <;> rfl

/-- **Substitution by variables.** Substituting for each index its own variable leaves a
pseudo-term unchanged. -/
@[simp] theorem subst_id {n : ℕ} (t : Tm C n) : subst var t = t := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | app _ _ ihf iha => simp only [subst, ihf, iha]
  | lam _ _ ihA ihb => simp only [subst, liftSub_var, ihA, ihb]
  | pi _ _ ihA ihB => simp only [subst, liftSub_var, ihA, ihB]

/-- Lifting a substitution by variables gives the substitution by variables along the lifted
renaming (helper for `subst_var_rename`). -/
private theorem liftSub_var_comp {n k : ℕ} (ρ : Fin n → Fin k) :
    liftSub (var ∘ ρ : Fin n → Tm C k) = var ∘ SystemF.liftRen ρ := by
  funext i
  induction i using Fin.cases <;> rfl

/-- **Renaming is substitution by variables.** Substituting for each index $i$ the variable
$\rho(i)$ is renaming along $\rho$. -/
@[simp] theorem subst_var_rename {n k : ℕ} (ρ : Fin n → Fin k) (t : Tm C n) :
    subst (var ∘ ρ) t = rename ρ t := by
  induction t generalizing k with
  | var _ => rfl
  | const _ => rfl
  | app _ _ ihf iha => simp only [subst, rename, ihf, iha]
  | lam _ _ ihA ihb => simp only [subst, rename, liftSub_var_comp, ihA, ihb]
  | pi _ _ ihA ihB => simp only [subst, rename, liftSub_var_comp, ihA, ihB]

/-- A lifted substitution after a lifted renaming is the lift of their composite (helper for
`subst_rename`). -/
private theorem liftSub_comp_liftRen {n k l : ℕ} (ρ : Fin n → Fin k) (σ : Fin k → Tm C l) :
    liftSub σ ∘ SystemF.liftRen ρ = liftSub (σ ∘ ρ) := by
  funext i
  induction i using Fin.cases <;> rfl

/-- **Substitution after renaming.** Substituting $\sigma$ into the renaming of $t$ along $\rho$ is
substituting $\sigma \circ \rho$ into $t$. -/
theorem subst_rename {n k l : ℕ} (ρ : Fin n → Fin k) (σ : Fin k → Tm C l) (t : Tm C n) :
    subst σ (rename ρ t) = subst (σ ∘ ρ) t := by
  induction t generalizing k l with
  | var _ => rfl
  | const _ => rfl
  | app _ _ ihf iha => simp only [rename, subst, ihf, iha]
  | lam _ _ ihA ihb => simp only [rename, subst, ihA, ihb, liftSub_comp_liftRen]
  | pi _ _ ihA ihB => simp only [rename, subst, ihA, ihB, liftSub_comp_liftRen]

/-- Renaming along a lifted renaming after a lifted substitution is the lift of the renamed
substitution (helper for `rename_subst`). -/
private theorem rename_liftRen_liftSub {n k l : ℕ} (σ : Fin n → Tm C k) (ρ : Fin k → Fin l) :
    rename (SystemF.liftRen ρ) ∘ liftSub σ = liftSub (rename ρ ∘ σ) := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ j =>
    change rename (SystemF.liftRen ρ) (rename Fin.succ (σ j)) = rename Fin.succ (rename ρ (σ j))
    rw [rename_comp, rename_comp]
    rfl

/-- **Renaming after substitution.** Renaming along $\rho$ the substitution of $\sigma$ into $t$ is
substituting into $t$ the renamings along $\rho$ of the pseudo-terms $\sigma(i)$. -/
theorem rename_subst {n k l : ℕ} (σ : Fin n → Tm C k) (ρ : Fin k → Fin l) (t : Tm C n) :
    rename ρ (subst σ t) = subst (rename ρ ∘ σ) t := by
  induction t generalizing k l with
  | var _ => rfl
  | const _ => rfl
  | app _ _ ihf iha => simp only [subst, rename, ihf, iha]
  | lam _ _ ihA ihb => simp only [subst, rename, ihA, ihb, rename_liftRen_liftSub]
  | pi _ _ ihA ihB => simp only [subst, rename, ihA, ihB, rename_liftRen_liftSub]

/-- Substituting along a lifted substitution after a lifted substitution is the lift of their
composite (helper for `subst_comp`). -/
private theorem liftSub_subst_comp {n k l : ℕ} (σ : Fin n → Tm C k) (τ : Fin k → Tm C l) :
    subst (liftSub τ) ∘ liftSub σ = liftSub (subst τ ∘ σ) := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ j =>
    change subst (liftSub τ) (rename Fin.succ (σ j)) = rename Fin.succ (subst τ (σ j))
    rw [subst_rename, rename_subst]
    rfl

/-- **Composition of substitutions.** Substituting $\sigma$ and then $\tau$ is substituting the map
that sends each index $i$ to the substitution of $\tau$ into $\sigma(i)$. -/
theorem subst_comp {n k l : ℕ} (σ : Fin n → Tm C k) (τ : Fin k → Tm C l) (t : Tm C n) :
    subst τ (subst σ t) = subst (subst τ ∘ σ) t := by
  induction t generalizing k l with
  | var _ => rfl
  | const _ => rfl
  | app _ _ ihf iha => simp only [subst, ihf, iha]
  | lam _ _ ihA ihb => simp only [subst, ihA, ihb, liftSub_subst_comp]
  | pi _ _ ihA ihB => simp only [subst, ihA, ihB, liftSub_subst_comp]

/-- **Instantiating a shifted body.** A body obtained by shifting the free variables of $t$ up by
one does not use its bound variable, so instantiating it with any $a$ gives back $t$. -/
@[simp] theorem instantiate_rename_succ {n : ℕ} (t a : Tm C n) :
    instantiate (rename Fin.succ t) a = t := by
  unfold instantiate
  rw [subst_rename]
  exact subst_id t

/-- Renaming after the substitution that instantiates with `a` is the substitution that
instantiates with the renamed `a`, after the lifted renaming (helper for `rename_instantiate`). -/
private theorem rename_comp_cases {n k : ℕ} (ρ : Fin n → Fin k) (a : Tm C n) :
    rename ρ ∘ (Fin.cases a var : Fin (n + 1) → Tm C n) =
      (Fin.cases (rename ρ a) var : Fin (k + 1) → Tm C k) ∘ SystemF.liftRen ρ := by
  funext i
  induction i using Fin.cases <;> rfl

/-- **Renaming an instantiation.** Renaming $b[x := a]$ along $\rho$ is instantiating the renaming
of $b$ along the lift of $\rho$ with the renaming of $a$ along $\rho$. -/
theorem rename_instantiate {n k : ℕ} (ρ : Fin n → Fin k) (b : Tm C (n + 1)) (a : Tm C n) :
    rename ρ (instantiate b a) = instantiate (rename (SystemF.liftRen ρ) b) (rename ρ a) := by
  unfold instantiate
  rw [rename_subst, subst_rename, rename_comp_cases]

/-- Substituting after the substitution that instantiates with `a` is the substitution that
instantiates with the substituted `a`, after the lifted substitution (helper for
`subst_instantiate`). -/
private theorem subst_comp_cases {n k : ℕ} (σ : Fin n → Tm C k) (a : Tm C n) :
    subst σ ∘ (Fin.cases a var : Fin (n + 1) → Tm C n) =
      subst (Fin.cases (subst σ a) var : Fin (k + 1) → Tm C k) ∘ liftSub σ := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ j => exact (instantiate_rename_succ (σ j) (subst σ a)).symm

/-- **Substitution lemma.** Substituting $\sigma$ into $b[x := a]$ is instantiating the
substitution of the lifted $\sigma$ into $b$ with the substitution of $\sigma$ into $a$. This is
the de Bruijn form of the substitution lemma $M[x := N][y := L] \equiv M[y := L][x := N[y := L]]$
for $x \not\equiv y$ and $x \notin \mathrm{FV}(L)$ (Barendregt, *Lambda calculi with types*,
Proposition 2.1.6). -/
theorem subst_instantiate {n k : ℕ} (σ : Fin n → Tm C k) (b : Tm C (n + 1)) (a : Tm C n) :
    subst σ (instantiate b a) = instantiate (subst (liftSub σ) b) (subst σ a) := by
  unfold instantiate
  rw [subst_comp, subst_comp, subst_comp_cases]

end Tm

/-- **One-step β-reduction of pseudo-terms.** A pseudo-term $t$ reduces in one step to $t'$ when
$t'$ arises from $t$ by contracting one β-redex $(\lambda x{:}A.\,b)\,a$ to $b[x := a]$ anywhere
in $t$: in the function or the argument of an application, in the type annotation or the body of
an abstraction, or in the domain or the codomain of a product. This is the compatible closure of
the β-contraction of Barendregt, *Lambda calculi with types*, Definition 5.1.10(2); it is defined
on all pseudo-terms, typable or not. -/
inductive Step {C : Type u} : {n : ℕ} → Tm C n → Tm C n → Prop where
  | beta {n : ℕ} {A : Tm C n} {b : Tm C (n + 1)} {a : Tm C n} :
      Step (.app (.lam A b) a) (b.instantiate a)
  | appL {n : ℕ} {f f' a : Tm C n} : Step f f' → Step (.app f a) (.app f' a)
  | appR {n : ℕ} {f a a' : Tm C n} : Step a a' → Step (.app f a) (.app f a')
  | lamA {n : ℕ} {A A' : Tm C n} {b : Tm C (n + 1)} : Step A A' → Step (.lam A b) (.lam A' b)
  | lamB {n : ℕ} {A : Tm C n} {b b' : Tm C (n + 1)} : Step b b' → Step (.lam A b) (.lam A b')
  | piA {n : ℕ} {A A' : Tm C n} {B : Tm C (n + 1)} : Step A A' → Step (.pi A B) (.pi A' B)
  | piB {n : ℕ} {A : Tm C n} {B B' : Tm C (n + 1)} : Step B B' → Step (.pi A B) (.pi A B')

/-- **Conversion of pseudo-terms.** Two pseudo-terms are β-convertible, $t =_\beta t'$, when they
are related by the equivalence closure of one-step β-reduction (Barendregt, *Lambda calculi with
types*, Definitions 2.3.2 and 5.1.10(2)). This is the conversion of the typing rules of pure type
systems. -/
abbrev Conv {C : Type u} {n : ℕ} : Tm C n → Tm C n → Prop :=
  Relation.EqvGen (Step (C := C) (n := n))

/-- **Stability of β-reduction under renaming.** If $t$ reduces to $t'$ in one step, then the
renaming of $t$ along $\rho$ reduces in one step to the renaming of $t'$ along $\rho$. -/
theorem Step.rename {C : Type u} {n k : ℕ} (ρ : Fin n → Fin k) {t t' : Tm C n} (h : Step t t') :
    Step (t.rename ρ) (t'.rename ρ) := by
  induction h generalizing k with
  | beta =>
    rw [Tm.rename_instantiate]
    exact .beta
  | appL _ ih => exact .appL (ih ρ)
  | appR _ ih => exact .appR (ih ρ)
  | lamA _ ih => exact .lamA (ih ρ)
  | lamB _ ih => exact .lamB (ih (SystemF.liftRen ρ))
  | piA _ ih => exact .piA (ih ρ)
  | piB _ ih => exact .piB (ih (SystemF.liftRen ρ))

/-- **Stability of β-reduction under substitution.** If $t$ reduces to $t'$ in one step, then the
substitution of $\sigma$ into $t$ reduces in one step to the substitution of $\sigma$ into $t'$. -/
theorem Step.subst {C : Type u} {n k : ℕ} (σ : Fin n → Tm C k) {t t' : Tm C n} (h : Step t t') :
    Step (t.subst σ) (t'.subst σ) := by
  induction h generalizing k with
  | beta =>
    rw [Tm.subst_instantiate]
    exact .beta
  | appL _ ih => exact .appL (ih σ)
  | appR _ ih => exact .appR (ih σ)
  | lamA _ ih => exact .lamA (ih σ)
  | lamB _ ih => exact .lamB (ih (Tm.liftSub σ))
  | piA _ ih => exact .piA (ih σ)
  | piB _ ih => exact .piB (ih (Tm.liftSub σ))

/-- **Stability of β-conversion under renaming.** Renaming along $\rho$ sends β-convertible
pseudo-terms to β-convertible pseudo-terms. -/
theorem Conv.rename {C : Type u} {n k : ℕ} (ρ : Fin n → Fin k) {t t' : Tm C n} (h : Conv t t') :
    Conv (t.rename ρ) (t'.rename ρ) := by
  induction h with
  | rel _ _ hs => exact .rel _ _ (Step.rename ρ hs)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- **Stability of β-conversion under substitution.** Substituting $\sigma$ sends β-convertible
pseudo-terms to β-convertible pseudo-terms. -/
theorem Conv.subst {C : Type u} {n k : ℕ} (σ : Fin n → Tm C k) {t t' : Tm C n} (h : Conv t t') :
    Conv (t.subst σ) (t'.subst σ) := by
  induction h with
  | rel _ _ hs => exact .rel _ _ (Step.subst σ hs)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end Cslib.Languages.LambdaCalculus.PTS
