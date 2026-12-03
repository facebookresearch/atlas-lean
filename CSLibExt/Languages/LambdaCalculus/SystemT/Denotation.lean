/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.SystemT.Reduction
public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.Denotational

/-!
# Denotational semantics of System T

System T has a set-theoretic semantics: the base type `nat` denotes the natural numbers, an
arrow type the full function space, and a term, in an environment for its context, denotes an
element of the denotation of its type. Zero and successor denote zero and successor, and the
recursor denotes primitive recursion: `R u v t` denotes `Nat.rec` with base the denotation of
`u` and step `k, a ↦ v a k`, applied to the denotation of `t`. Types, contexts and variables are
those of the simply typed lambda calculus, so the denotations of types and the environments are
`Stlc.Ty.denote` and `Stlc.Env` with the base type interpreted as `ℕ`.

Renaming and substitution act on denotations by composition with environments, and every
reduction step preserves denotations. Since the numeral of `n` denotes `n`, a closed term reduces
to at most one numeral (`numeral_unique`).

## Main definitions

* `NatInterp`, `Env`, `Env.empty`: the interpretation of the base type, semantic environments
  and the empty environment.
* `Tm.denote`: the denotation of a term; `Sub.denote`: the environment of a substitution.

## Main statements

* `Tm.denote_rename`, `Tm.denote_subst`, `Tm.denote_instantiate`.
* `Step.denote_eq`, `Steps.denote_eq`: reduction preserves denotations.
* `denote_numeral`: the numeral of `n` denotes `n`.

## References

* J.-Y. Girard, Y. Lafont, P. Taylor, *Proofs and Types*, Cambridge University Press, 1989,
  §7.1.3 (intended meaning of the constants and the recursor).
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.SystemT

open scoped CslibStlc
open Tm

/-- **Interpretation of the base type.** The single base type of System T, $\mathsf{nat}$, is
interpreted as the set $\mathbb{N}$ of natural numbers. -/
abbrev NatInterp : Unit → Type := fun _ => ℕ

/-- **Semantic environments of System T.** An environment for a context $\Gamma$ assigns to each
variable of type $A$ in $\Gamma$ an element of the denotation of $A$, where $\mathsf{nat}$
denotes $\mathbb{N}$ and $A \Rightarrow B$ the set of all functions from the denotation of $A$ to
the denotation of $B$. -/
abbrev Env (Γ : List Ty) : Type := Stlc.Env NatInterp Γ

/-- **The empty environment.** The environment for the empty context, defined by elimination on
its variable argument. -/
def Env.empty : Env [] := fun x => nomatch x

/-- **Denotation of a System T term.** The denotation of a term $t$ of type $A$ in context
$\Gamma$, in an environment $\eta$ for $\Gamma$, is the element of the denotation of $A$ defined
by recursion on $t$: a variable $x$ denotes $\eta(x)$; an abstraction $\lambda b$ denotes the
function sending $a$ to the denotation of $b$ in $\eta$ extended by $a$; an application $f\,a$
denotes the denotation of $f$ applied to the denotation of $a$; $\mathsf{zero}$ denotes $0$;
$\mathsf{succ}\,t$ denotes the successor of the denotation of $t$; and $\mathsf{R}\,u\,v\,t$
denotes $g(m)$, where $m$ is the denotation of $t$ and $g$ is defined by primitive recursion by
$g(0) = [\![u]\!]$ and $g(k + 1) = [\![v]\!]\,(g(k))\,(k)$. -/
def Tm.denote : {Γ : List Ty} → {A : Ty} → Tm Γ A → Env Γ → Stlc.Ty.denote NatInterp A
  | _, _, .var x, η => η x
  | _, _, .lam b, η => fun a => Tm.denote b (Stlc.Env.cons a η)
  | _, _, .app f a, η => Tm.denote f η (Tm.denote a η)
  | _, _, .zero, _ => (0 : ℕ)
  | _, _, .succ t, η => Nat.succ (Tm.denote t η)
  | _, _, .natRec u v t, η =>
    Nat.rec (motive := fun _ => _) (Tm.denote u η) (fun k acc => Tm.denote v η acc k)
      (Tm.denote t η : ℕ)

/-- **Renaming lemma for denotations.** For every renaming $\rho$ from $\Gamma$ to $\Delta$, every
term $t$ in context $\Gamma$ and every environment $\eta$ for $\Delta$, the denotation of the
renamed term $t[\rho]$ in $\eta$ is the denotation of $t$ in the environment
$\eta \circ \rho$. -/
theorem Tm.denote_rename {Γ Δ : List Ty} {A : Ty} (ρ : Ren Γ Δ) (t : Tm Γ A) (η : Env Δ) :
    (t.rename ρ).denote η = t.denote (Stlc.Env.rename ρ η) := by
  induction t generalizing Δ with
  | var => rfl
  | lam body ih =>
    funext a
    change (body.rename (Stlc.Var.lift ρ)).denote (Stlc.Env.cons a η) = _
    rw [ih]
    apply congrArg (Tm.denote body)
    funext C x
    cases x <;> rfl
  | app f a ihf iha => simp only [Tm.rename, Tm.denote, ihf, iha]
  | zero => rfl
  | succ t ih => change Nat.succ ((t.rename ρ).denote η) = _; rw [ih]; rfl
  | natRec u v t ihu ihv iht => simp only [Tm.rename, Tm.denote, ihu, ihv, iht]

/-- **The environment of a substitution.** For a substitution $\sigma$ from $\Gamma$ to
$\Delta$ and an environment $\eta$ for $\Delta$, this is the environment for $\Gamma$ that sends
each variable $x$ to the denotation of $\sigma(x)$ in $\eta$. -/
def Sub.denote {Γ Δ : List Ty} (σ : Sub Γ Δ) (η : Env Δ) : Env Γ := fun x => (σ x).denote η

/-- **Substitution lemma for denotations.** For every substitution $\sigma$ from $\Gamma$ to
$\Delta$, every term $t$ in context $\Gamma$ and every environment $\eta$ for $\Delta$, the
denotation of the substituted term $t[\sigma]$ in $\eta$ is the denotation of $t$ in the
environment of $\sigma$ and $\eta$. -/
theorem Tm.denote_subst {Γ Δ : List Ty} {A : Ty} (σ : Sub Γ Δ) (t : Tm Γ A) (η : Env Δ) :
    (t.subst σ).denote η = t.denote (Sub.denote σ η) := by
  induction t generalizing Δ with
  | var => rfl
  | lam body ih =>
    funext a
    change (body.subst (Sub.lift σ)).denote (Stlc.Env.cons a η) = _
    rw [ih]
    apply congrArg (Tm.denote body)
    funext C x
    cases x with
    | zero => rfl
    | succ x =>
      change ((σ x).rename .succ).denote (Stlc.Env.cons a η) = _
      rw [Tm.denote_rename]; rfl
  | app f a ihf iha => simp only [Tm.subst, Tm.denote, ihf, iha]
  | zero => rfl
  | succ t ih => change Nat.succ ((t.subst σ).denote η) = _; rw [ih]; rfl
  | natRec u v t ihu ihv iht => simp only [Tm.subst, Tm.denote, ihu, ihv, iht]

/-- **Denotation of an instantiation.** For every term $b$ of type $B$ in the context $\Gamma$
extended by a newest variable of type $A$, every term $a$ of type $A$ in $\Gamma$ and every
environment $\eta$ for $\Gamma$, the denotation of $b[a]$ in $\eta$ is the denotation of $b$ in
$\eta$ extended by the denotation of $a$ in $\eta$. -/
theorem Tm.denote_instantiate {Γ : List Ty} {A B : Ty} (body : Tm (A :: Γ) B) (a : Tm Γ A)
    (η : Env Γ) :
    (body.instantiate a).denote η = body.denote (Stlc.Env.cons (a.denote η) η) := by
  rw [Tm.instantiate, Tm.denote_subst]
  apply congrArg (Tm.denote body)
  funext C x
  cases x <;> rfl

/-- **One reduction step preserves denotations.** If $t \to t'$, then $t$ and $t'$ have the same
denotation in every environment for their context. -/
theorem Step.denote_eq {Γ : List Ty} {A : Ty} {t t' : Tm Γ A} (h : Step t t') (η : Env Γ) :
    t.denote η = t'.denote η := by
  induction h with
  | beta => exact (Tm.denote_instantiate _ _ η).symm
  | natRecZero => rfl
  | natRecSucc => rfl
  | appFun _ ih => simp only [Tm.denote, ih η]
  | appArg _ ih => simp only [Tm.denote, ih η]
  | lam _ ih => funext a; exact ih _
  | succ _ ih => change Nat.succ _ = Nat.succ _; rw [ih η]
  | natRecBase _ ih => simp only [Tm.denote, ih η]
  | natRecStep _ ih => simp only [Tm.denote, ih η]
  | natRecArg _ ih => simp only [Tm.denote, ih η]

/-- **Reduction preserves denotations.** If $t \to^* t'$, then $t$ and $t'$ have the same
denotation in every environment for their context. -/
theorem Steps.denote_eq {Γ : List Ty} {A : Ty} {t t' : Tm Γ A} (h : Steps t t') (η : Env Γ) :
    t.denote η = t'.denote η := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (Step.denote_eq hs η)

/-- **Denotation of a numeral.** In every environment, the numeral of a natural number $n$
denotes $n$. -/
theorem denote_numeral {Γ : List Ty} (η : Env Γ) (n : ℕ) :
    (numeral n : Tm Γ .nat).denote η = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [numeral_succ]
    change Nat.succ ((numeral n : Tm Γ .nat).denote η) = n + 1
    rw [ih]

end Cslib.Languages.LambdaCalculus.SystemT
