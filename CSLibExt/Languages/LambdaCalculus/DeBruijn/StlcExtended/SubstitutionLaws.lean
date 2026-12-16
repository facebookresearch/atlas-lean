/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.DeBruijn.StlcExtended.Substitution

/-!
# Algebra of renamings and substitutions for the extended simply typed lambda calculus

This file develops the equational theory of the intrinsically typed de Bruijn operations of
`CSLibExt.Languages.LambdaCalculus.DeBruijn.StlcExtended.Substitution`: the extension `Sub.cons`
of a substitution by a term for a new newest variable, the composition `Sub.comp` of
substitutions, the fusion laws between renaming and substitution, and the composition law
`Tm.subst_subst`. The last law of the file, `Tm.subst_cons`, turns a lifted substitution followed
by instantiation of the newest variable into substitution by an extended substitution; the
termination proof of `CSLibExt.Languages.LambdaCalculus.DeBruijn.StlcExtended.Termination` uses
it at every binder.

The development follows, for the fourteen term formers of the extended calculus, the one for the
simply typed lambda calculus in `CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.SubstitutionLaws`,
which is organized after the intrinsically typed treatment of the PLFA chapter *DeBruijn*.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.StlcExtended

open scoped CslibStlcExtended

universe u

namespace Sub

/-- **Extension of a substitution.** Given a term $a$ of type $A$ in a context $\Delta$ and a
substitution $\sigma$ from $\Gamma$ to $\Delta$, the extension of $\sigma$ by $a$ is the
substitution from $A :: \Gamma$ to $\Delta$ that sends the newest variable to $a$ and sends each
older variable $x$ of $\Gamma$ to $\sigma(x)$. -/
def cons {Base : Type u} {A : Ty Base} {Γ Δ : List (Ty Base)} (a : Tm Δ A) (σ : Sub Γ Δ) :
    Sub (A :: Γ) Δ
  | _, .zero => a
  | _, .succ x => σ x

/-- **Composition of substitutions.** For substitutions $\sigma$ from $\Gamma$ to $\Delta$ and
$\tau$ from $\Delta$ to $\Xi$, the composite of $\sigma$ followed by $\tau$ is the substitution
from $\Gamma$ to $\Xi$ that sends each variable $x$ of $\Gamma$ to the result of applying $\tau$
to $\sigma(x)$. -/
def comp {Base : Type u} {Γ Δ Ξ : List (Ty Base)} (σ : Sub Γ Δ) (τ : Sub Δ Ξ) : Sub Γ Ξ :=
  fun x ↦ Tm.subst τ (σ x)

end Sub

namespace Tm

/-- **Renaming commutes with weakening.** Let $\rho$ be a renaming from $\Gamma$ to $\Delta$, $t$
a term of type $A$ in $\Gamma$, and $B$ a type. Weakening $t$ by a new newest variable of type
$B$ and then renaming by the lift of $\rho$ under that variable gives the same term as renaming
$t$ by $\rho$ and then weakening by a new newest variable of type $B$. -/
theorem rename_weaken {Base : Type u} {A B : Ty Base} {Γ Δ : List (Ty Base)} (ρ : Ren Γ Δ)
    (t : Tm Γ A) :
    rename (Var.lift (A := B) ρ) (weaken (B := B) t) = weaken (B := B) (rename ρ t) :=
  by
    rw [weaken, rename_comp, weaken, rename_comp]
    apply rename_congr
    intro C x
    rfl

/-- Lifting commutes with renaming the images of a substitution: for a substitution $\sigma$
from $\Gamma$ to $\Delta$, a renaming $\rho$ from $\Delta$ to $\Xi$ and a variable $x$ of
$A :: \Gamma$, renaming the lift of $\sigma$ at $x$ by the lift of $\rho$ gives the lift, at $x$,
of the substitution that sends each $y$ to $\sigma(y)$ renamed by $\rho$. -/
private theorem rename_lift_apply {Base : Type u} {A B : Ty Base} {Γ Δ Ξ : List (Ty Base)}
    (σ : Sub Γ Δ) (ρ : Ren Δ Ξ) (x : Var (A :: Γ) B) :
    rename (Var.lift ρ) (Sub.lift σ x) = Sub.lift (fun y ↦ rename ρ (σ y)) x :=
  by
    cases x with
    | zero => rfl
    | succ x => exact rename_weaken ρ (σ x)

/-- **Renaming after substitution.** Let $\sigma$ be a substitution from $\Gamma$ to $\Delta$,
$\rho$ a renaming from $\Delta$ to $\Xi$ and $t$ a term of type $A$ in $\Gamma$. Renaming by
$\rho$ the result of applying $\sigma$ to $t$ gives the result of applying to $t$ the
substitution that sends each variable $x$ of $\Gamma$ to $\sigma(x)$ renamed by $\rho$. -/
theorem rename_subst {Base : Type u} {A : Ty Base} {Γ Δ Ξ : List (Ty Base)} (ρ : Ren Δ Ξ)
    (σ : Sub Γ Δ) (t : Tm Γ A) : rename ρ (subst σ t) = subst (fun x ↦ rename ρ (σ x)) t :=
  by
    induction t generalizing Δ Ξ with
    | var x => rfl
    | lam body ih =>
        simp only [subst, rename]
        rw [ih (ρ := Var.lift ρ) (σ := Sub.lift σ)]
        congr 1
        exact subst_congr (fun x ↦ rename_lift_apply σ ρ x) _
    | app f a ihf iha => simp only [subst, rename, ihf, iha]
    | unit => rfl
    | pair a b iha ihb => simp only [subst, rename, iha, ihb]
    | fst p ih => simp only [subst, rename, ih]
    | snd p ih => simp only [subst, rename, ih]
    | inl a ih => simp only [subst, rename, ih]
    | inr b ih => simp only [subst, rename, ih]
    | case s l r ihs ihl ihr =>
        simp only [subst, rename]
        rw [ihs, ihl (ρ := Var.lift ρ) (σ := Sub.lift σ), ihr (ρ := Var.lift ρ) (σ := Sub.lift σ)]
        congr 1 <;> exact subst_congr (fun x ↦ rename_lift_apply σ ρ x) _
    | tt => rfl
    | ff => rfl
    | ite c t e ihc iht ihe => simp only [subst, rename, ihc, iht, ihe]
    | letIn a b iha ihb =>
        simp only [subst, rename]
        rw [iha, ihb (ρ := Var.lift ρ) (σ := Sub.lift σ)]
        congr 1
        exact subst_congr (fun x ↦ rename_lift_apply σ ρ x) _

/-- **Substitution after renaming.** Let $\rho$ be a renaming from $\Gamma$ to $\Delta$, $\sigma$
a substitution from $\Delta$ to $\Xi$ and $t$ a term of type $A$ in $\Gamma$. Renaming $t$ by
$\rho$ and then applying $\sigma$ gives the result of applying to $t$ the substitution that sends
each variable $x$ of $\Gamma$ to $\sigma(\rho(x))$. -/
theorem subst_rename {Base : Type u} {A : Ty Base} {Γ Δ Ξ : List (Ty Base)} (σ : Sub Δ Ξ)
    (ρ : Ren Γ Δ) (t : Tm Γ A) : subst σ (rename ρ t) = subst (fun x ↦ σ (ρ x)) t :=
  by
    induction t generalizing Δ Ξ with
    | var x => rfl
    | lam body ih =>
        simp only [rename, subst]
        rw [ih (σ := Sub.lift σ) (ρ := Var.lift ρ)]
        congr 1
        apply subst_congr
        intro C x
        cases x <;> rfl
    | app f a ihf iha => simp only [rename, subst, ihf, iha]
    | unit => rfl
    | pair a b iha ihb => simp only [rename, subst, iha, ihb]
    | fst p ih => simp only [rename, subst, ih]
    | snd p ih => simp only [rename, subst, ih]
    | inl a ih => simp only [rename, subst, ih]
    | inr b ih => simp only [rename, subst, ih]
    | case s l r ihs ihl ihr =>
        simp only [rename, subst]
        rw [ihs, ihl (σ := Sub.lift σ) (ρ := Var.lift ρ), ihr (σ := Sub.lift σ) (ρ := Var.lift ρ)]
        congr 1
        · apply subst_congr
          intro C x
          cases x <;> rfl
        · apply subst_congr
          intro C x
          cases x <;> rfl
    | tt => rfl
    | ff => rfl
    | ite c t e ihc iht ihe => simp only [rename, subst, ihc, iht, ihe]
    | letIn a b iha ihb =>
        simp only [rename, subst]
        rw [iha, ihb (σ := Sub.lift σ) (ρ := Var.lift ρ)]
        congr 1
        apply subst_congr
        intro C x
        cases x <;> rfl

/-- **Lifted substitution commutes with weakening.** Let $\sigma$ be a substitution from $\Gamma$
to $\Delta$, $t$ a term of type $A$ in $\Gamma$, and $B$ a type. Weakening $t$ by a new
newest variable of type $B$ and then applying the lift of $\sigma$ under that variable gives the
same term as applying $\sigma$ to $t$ and then weakening by a new newest variable of type $B$. -/
theorem subst_lift_weaken {Base : Type u} {A B : Ty Base} {Γ Δ : List (Ty Base)} (σ : Sub Γ Δ)
    (t : Tm Γ A) :
    subst (Sub.lift (A := B) σ) (weaken (B := B) t) = weaken (B := B) (subst σ t) :=
  by
    rw [weaken, subst_rename, weaken]
    rw [rename_subst]
    apply subst_congr
    intro C x
    rfl

/-- Lifting commutes with composition of substitutions: for substitutions $\sigma$ from $\Gamma$
to $\Delta$ and $\tau$ from $\Delta$ to $\Xi$ and a variable $x$ of $A :: \Gamma$, the composite
of the lifts of $\sigma$ and $\tau$ agrees at $x$ with the lift of `Sub.comp σ τ`. -/
private theorem comp_lift_apply {Base : Type u} {A B : Ty Base} {Γ Δ Ξ : List (Ty Base)}
    (σ : Sub Γ Δ) (τ : Sub Δ Ξ) (x : Var (A :: Γ) B) :
    Sub.comp (Sub.lift σ) (Sub.lift τ) x = Sub.lift (Sub.comp σ τ) x :=
  by
    cases x with
    | zero => rfl
    | succ x => exact subst_lift_weaken τ (σ x)

/-- **Composition of substitutions on terms.** Let $\sigma$ be a substitution from $\Gamma$ to
$\Delta$, $\tau$ a substitution from $\Delta$ to $\Xi$, and $t$ a term of type $A$ in $\Gamma$.
Applying $\sigma$ to $t$ and then applying $\tau$ gives the same term as applying to $t$ the
composite substitution `Sub.comp σ τ`. -/
theorem subst_subst {Base : Type u} {A : Ty Base} {Γ Δ Ξ : List (Ty Base)} (σ : Sub Γ Δ)
    (τ : Sub Δ Ξ) (t : Tm Γ A) : subst τ (subst σ t) = subst (Sub.comp σ τ) t :=
  by
    induction t generalizing Δ Ξ with
    | var x => rfl
    | lam body ih =>
        simp only [subst]
        rw [ih (σ := Sub.lift σ) (τ := Sub.lift τ)]
        congr 1
        exact subst_congr (fun x ↦ comp_lift_apply σ τ x) _
    | app f a ihf iha => simp only [subst, ihf, iha]
    | unit => rfl
    | pair a b iha ihb => simp only [subst, iha, ihb]
    | fst p ih => simp only [subst, ih]
    | snd p ih => simp only [subst, ih]
    | inl a ih => simp only [subst, ih]
    | inr b ih => simp only [subst, ih]
    | case s l r ihs ihl ihr =>
        simp only [subst]
        rw [ihs, ihl (σ := Sub.lift σ) (τ := Sub.lift τ), ihr (σ := Sub.lift σ) (τ := Sub.lift τ)]
        congr 1 <;> exact subst_congr (fun x ↦ comp_lift_apply σ τ x) _
    | tt => rfl
    | ff => rfl
    | ite c t e ihc iht ihe => simp only [subst, ihc, iht, ihe]
    | letIn a b iha ihb =>
        simp only [subst]
        rw [iha, ihb (σ := Sub.lift σ) (τ := Sub.lift τ)]
        congr 1
        exact subst_congr (fun x ↦ comp_lift_apply σ τ x) _

end Tm

namespace Sub

/-- **Lifting followed by single substitution.** Let $\sigma$ be a substitution from $\Gamma$ to
$\Delta$ and $a$ a term of type $A$ in $\Delta$. The composite of the lift of $\sigma$ under a
binder of type $A$ followed by the single substitution of $a$ for the newest variable agrees, at
every variable $x$ of $A :: \Gamma$, with the extension of $\sigma$ by $a$. -/
theorem lift_single_apply {Base : Type u} {A B : Ty Base} {Γ Δ : List (Ty Base)} (σ : Sub Γ Δ)
    (a : Tm Δ A) (x : Var (A :: Γ) B) : comp (lift σ) (single a) x = cons a σ x :=
  by
    cases x with
    | zero => rfl
    | succ x =>
        change Tm.subst (single a) (Tm.rename (fun y ↦ Var.succ y) (σ x)) = σ x
        rw [Tm.subst_rename]
        calc
          Tm.subst (fun y ↦ single a (.succ y)) (σ x) = Tm.subst Sub.id (σ x) := by
            apply Tm.subst_congr
            intro C y
            rfl
          _ = σ x := Tm.subst_id (σ x)

end Sub

namespace Tm

/-- **Substitution by an extended substitution, via lifting.** Let $\sigma$ be a substitution
from $\Gamma$ to $\Delta$, $b$ a term of type $B$ in $A :: \Gamma$, and $a$ a term of type $A$ in
$\Delta$. Applying to $b$ the extension of $\sigma$ by $a$ gives the same term as applying the
lift of $\sigma$ to $b$ and then instantiating the newest variable of the result by $a$. -/
theorem subst_cons {Base : Type u} {A B : Ty Base} {Γ Δ : List (Ty Base)} (σ : Sub Γ Δ)
    (body : Tm (A :: Γ) B) (a : Tm Δ A) :
    subst (Sub.cons a σ) body = instantiate (subst (Sub.lift σ) body) a :=
  by
    rw [instantiate, subst_subst]
    apply subst_congr
    intro C x
    exact (Sub.lift_single_apply σ a x).symm

end Tm

end Cslib.Languages.LambdaCalculus.StlcExtended
