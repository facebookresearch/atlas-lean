/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.FOmega.Terms
import CSLibExt.Languages.LambdaCalculus.FOmega.Binding

/-! # Binding laws for scoped Fω terms

The term analogue of the binding laws for kinded type operators: renaming and substitution of
term variables, and substitution of kinded type variables in the annotations and type arguments of
a term, compose, have identities, cancel against weakening, and commute with one another. The
composition law for lifted type substitutions, which these laws and the Church encodings use, is
stated first.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.FOmega.Ty

/-- **Lifting commutes with composition.** Substituting by the lifted `σ` and then by the lifted
`τ` agrees, at every kinded variable beneath one new binder, with the lifted composite of `σ` and
`τ`. -/
theorem liftSub_comp {Δ Ε Ζ : List Kind} {μ : Kind} (σ : Ty.Sub Δ Ε) (τ : Ty.Sub Ε Ζ) :
    ∀ {ν} (x : KVar (μ :: Δ) ν),
      (Ty.liftSub σ x).subst (Ty.liftSub τ) = Ty.liftSub (fun {_} y => (σ y).subst τ) x := by
  intro ν x
  cases x with
  | zero => rfl
  | succ y => exact Ty.subst_lift_rename τ (σ y)

end Cslib.Languages.LambdaCalculus.FOmega.Ty

namespace Cslib.Languages.LambdaCalculus.FOmega.Tm

/-- **Type substitution is extensional.** Type substitutions that agree on every kinded variable
act alike on every term. -/
theorem tySubst_congr {Δ Ε : List Kind} {m : Nat} {σ τ : Ty.Sub Δ Ε}
    (h : ∀ {ν} (x : KVar Δ ν), σ x = τ x) (t : Tm Δ m) :
    t.tySubst σ = t.tySubst τ := by
  have e : @σ = @τ := by
    funext ν x
    exact h x
  subst e
  rfl

/-- **Type substitutions compose.** Substituting `σ` and then `τ` for the kinded variables of a
term substitutes their composite. -/
theorem tySubst_tySubst {Δ Ε Ζ : List Kind} {m : Nat} (σ : Ty.Sub Δ Ε)
    (τ : Ty.Sub Ε Ζ) (t : Tm Δ m) :
    (t.tySubst σ).tySubst τ = t.tySubst (fun {_} x => (σ x).subst τ) := by
  induction t generalizing Ε Ζ with
  | var => rfl
  | lam A b ih => simp only [Tm.tySubst, Ty.subst_subst, ih]
  | app f a ihf iha => simp only [Tm.tySubst, ihf, iha]
  | tabs b ih =>
    simp only [Tm.tySubst, ih]
    exact congrArg Tm.tabs (tySubst_congr (Ty.liftSub_comp σ τ) b)
  | tapp f A ih => simp only [Tm.tySubst, Ty.subst_subst, ih]

/-- **The identity type substitution.** Substituting each kinded variable by itself fixes every
term. -/
@[simp] theorem tySubst_id {Δ : List Kind} {m : Nat} (t : Tm Δ m) :
    t.tySubst Ty.var = t := by
  induction t with
  | var => rfl
  | lam A b ih => simp only [Tm.tySubst, Ty.subst_id, ih]
  | app f a ihf iha => simp only [Tm.tySubst, ihf, iha]
  | tabs b ih =>
    simp only [Tm.tySubst]
    rw [tySubst_congr (τ := Ty.var) (fun x => by cases x <;> rfl), ih]
  | tapp f A ih => simp only [Tm.tySubst, Ty.subst_id, ih]

/-- **Type instantiation cancels weakening by a type binder.** Instantiating the fresh type
variable of a term weakened by a type binder gives the term back. -/
theorem tyRename_succ_tySubst_single {Δ : List Kind} {m : Nat} {κ : Kind}
    (t : Tm Δ m) (A : Ty Δ κ) :
    (t.tyRename KVar.succ).tySubst (Ty.single A) = t := by
  rw [Tm.tyRename, tySubst_tySubst]
  exact (tySubst_congr (fun _ => rfl) t).trans (tySubst_id t)

/-- **Weakening by a type binder commutes with type substitution.** Weakening by a type binder
and then substituting under the lifted substitution is substituting and then weakening. -/
theorem tyRename_succ_tySubst_liftSub {Δ Ε : List Kind} {m : Nat} {μ : Kind}
    (σ : Ty.Sub Δ Ε) (t : Tm Δ m) :
    (t.tyRename (KVar.succ (μ := μ))).tySubst (Ty.liftSub σ) =
      (t.tySubst σ).tyRename KVar.succ := by
  rw [Tm.tyRename, Tm.tyRename, tySubst_tySubst, tySubst_tySubst]
  exact tySubst_congr (fun x => (Ty.subst_var_rename KVar.succ (σ x)).symm) t

/-- **Type substitution commutes with term renaming.** Renaming term variables and substituting
kinded variables can be done in either order. -/
theorem tySubst_rename {Δ Ε : List Kind} {m k : Nat} (σ : Ty.Sub Δ Ε)
    (ρ : Fin m → Fin k) (t : Tm Δ m) :
    (t.rename ρ).tySubst σ = (t.tySubst σ).rename ρ := by
  induction t generalizing Ε k with
  | var => rfl
  | lam A b ih => simp only [Tm.rename, Tm.tySubst, ih]
  | app f a ihf iha => simp only [Tm.rename, Tm.tySubst, ihf, iha]
  | tabs b ih => simp only [Tm.rename, Tm.tySubst, ih]
  | tapp f A ih => simp only [Tm.rename, Tm.tySubst, ih]

/-- **Term renamings compose.** Renaming by `ρ` and then by `τ` renames by their composite. -/
theorem rename_rename {Δ : List Kind} {m k l : Nat} (ρ : Fin m → Fin k)
    (τ : Fin k → Fin l) (t : Tm Δ m) :
    (t.rename ρ).rename τ = t.rename (fun i => τ (ρ i)) := by
  induction t generalizing k l with
  | var => rfl
  | lam A b ih =>
    simp only [Tm.rename, ih]
    congr 2
    funext i
    cases i using Fin.cases <;> rfl
  | app f a ihf iha => simp only [Tm.rename, ihf, iha]
  | tabs b ih => simp only [Tm.rename, ih]
  | tapp f A ih => simp only [Tm.rename, ih]

/-- **Term substitution after renaming.** Substituting after renaming term variables substitutes
the precomposed images. -/
theorem subst_rename {Δ : List Kind} {m k l : Nat} (ρ : Fin m → Fin k)
    (σ : Fin k → Tm Δ l) (t : Tm Δ m) :
    (t.rename ρ).subst σ = t.subst (fun i => σ (ρ i)) := by
  induction t generalizing k l with
  | var => rfl
  | lam A b ih =>
    simp only [Tm.rename, Tm.subst, ih]
    congr 2
    funext i
    cases i using Fin.cases <;> rfl
  | app f a ihf iha => simp only [Tm.rename, Tm.subst, ihf, iha]
  | tabs b ih => simp only [Tm.rename, Tm.subst, ih]
  | tapp f A ih => simp only [Tm.rename, Tm.subst, ih]

/-- **Term renaming after substitution.** Renaming after a term substitution renames each
substituted term. -/
theorem rename_subst {Δ : List Kind} {m k l : Nat} (σ : Fin m → Tm Δ k)
    (ρ : Fin k → Fin l) (t : Tm Δ m) :
    (t.subst σ).rename ρ = t.subst (fun i => (σ i).rename ρ) := by
  induction t generalizing k l with
  | var => rfl
  | lam A b ih =>
    simp only [Tm.subst, Tm.rename, ih]
    congr 2
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [Tm.liftSub, Fin.cases_succ, rename_rename]
      rfl
  | app f a ihf iha => simp only [Tm.subst, Tm.rename, ihf, iha]
  | tabs b ih =>
    simp only [Tm.subst, Tm.rename, ih]
    congr 2
    funext i
    exact (tySubst_rename _ ρ (σ i)).symm
  | tapp f A ih => simp only [Tm.subst, Tm.rename, ih]

/-- **Type substitution distributes over term substitution.** Substituting kinded variables after
a term substitution substitutes them in the term and in each substituted term. -/
theorem tySubst_subst {Δ Ε : List Kind} {m k : Nat} (σ : Fin m → Tm Δ k)
    (θ : Ty.Sub Δ Ε) (t : Tm Δ m) :
    (t.subst σ).tySubst θ = (t.tySubst θ).subst (fun i => (σ i).tySubst θ) := by
  induction t generalizing Ε k with
  | var => rfl
  | lam A b ih =>
    simp only [Tm.subst, Tm.tySubst, ih]
    congr 2
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp only [Tm.liftSub, Fin.cases_succ, tySubst_rename]
  | app f a ihf iha => simp only [Tm.subst, Tm.tySubst, ihf, iha]
  | tabs b ih =>
    simp only [Tm.subst, Tm.tySubst, ih]
    congr 2
    funext i
    exact tyRename_succ_tySubst_liftSub θ (σ i)
  | tapp f A ih => simp only [Tm.subst, Tm.tySubst, ih]

/-- **Term substitutions compose.** Substituting `σ` and then `τ` for the term variables of a term
substitutes their composite. -/
theorem subst_subst {Δ : List Kind} {m k l : Nat} (σ : Fin m → Tm Δ k)
    (τ : Fin k → Tm Δ l) (t : Tm Δ m) :
    (t.subst σ).subst τ = t.subst (fun i => (σ i).subst τ) := by
  induction t generalizing k l with
  | var => rfl
  | lam A b ih =>
    simp only [Tm.subst, ih]
    congr 2
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [Tm.liftSub, Fin.cases_succ, subst_rename, rename_subst]
  | app f a ihf iha => simp only [Tm.subst, ihf, iha]
  | tabs b ih =>
    simp only [Tm.subst, ih]
    congr 2
    funext i
    simp only [Tm.tyRename]
    exact (tySubst_subst τ _ (σ i)).symm
  | tapp f A ih => simp only [Tm.subst, ih]

/-- **The identity term substitution.** Substituting each term variable by itself fixes every
term. -/
@[simp] theorem subst_id {Δ : List Kind} {m : Nat} (t : Tm Δ m) :
    t.subst Tm.var = t := by
  induction t with
  | var => rfl
  | lam A b ih =>
    simp only [Tm.subst]
    refine congrArg (Tm.lam A)
      ((congrArg (fun σ => Tm.subst σ b) (funext fun i => ?_)).trans ih)
    cases i using Fin.cases <;> rfl
  | app f a ihf iha => simp only [Tm.subst, ihf, iha]
  | tabs b ih =>
    simp only [Tm.subst]
    exact congrArg Tm.tabs ((congrArg (fun σ => Tm.subst σ b) (funext fun _ => rfl)).trans ih)
  | tapp f A ih => simp only [Tm.subst, ih]

/-- **Term instantiation cancels term weakening.** Instantiating the newest term binder of a term
weakened by one term binder gives the term back. -/
@[simp] theorem instantiate_rename_succ {Δ : List Kind} {m : Nat} (t a : Tm Δ m) :
    (t.rename Fin.succ).instantiate a = t := by
  rw [Tm.instantiate, subst_rename]
  exact (congrArg (fun σ => Tm.subst σ t) (funext fun _ => rfl)).trans (subst_id t)

end Cslib.Languages.LambdaCalculus.FOmega.Tm
