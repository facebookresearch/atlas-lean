/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.SystemF.FullReduction

/-!
# Term substitution laws and stability of full reduction

Identity, composition and commutation laws for the renaming and substitution
operations on the scoped terms of pure System F, for both sorts of variable,
and the laws for discharging a term or type binder after a substitution. Full
reduction is stable under term renaming, term substitution and type
substitution: a step between two terms is also a step between their images.

## Main statements

* `Tm.subst_comp`, `Tm.tySubst_comp`, `Tm.tySubst_subst`: composition and
  commutation of the two substitutions.
* `Tm.subst_instantiate`, `Tm.tySubst_instantiate`: substitution commutes with
  discharging a term binder.
* `Tm.instantiate_subst_liftSub`, `Tm.tyInstantiate_subst_liftSub`: discharging
  the binder of a substituted body.
* `FullStep.rename`, `FullStep.subst`, `FullStep.tySubst`: stability of full
  reduction.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.SystemF

namespace Tm

/-- The fresh variable is fixed by a lifted term substitution. -/
@[simp] private theorem liftSub_zero' {n m k : Nat} (σ : Fin m → Tm n k) :
    Tm.liftSub σ 0 = .var 0 := rfl

/-- Old term-substitution images are weakened under a binder. -/
@[simp] private theorem liftSub_succ' {n m k : Nat} (σ : Fin m → Tm n k) (i : Fin m) :
    Tm.liftSub σ i.succ = (σ i).rename Fin.succ := rfl

/-- Lifting the variable substitution gives the variable substitution. -/
private theorem liftSub_var' {n m : Nat} : Tm.liftSub (Tm.var : Fin m → Tm n m) = Tm.var := by
  funext i
  cases i using Fin.cases <;> rfl

/-- Lifted type substitutions compose. -/
private theorem liftSub_subst_liftSub {n k l : Nat} (σ : Fin n → Ty k) (τ : Fin k → Ty l) :
    (fun i => (Ty.liftSub σ i).subst (Ty.liftSub τ)) = Ty.liftSub fun i => (σ i).subst τ := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact Ty.subst_lift_rename τ (σ i)

/-! ### Identities -/

/-- **Renaming by the identity.** Renaming term variables by the identity does
not change a term. -/
theorem rename_id {n m : Nat} (t : Tm n m) : t.rename id = t := by
  induction t with
  | var i => rfl
  | lam A b ih => simp only [rename, liftRen_id, ih]
  | app f a ihf iha => simp only [rename, ihf, iha]
  | tabs b ih => simp only [rename, ih]
  | tapp f A ih => simp only [rename, ih]

/-- **Type substitution by the variables.** Substituting each type variable by
itself does not change a term. -/
theorem tySubst_id {n m : Nat} (t : Tm n m) : t.tySubst Ty.var = t := by
  induction t with
  | var i => rfl
  | lam A b ih => simp only [tySubst, Ty.subst_id, ih]
  | app f a ihf iha => simp only [tySubst, ihf, iha]
  | tabs b ih => simp only [tySubst, Ty.liftSub_var, ih]
  | tapp f A ih => simp only [tySubst, Ty.subst_id, ih]

/-- **Term substitution by the variables.** Substituting each term variable by
itself does not change a term. -/
theorem subst_var {n m : Nat} (t : Tm n m) : t.subst Tm.var = t := by
  induction t with
  | var i => rfl
  | lam A b ih => simp only [subst, liftSub_var', ih]
  | app f a ihf iha => simp only [subst, ihf, iha]
  | tabs b ih => exact congrArg Tm.tabs ih
  | tapp f A ih => simp only [subst, ih]

/-! ### Composition and commutation -/

/-- **Renamings compose.** Two term renamings fuse into their composition. -/
theorem rename_comp {n m k l : Nat} (ρ : Fin m → Fin k) (η : Fin k → Fin l)
    (t : Tm n m) : (t.rename ρ).rename η = t.rename (η ∘ ρ) := by
  induction t generalizing k l with
  | var i => rfl
  | lam A b ih => simp only [rename, ih, liftRen_comp]
  | app f a ihf iha => simp only [rename, ihf, iha]
  | tabs b ih => simp only [rename, ih]
  | tapp f A ih => simp only [rename, ih]

/-- **Type substitutions compose.** Two type substitutions fuse by substituting
into each image. -/
theorem tySubst_comp {n k l m : Nat} (σ : Fin n → Ty k) (τ : Fin k → Ty l)
    (t : Tm n m) : (t.tySubst σ).tySubst τ = t.tySubst fun i => (σ i).subst τ := by
  induction t generalizing k l with
  | var i => rfl
  | lam A b ih => simp only [tySubst, Ty.subst_comp, ih]
  | app f a ihf iha => simp only [tySubst, ihf, iha]
  | tabs b ih => simp only [tySubst, ih, liftSub_subst_liftSub]
  | tapp f A ih => simp only [tySubst, ih, Ty.subst_comp]

/-- **Renaming commutes with type substitution.** Term renaming and type
substitution act on different sorts of variable. -/
theorem rename_tySubst {n k m m' : Nat} (θ : Fin n → Ty k) (ρ : Fin m → Fin m')
    (t : Tm n m) : (t.tySubst θ).rename ρ = (t.rename ρ).tySubst θ := by
  induction t generalizing k m' with
  | var i => rfl
  | lam A b ih => simp only [tySubst, rename, ih]
  | app f a ihf iha => simp only [tySubst, rename, ihf, iha]
  | tabs b ih => simp only [tySubst, rename, ih]
  | tapp f A ih => simp only [tySubst, rename, ih]

/-- **Substitution after renaming.** Substituting after a renaming composes the
two environments. -/
theorem subst_rename {n m k l : Nat} (ρ : Fin m → Fin k) (σ : Fin k → Tm n l)
    (t : Tm n m) : (t.rename ρ).subst σ = t.subst (σ ∘ ρ) := by
  induction t generalizing k l with
  | var i => rfl
  | lam A b ih =>
    simp only [rename, subst, ih]
    congr 2
    funext i
    cases i using Fin.cases <;> rfl
  | app f a ihf iha => simp only [rename, subst, ihf, iha]
  | tabs b ih => simp only [rename, subst, ih]; rfl
  | tapp f A ih => simp only [rename, subst, ih]

/-- **Renaming after substitution.** Renaming after a substitution renames each
substituted image. -/
theorem rename_subst {n m k l : Nat} (σ : Fin m → Tm n k) (ρ : Fin k → Fin l)
    (t : Tm n m) : (t.subst σ).rename ρ = t.subst fun i => (σ i).rename ρ := by
  induction t generalizing k l with
  | var i => rfl
  | lam A b ih =>
    simp only [subst, rename, ih]
    congr 2
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp only [liftSub_succ', rename_comp]; rfl
  | app f a ihf iha => simp only [subst, rename, ihf, iha]
  | tabs b ih =>
    simp only [subst, rename, ih]
    congr 2
    funext i
    exact rename_tySubst _ ρ (σ i)
  | tapp f A ih => simp only [subst, rename, ih]

/-- Weakening a term's type variables commutes with a lifted type substitution. -/
private theorem tySubst_liftSub_tyRename {n k m : Nat} (θ : Fin n → Ty k) (s : Tm n m) :
    (s.tyRename Fin.succ).tySubst (Ty.liftSub θ) = (s.tySubst θ).tyRename Fin.succ := by
  unfold tyRename
  rw [tySubst_comp, tySubst_comp]
  congr 1
  funext i
  simp only [Ty.subst, Ty.liftSub_succ, Ty.subst_var_rename]

/-- Type substitution distributes over a term substitution (used before `tySubst_subst`). -/
private theorem tySubst_subst_aux {n k m l : Nat} (θ : Fin n → Ty k) (σ : Fin m → Tm n l)
    (t : Tm n m) :
    (t.subst σ).tySubst θ = (t.tySubst θ).subst fun i => (σ i).tySubst θ := by
  induction t generalizing k l with
  | var i => rfl
  | lam A b ih =>
    simp only [subst, tySubst, ih]
    congr 2
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact (rename_tySubst θ Fin.succ (σ i)).symm
  | app f a ihf iha => simp only [subst, tySubst, ihf, iha]
  | tabs b ih =>
    simp only [subst, tySubst, ih]
    congr 2
    funext i
    exact tySubst_liftSub_tyRename θ (σ i)
  | tapp f A ih => simp only [subst, tySubst, ih]

/-- **Term substitutions compose.** Two term substitutions fuse by substituting
into each image. -/
theorem subst_comp {n m k l : Nat} (σ : Fin m → Tm n k) (τ : Fin k → Tm n l)
    (t : Tm n m) : (t.subst σ).subst τ = t.subst fun i => (σ i).subst τ := by
  induction t generalizing k l with
  | var i => rfl
  | lam A b ih =>
    simp only [subst, ih]
    congr 2
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp only [liftSub_succ']; rw [subst_rename, rename_subst]; rfl
  | app f a ihf iha => simp only [subst, ihf, iha]
  | tabs b ih =>
    simp only [subst, ih]
    congr 2
    funext i
    exact (tySubst_subst_aux (fun j => Ty.var j.succ) τ (σ i)).symm
  | tapp f A ih => simp only [subst, ih]

/-- **Type substitution after term substitution.** Type substitution
distributes over a term substitution, acting on the term and on each image. -/
theorem tySubst_subst {n k m l : Nat} (θ : Fin n → Ty k) (σ : Fin m → Tm n l)
    (t : Tm n m) :
    (t.subst σ).tySubst θ = (t.tySubst θ).subst fun i => (σ i).tySubst θ := by
  exact tySubst_subst_aux θ σ t

/-! ### Discharging binders -/

/-- **Renaming commutes with term instantiation.** Renaming an instance renames
the body under the lifted renaming and renames the argument. -/
theorem rename_instantiate {n m k : Nat} (ρ : Fin m → Fin k) (b : Tm n (m + 1))
    (a : Tm n m) :
    (b.instantiate a).rename ρ = (b.rename (liftRen ρ)).instantiate (a.rename ρ) := by
  unfold instantiate
  rw [rename_subst, subst_rename]
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

/-- **Term substitution commutes with term instantiation.** Substituting into
an instance substitutes into the body under the lifted substitution and into
the argument. -/
theorem subst_instantiate {n m k : Nat} (σ : Fin m → Tm n k) (b : Tm n (m + 1))
    (a : Tm n m) :
    (b.instantiate a).subst σ = (b.subst (Tm.liftSub σ)).instantiate (a.subst σ) := by
  unfold instantiate
  rw [subst_comp, subst_comp]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [Fin.cases_succ, subst, liftSub_succ']
    rw [subst_rename]
    exact (subst_var (σ i)).symm

/-- **Type substitution commutes with term instantiation.** -/
theorem tySubst_instantiate {n k m : Nat} (θ : Fin n → Ty k) (b : Tm n (m + 1))
    (a : Tm n m) :
    (b.instantiate a).tySubst θ = (b.tySubst θ).instantiate (a.tySubst θ) := by
  unfold instantiate
  rw [tySubst_subst]
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

/-- **Instantiating a substituted body.** Discharging the binder of a body
substituted under the lifted substitution extends the substitution by the
argument. -/
theorem instantiate_subst_liftSub {n m k : Nat} (σ : Fin m → Tm n k)
    (b : Tm n (m + 1)) (u : Tm n k) :
    (b.subst (Tm.liftSub σ)).instantiate u = b.subst (Fin.cases u σ) := by
  unfold instantiate
  rw [subst_comp]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [liftSub_succ', Fin.cases_succ]
    rw [subst_rename]
    exact subst_var (σ i)

/-- **Term substitution commutes with type instantiation.** Substituting into a
type instance substitutes the weakened images into the body. -/
theorem subst_tyInstantiate {n m k : Nat} (σ : Fin m → Tm n k) (b : Tm (n + 1) m)
    (A : Ty n) :
    (b.tySubst (Fin.cases A Ty.var)).subst σ =
      (b.subst fun i => (σ i).tyRename Fin.succ).tySubst (Fin.cases A Ty.var) := by
  rw [tySubst_subst]
  congr 1
  funext i
  unfold tyRename
  rw [tySubst_comp]
  exact (tySubst_id (σ i)).symm

/-- **Type substitution commutes with type instantiation.** -/
theorem tySubst_tyInstantiate {n k m : Nat} (θ : Fin n → Ty k) (b : Tm (n + 1) m)
    (A : Ty n) :
    (b.tySubst (Fin.cases A Ty.var)).tySubst θ =
      (b.tySubst (Ty.liftSub θ)).tySubst (Fin.cases (A.subst θ) Ty.var) := by
  rw [tySubst_comp, tySubst_comp]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact (Ty.instantiate_rename (θ i) (A.subst θ)).symm

/-- **Type-instantiating a substituted body.** Discharging the type binder of a
body substituted under the lifted type substitution and the weakened term
substitution extends the type substitution by the type argument. -/
theorem tyInstantiate_subst_liftSub {n k m j : Nat} (θ : Fin n → Ty k)
    (σ : Fin m → Tm k j) (b : Tm (n + 1) m) (V : Ty k) :
    ((b.tySubst (Ty.liftSub θ)).subst fun i => (σ i).tyRename Fin.succ).tySubst
        (Fin.cases V Ty.var) =
      (b.tySubst (Fin.cases V θ)).subst σ := by
  rw [tySubst_subst, tySubst_comp]
  congr 1
  · funext i
    unfold tyRename
    rw [tySubst_comp]
    exact tySubst_id (σ i)
  · congr 1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Ty.instantiate_rename (θ i) V

end Tm

namespace FullStep

/-- **Full reduction is stable under term renaming.** -/
theorem rename {n m k : Nat} {t t' : Tm n m} (h : FullStep t t') (ρ : Fin m → Fin k) :
    FullStep (t.rename ρ) (t'.rename ρ) := by
  induction h generalizing k with
  | beta => simp only [Tm.rename]; rw [Tm.rename_instantiate]; exact .beta
  | tyBeta => simp only [Tm.rename]; rw [Tm.rename_tySubst]; exact .tyBeta
  | lam _ ih => exact .lam (ih _)
  | appFun _ ih => exact .appFun (ih _)
  | appArg _ ih => exact .appArg (ih _)
  | tabs _ ih => exact .tabs (ih _)
  | tappFun _ ih => exact .tappFun (ih _)

/-- **Full reduction is stable under type substitution.** -/
theorem tySubst {n k m : Nat} {t t' : Tm n m} (h : FullStep t t') (θ : Fin n → Ty k) :
    FullStep (t.tySubst θ) (t'.tySubst θ) := by
  induction h generalizing k with
  | beta => simp only [Tm.tySubst]; rw [Tm.tySubst_instantiate]; exact .beta
  | tyBeta => simp only [Tm.tySubst]; rw [Tm.tySubst_tyInstantiate]; exact .tyBeta
  | lam _ ih => exact .lam (ih _)
  | appFun _ ih => exact .appFun (ih _)
  | appArg _ ih => exact .appArg (ih _)
  | tabs _ ih => exact .tabs (ih _)
  | tappFun _ ih => exact .tappFun (ih _)

/-- **Full reduction is stable under term substitution.** -/
theorem subst {n m k : Nat} {t t' : Tm n m} (h : FullStep t t') (σ : Fin m → Tm n k) :
    FullStep (t.subst σ) (t'.subst σ) := by
  induction h generalizing k with
  | beta => simp only [Tm.subst]; rw [Tm.subst_instantiate]; exact .beta
  | tyBeta => simp only [Tm.subst]; rw [Tm.subst_tyInstantiate]; exact .tyBeta
  | lam _ ih => exact .lam (ih _)
  | appFun _ ih => exact .appFun (ih _)
  | appArg _ ih => exact .appArg (ih _)
  | tabs _ ih => exact .tabs (ih _)
  | tappFun _ ih => exact .tappFun (ih _)

end FullStep

end Cslib.Languages.LambdaCalculus.SystemF
