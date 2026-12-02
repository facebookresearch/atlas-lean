/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.HindleyMilner.PrincipalSchemes
public import CSLibExt.Languages.LambdaCalculus.HindleyMilner.Principality

@[expose] public section

/-!
# Tests for principal type schemes under an unchanged context

* T1: in the empty context, Algorithm W gives `λx. x` the type `α₀ → α₀`, and every
  substitution restores the empty context; the substitution sending `α₀` to `nat` gives the
  typing scheme `nat → nat`, which is not principal, because `∀α. α → α` is not a generic
  instance of it, while `∀α. α → α` itself is principal.
* T2: on `{f : α₀}` and `f (λz. z)`, Algorithm W succeeds at every counter above `α₀`, yet no
  substitution restores the context after any answer of W.
* T3: `λx. x g` has a type under the unchanged context `{g : α₀}`, yet Algorithm W fails on it at
  counter `0`, which is not above the free type variable `α₀`.
* T4: the closed term `(λx. x) (λx. x)` has a type and Algorithm W succeeds on it, yet the
  substitution W returns at counter `0` has no inverse on all type variables.
* T5: in the context `{f : α₀}`, the substitution `α₀ ↦ α₁` is restored by `α₁ ↦ α₀` but not by
  the identity, and applying the two in the other order does not fix `α₀`; restoring also
  succeeds when the substitution sends every other type variable to `nat`, so that it is not a
  renaming.
* T6: in the context `{g : α₀}`, the variable `g` has the scheme `α₀` but not the scheme
  `∀α. α`: a free type variable of the context is never generalized.
-/

set_option autoImplicit false

namespace CSLibExtTest.Languages.LambdaCalculus.HindleyMilner.PrincipalSchemes

open Cslib.Unification Cslib.Unification.Term Cslib.HindleyMilner

/-- Base types for the examples. -/
inductive Base where
  | nat
  deriving DecidableEq, Repr

/-- The expression `λx. x`. -/
def idE : Expr := .lam "x" (.var "x")

/-- The substitution sending every type variable to the base type `nat`. -/
def natR : Subst Base := fun _ => const .nat

/-- Algorithm W on `λx. x` in the empty context, at any counter. -/
private theorem W_nil_idE_at (n : ℕ) :
    W ([] : Ctx Base) idE n = some (Term.var, node (Term.var n) (Term.var n), n + 1) := by
  simp [idE, W, Ctx.lookup, Scheme.boundSup, toScheme, Scheme.inst, Scheme.eval]

/-- **T1, W's answer.** In the empty context, Algorithm W gives `λx. x` the identity
substitution and the type `α₀ → α₀`. -/
theorem W_nil_idE :
    W ([] : Ctx Base) idE 0 = some (Term.var, node (Term.var 0) (Term.var 0), 1) := by
  exact W_nil_idE_at 0

/-- The empty context has no free type variables. -/
private theorem ftv_nil : Ctx.ftv ([] : Ctx Base) = ∅ := rfl

/-- **T1, restoring.** Every substitution restores the empty context. -/
theorem restores_nil (s r : Subst Base) : Restores [] s r := fun x hx => by
  rw [ftv_nil] at hx
  exact absurd hx (Finset.notMem_empty x)

/-- `λx. x` has the type `t → t` in the empty context, for every monotype `t`. -/
private theorem hasType_idE (t : Ty Base) : HasType [] idE (node t t) := by
  refine HasType.lam ?_
  have h := HasType.var (Γ := [("x", toScheme t)]) (x := "x") (σ := toScheme t)
    (fun _ => Term.var 0) (by simp [Ctx.lookup])
  rwa [inst_toScheme] at h

/-- **T1, a typing scheme.** The restored type `nat → nat`, generalized in the empty context, is
a type scheme of `λx. x`. -/
theorem hasScheme_idE_natR :
    HasScheme [] idE (gen [] ((node (Term.var 0) (Term.var 0)).subst natR)) := by
  exact ⟨_, hasType_idE (const .nat), Scheme.MoreGeneral.refl _⟩

/-- The substitution `natR` sends `α₀ → α₀` to `nat → nat`. -/
private theorem subst_natR :
    (node (Term.var 0) (Term.var 0) : Ty Base).subst natR = node (const .nat) (const .nat) := rfl

/-- **T1, the generic-instance check.** `∀α. α → α` is not a generic instance of the scheme
`nat → nat`. -/
theorem not_moreGeneral_natR :
    ¬ (gen [] ((node (Term.var 0) (Term.var 0)).subst natR)).MoreGeneral
      (gen [] (node (Term.var 0) (Term.var 0))) := by
  rintro ⟨h, -⟩
  rw [subst_natR] at h
  obtain ⟨ts', e⟩ := h fun _ => Term.var 0
  simp [gen, toScheme, Scheme.inst, Scheme.eval, ftv_nil] at e

/-- **T1.** The context-restoring substitution `natR` does not give a principal type scheme of
`λx. x` in the empty context. -/
theorem not_isPrincipalScheme_natR :
    ¬ IsPrincipalScheme [] idE (gen [] ((node (Term.var 0) (Term.var 0)).subst natR)) := by
  intro h
  exact not_moreGeneral_natR (h.2 _ ⟨_, hasType_idE (Term.var 0), Scheme.MoreGeneral.refl _⟩)

/-- **T1, contrast.** W's type `α₀ → α₀`, generalized in the empty context, is a principal type
scheme of `λx. x`. -/
theorem isPrincipalScheme_idE :
    IsPrincipalScheme ([] : Ctx Base) idE (gen [] (node (Term.var 0) (Term.var 0))) := by
  refine ⟨⟨_, hasType_idE (Term.var 0), Scheme.MoreGeneral.refl _⟩, fun σ ⟨τ, hτ, hσ⟩ => ?_⟩
  obtain ⟨τ₁, τ₂, rfl, h⟩ := hasType_lam_iff.mp hτ
  obtain ⟨σ', ts, hx, e⟩ := hasType_var_iff.mp h
  simp only [Ctx.lookup, ite_true, Option.some.injEq] at hx
  rw [← hx, inst_toScheme] at e
  rw [e] at hσ
  refine Scheme.MoreGeneral.trans ⟨fun ts => ⟨fun _ => τ₁.subst fun x => ts x, ?_⟩, ?_⟩ hσ
  · rw [inst_gen, inst_gen]
    simp [ftv_nil]
  · simp [vars_gen, ftv_nil]

/-- The context `{f : α₀}`: the type of `f` is the free type variable `α₀`. -/
def ctxF : Ctx Base := [("f", toScheme (Term.var 0))]

/-- The expression `f (λz. z)`. -/
def eF : Expr := .app (.var "f") (.lam "z" (.var "z"))

/-- The only free type variable of `{f : α₀}` is `α₀`. -/
private theorem ftv_ctxF : ctxF.ftv = {0} := by
  simp [ctxF, Ctx.ftv, Ctx.visibleVars, Ctx.lookup, vars_toScheme, Term.vars]

/-- **T2, W succeeds.** Algorithm W succeeds on `{f : α₀}` and `f (λz. z)` at every counter
above `α₀`. -/
theorem W_ctxF_eF_isSome (n : ℕ) (hn : 0 < n) : (W ctxF eF n).isSome := by
  refine (W_isSome_iff fun z hz => ?_).mpr ⟨fun x => if x = 0 then
    node (node (Term.var 1) (Term.var 1)) (Term.var 2) else Term.var x, Term.var 2, ?_⟩
  · rw [ftv_ctxF, Finset.mem_singleton] at hz
    omega
  · refine HasType.app (τ₁ := node (Term.var 1) (Term.var 1)) ?_ ?_
    · have h := HasType.var (Γ := ctxF.subst fun x => if x = 0 then
        node (node (Term.var 1) (Term.var 1)) (Term.var 2) else Term.var x) (x := "f")
        (fun _ => Term.var 0) (by simp [ctxF, Ctx.subst, Ctx.lookup]; rfl)
      simpa [Scheme.inst, Scheme.substTy, toScheme, Scheme.eval] using h
    · refine HasType.lam ?_
      have h := HasType.var (Γ := ("z", toScheme (Term.var 1)) ::
        ctxF.subst fun x => if x = 0 then node (node (Term.var 1) (Term.var 1))
          (Term.var 2) else Term.var x) (x := "z") (σ := toScheme (Term.var 1))
        (fun _ => Term.var 0) (by simp [Ctx.lookup])
      rwa [inst_toScheme] at h

/-- **T2.** No substitution restores `{f : α₀}` after an answer of Algorithm W on
`f (λz. z)`, at any counter: every answer sends `α₀` to an arrow type. -/
theorem not_restores_ctxF_eF {n n' : ℕ} {s : Subst Base} {τ : Ty Base}
    (hW : W ctxF eF n = some (s, τ, n')) : ¬ ∃ r, Restores ctxF s r := by
  rintro ⟨r, hr⟩
  simp only [ctxF, toScheme, eF, W, Scheme.inst, Ctx.lookup, ↓reduceIte, Option.map_some,
    Scheme.eval, Scheme.boundSup, add_zero, Ctx.subst, Scheme.substTy, List.map_cons, subst_var,
    List.map_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Subst.var_comp] at hW
  obtain ⟨s₃, hu, h3⟩ := Option.bind_eq_some_iff.mp hW
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, -, -⟩ := h3
  have hs₃ := (isMGU_unify hu).1 _ (List.mem_singleton_self _)
  have h0 := hr 0 (by rw [ftv_ctxF]; exact Finset.mem_singleton_self 0)
  rw [show (Term.var 0 : Term Base).subst s₃ = s₃ 0 from rfl] at hs₃
  rw [hs₃] at h0
  simp only [Term.subst] at h0
  cases h0

/-- The context `{g : α₀}`. -/
def ctxG : Ctx Base := [("g", toScheme (Term.var 0))]

/-- The expression `λx. x g`. -/
def eXG : Expr := .lam "x" (.app (.var "x") (.var "g"))

/-- **T3, typability.** Under the unchanged context `{g : α₀}`, `λx. x g` has the type
`(α₀ → α₁) → α₁`. -/
theorem hasType_ctxG_eXG :
    HasType ctxG eXG (node (node (Term.var 0) (Term.var 1)) (Term.var 1)) := by
  refine HasType.lam (HasType.app (τ₁ := Term.var 0) ?_ ?_)
  · have h := HasType.var (Γ := ("x", toScheme (node (Term.var 0) (Term.var 1))) :: ctxG)
      (x := "x") (σ := toScheme (node (Term.var 0) (Term.var 1))) (fun _ => Term.var 0)
      (by simp [Ctx.lookup])
    rwa [inst_toScheme] at h
  · have h := HasType.var (Γ := ("x", toScheme (node (Term.var 0) (Term.var 1))) :: ctxG)
      (x := "g") (σ := toScheme (Term.var 0)) (fun _ => Term.var 0)
      (by simp [ctxG, Ctx.lookup])
    rwa [inst_toScheme] at h

/-- The occurs check: no substitution unifies `α₀` with `α₀ → α₁`. -/
private theorem occurs (s : Subst Base) :
    ¬ Unifies s [((Term.var 0 : Term Base), node (Term.var 0) (Term.var 1))] := by
  intro hs
  have h := hs _ (List.mem_singleton_self _)
  simp only [Term.subst] at h
  have := congrArg sizeOf h
  simp at this
  omega

/-- **T3.** At counter `0` Algorithm W fails on `{g : α₀}` and `λx. x g`: the fresh variable for
`x` is `α₀` itself, and unifying `α₀` with `α₀ → α₁` fails the occurs check. -/
theorem W_ctxG_eXG_zero : W ctxG eXG 0 = none := by
  have hu : unify [((Term.var 0 : Term Base), node (Term.var 0) (Term.var 1))] = none :=
    unify_eq_none_iff.mpr occurs
  simp [eXG, W, ctxG, Ctx.lookup, Ctx.subst, Scheme.boundSup, toScheme, Scheme.substTy,
    Scheme.inst, Scheme.eval, hu]

/-- **T4, typability.** The closed term `(λx. x) (λx. x)` has a type. -/
theorem hasType_idE_idE : ∃ τ, HasType ([] : Ctx Base) (.app idE idE) τ := by
  refine ⟨_, HasType.app (hasType_idE (node (Term.var 0) (Term.var 0))) ?_⟩
  exact hasType_idE (Term.var 0)

/-- **T4, W succeeds.** Algorithm W succeeds on `(λx. x) (λx. x)` in the empty context at
counter `0`. -/
example : (W ([] : Ctx Base) (.app idE idE) 0).isSome := by
  obtain ⟨τ, h⟩ := hasType_idE_idE
  refine (W_isSome_iff fun z hz => ?_).mpr ⟨Term.var, τ, ?_⟩
  · rw [ftv_nil] at hz
    exact absurd hz (Finset.notMem_empty z)
  · rwa [Ctx.subst_var]

/-- **T4.** The substitution that Algorithm W returns for `(λx. x) (λx. x)` at counter `0` sends
`α₀` to an arrow type, so no substitution undoes it on all type variables. -/
theorem no_global_inverse {s : Subst Base} {τ : Ty Base} {n' : ℕ}
    (hW : W ([] : Ctx Base) (.app idE idE) 0 = some (s, τ, n')) :
    ¬ ∃ r : Subst Base, ∀ x, (s x).subst r = Term.var x := by
  rintro ⟨r, hr⟩
  simp only [W, W_nil_idE_at, zero_add, Ctx.subst, List.map_nil, subst_var, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, subst_node, Nat.reduceAdd, Subst.var_comp] at hW
  obtain ⟨s₃, hu, h3⟩ := Option.bind_eq_some_iff.mp hW
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, -, -⟩ := h3
  have hs₃ := (isMGU_unify hu).1 _ (List.mem_singleton_self _)
  simp only [Term.subst] at hs₃
  have h0 := hr 0
  rw [(Term.node.inj hs₃).1] at h0
  simp only [Term.subst] at h0
  cases h0

/-- The substitution sending `α₀` to `α₁` and fixing every other type variable. -/
def sF : Subst Base := fun x => if x = 0 then Term.var 1 else Term.var x

/-- The substitution sending `α₁` to `α₀` and fixing every other type variable. -/
def rF : Subst Base := fun x => if x = 1 then Term.var 0 else Term.var x

/-- **T5.** In the context `{f : α₀}`, the substitution `rF` restores the context after `sF`. -/
theorem restores_ctxF_sF_rF : Restores ctxF sF rF := by
  intro x hx
  rw [ftv_ctxF, Finset.mem_singleton] at hx
  subst hx
  rfl

/-- **T5, the identity.** The identity substitution does not restore `{f : α₀}` after `sF`. -/
theorem not_restores_ctxF_sF_var : ¬ Restores ctxF sF Term.var := by
  intro h
  have h0 := h 0 (by rw [ftv_ctxF]; exact Finset.mem_singleton_self 0)
  simp [sF] at h0

/-- **T5, the other order.** Applying `rF` first and then `sF` does not fix the free type
variable `α₀` of `{f : α₀}`. -/
theorem not_restores_ctxF_rF_sF : ¬ ∀ x ∈ ctxF.ftv, (rF x).subst sF = Term.var x := by
  intro h
  have h0 := h 0 (by rw [ftv_ctxF]; exact Finset.mem_singleton_self 0)
  simp [rF, sF] at h0

/-- The substitution sending `α₀` to `α₁` and every other type variable to `nat`. -/
def sFnat : Subst Base := fun x => if x = 0 then Term.var 1 else const .nat

/-- **T5, a substitution that is not a renaming.** `rF` restores `{f : α₀}` after `sFnat`,
which sends every type variable other than `α₀` to `nat`. -/
theorem restores_ctxF_sFnat_rF : Restores ctxF sFnat rF := by
  intro x hx
  rw [ftv_ctxF, Finset.mem_singleton] at hx
  subst hx
  rfl

/-- **T5, a substitution that is not a renaming, the identity.** The identity substitution does
not restore `{f : α₀}` after `sFnat`. -/
theorem not_restores_ctxF_sFnat_var : ¬ Restores ctxF sFnat Term.var := by
  intro h
  have h0 := h 0 (by rw [ftv_ctxF]; exact Finset.mem_singleton_self 0)
  simp [sFnat] at h0

/-- The only free type variable of `{g : α₀}` is `α₀`. -/
private theorem ftv_ctxG : ctxG.ftv = {0} := by
  simp [ctxG, Ctx.ftv, Ctx.visibleVars, Ctx.lookup, vars_toScheme, Term.vars]

/-- `g` has the type `α₀` in the context `{g : α₀}`. -/
private theorem hasType_ctxG_g : HasType ctxG (.var "g") (Term.var 0) := by
  have h := HasType.var (Γ := ctxG) (x := "g") (σ := toScheme (Term.var 0)) (fun _ => Term.var 0)
    (by simp [ctxG, Ctx.lookup])
  rwa [inst_toScheme] at h

/-- **T6.** In the context `{g : α₀}`, the variable `g` has the scheme `α₀`: the free type
variable `α₀` of the context stays free in the generalization of its type. -/
theorem hasScheme_ctxG_g : HasScheme ctxG (.var "g") (toScheme (Term.var 0)) := by
  refine ⟨Term.var 0, hasType_ctxG_g, fun ts => ⟨ts, ?_⟩, ?_⟩
  · rw [inst_gen, inst_toScheme]
    simp [ftv_ctxG]
  · rw [vars_gen, vars_toScheme]
    exact Finset.filter_subset _ _

/-- **T6, no generalization.** In the context `{g : α₀}`, the variable `g` does not have the
scheme `∀α. α`, since `α₀` is free in the context. -/
theorem not_hasScheme_ctxG_g_gen : ¬ HasScheme ctxG (.var "g") (gen [] (Term.var 0)) := by
  rintro ⟨τ, hτ, -, hvars⟩
  obtain ⟨σ, ts, hx, rfl⟩ := hasType_var_iff.mp hτ
  simp only [ctxG, Ctx.lookup, ite_true, Option.some.injEq] at hx
  subst hx
  rw [inst_toScheme, vars_gen, vars_gen, ftv_ctxG, ftv_nil] at hvars
  simp [Term.vars] at hvars

end CSLibExtTest.Languages.LambdaCalculus.HindleyMilner.PrincipalSchemes
