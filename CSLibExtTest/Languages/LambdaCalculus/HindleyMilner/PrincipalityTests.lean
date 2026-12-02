/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.HindleyMilner.Principality

@[expose] public section

/-!
# Tests for instance-relative typability and principality

* T1: in the open context `{f : α₀}`, an instance types `f (λz. z)`, so W succeeds on it at
  every counter above `α₀`.
* T2: under the unchanged context `{f : α₀}`, the variable `f` has no arrow type, so
  `f (λz. z)` has no type at all.
* T3: principality on the same example: the instance of T1 factors through the answer of W.
* T4: W fails on `λx. x x` in the open context `{f : α₀}`.
* T5: the freshness hypothesis cannot be dropped: at counter `0` the fresh variable for `x`
  collides with the free type variable of `{g : α₀}`, so W fails on `λx. g x`, although an
  instance of the context types it; at counter `1` W succeeds.
-/

set_option autoImplicit false

namespace CSLibExtTest.Languages.LambdaCalculus.HindleyMilner.Principality

open Cslib.Unification Cslib.Unification.Term Cslib.HindleyMilner

/-- Base types for the examples. -/
inductive Base where
  | int
  deriving DecidableEq, Repr

/-- The context `{f : α₀}`: the type of `f` is the free type variable `α₀`. -/
def ctxF : Ctx Base := [("f", toScheme (Term.var 0))]

/-- The expression `f (λz. z)`. -/
def eF : Expr := .app (.var "f") (.lam "z" (.var "z"))

/-- The instance of `{f : α₀}` sending `α₀` to `(α₁ → α₁) → α₂`. -/
def uF : Subst Base := fun x => if x = 0 then node (node (Term.var 1) (Term.var 1)) (Term.var 2)
  else Term.var x

/-- The only free type variable of `{f : α₀}` is `α₀`. -/
private theorem ftv_ctxF : ctxF.ftv = {0} := by
  simp [ctxF, Ctx.ftv, Ctx.visibleVars, Ctx.lookup, vars_toScheme, Term.vars]

/-- **T1, instance.** The instance `uF` of `{f : α₀}` types `f (λz. z)` with `α₂`. -/
theorem hasType_uF : HasType (ctxF.subst uF) eF (Term.var 2) := by
  refine HasType.app (τ₁ := node (Term.var 1) (Term.var 1)) ?_ ?_
  · have h := HasType.var (Γ := ctxF.subst uF) (x := "f") (fun _ => Term.var 0)
      (by simp [ctxF, Ctx.subst, Ctx.lookup]; rfl)
    simpa [Scheme.inst, Scheme.substTy, toScheme, Scheme.eval, uF] using h
  · refine HasType.lam ?_
    have h := HasType.var (Γ := ("z", toScheme (Term.var 1)) :: ctxF.subst uF) (x := "z")
      (σ := toScheme (Term.var 1)) (fun _ => Term.var 0) (by simp [Ctx.lookup])
    rwa [inst_toScheme] at h

/-- **T1.** W succeeds on `{f : α₀}` and `f (λz. z)` at every counter above `α₀`. -/
example (n : ℕ) (hn : 0 < n) : (W ctxF eF n).isSome := by
  refine (W_isSome_iff fun z hz => ?_).mpr ⟨_, _, hasType_uF⟩
  rw [ftv_ctxF, Finset.mem_singleton] at hz
  omega

/-- **T2, arrow types.** Under the unchanged context `{f : α₀}`, the variable `f` has no arrow
type: instantiating the monotype scheme `α₀` leaves `α₀` fixed (`inst_toScheme`). -/
theorem not_hasType_ctxF_f_arrow (τ₁ τ₂ : Ty Base) :
    ¬ HasType ctxF (.var "f") (node τ₁ τ₂) := by
  intro h
  obtain ⟨σ, ts, hx, hτ⟩ := hasType_var_iff.mp h
  simp only [ctxF, Ctx.lookup, ite_true, Option.some.injEq] at hx
  subst hx
  rw [inst_toScheme] at hτ
  cases hτ

/-- **T2.** Under the unchanged context `{f : α₀}`, the expression `f (λz. z)` has no type. -/
theorem not_hasType_ctxF_eF (τ : Ty Base) : ¬ HasType ctxF eF τ := by
  intro h
  obtain ⟨τ₁, h₁, -⟩ := hasType_app_iff.mp h
  exact not_hasType_ctxF_f_arrow τ₁ τ h₁

/-- **T3.** Whenever W succeeds on `{f : α₀}` and `f (λz. z)` above `α₀`, the instance `uF`
factors through its answer at `α₀`, and the type `α₂` of T1 is an instance of its type. -/
example {n n' : ℕ} {s : Subst Base} {τ : Ty Base} (hn : 0 < n)
    (hW : W ctxF eF n = some (s, τ, n')) :
    ∃ r : Subst Base, uF 0 = (s 0).subst r ∧ Term.var 2 = τ.subst r := by
  have hΓ : ∀ z ∈ ctxF.ftv, z < n := fun z hz => by
    rw [ftv_ctxF, Finset.mem_singleton] at hz
    omega
  obtain ⟨r, hr, hτ⟩ := (W_principal hΓ hW).2 uF _ hasType_uF
  exact ⟨r, hr 0 (by simp [ftv_ctxF]), hτ⟩

/-- **T4.** W fails on `λx. x x` in the open context `{f : α₀}` at every counter above `α₀`,
since no instance of the context types it. -/
example (n : ℕ) (hn : 0 < n) : W ctxF (.lam "x" (.app (.var "x") (.var "x"))) n = none :=
  by
    have hΓ : ∀ z ∈ ctxF.ftv, z < n := fun z hz => by
      rw [ftv_ctxF, Finset.mem_singleton] at hz
      omega
    rw [← Option.not_isSome_iff_eq_none, W_isSome_iff hΓ]
    rintro ⟨u, τ', h⟩
    exact not_hasType_lam_self_app _ "x" τ' h

/-- The context `{g : α₀}`. -/
def ctxG : Ctx Base := [("g", toScheme (Term.var 0))]

/-- The expression `λx. g x`. -/
def eG : Expr := .lam "x" (.app (.var "g") (.var "x"))

/-- The instance of `{g : α₀}` sending `α₀` to `α₁ → α₂`. -/
def uG : Subst Base := fun x => if x = 0 then node (Term.var 1) (Term.var 2) else Term.var x

/-- The only free type variable of `{g : α₀}` is `α₀`. -/
private theorem ftv_ctxG : ctxG.ftv = {0} := by
  simp [ctxG, Ctx.ftv, Ctx.visibleVars, Ctx.lookup, vars_toScheme, Term.vars]

/-- The occurs check: no substitution unifies `α₀` with `α₀ → α₁`. -/
private theorem occurs (s : Subst Base) :
    ¬ Unifies s [((Term.var 0 : Term Base), node (Term.var 0) (Term.var 1))] := by
  intro hs
  have h := hs _ (List.mem_singleton_self _)
  simp only [Term.subst] at h
  have := congrArg sizeOf h
  simp at this
  omega

/-- **T5, failure.** At counter `0`, which is not above the free type variable `α₀` of
`{g : α₀}`, W fails on `λx. g x`: the fresh variable for `x` is `α₀` itself, so `g` and `x` both
get the type `α₀`, and unifying `α₀` with `α₀ → α₁` fails the occurs check. -/
theorem W_ctxG_eG_zero : W ctxG eG 0 = none := by
  have hu : unify [((Term.var 0 : Term Base), node (Term.var 0) (Term.var 1))] = none :=
    unify_eq_none_iff.mpr occurs
  simp [eG, W, ctxG, Ctx.lookup, Ctx.subst, Scheme.boundSup, toScheme, Scheme.substTy,
    Scheme.inst, Scheme.eval, hu]

/-- **T5, instance.** The instance `uG` of `{g : α₀}` types `λx. g x` with `α₁ → α₂`. -/
theorem hasType_uG : HasType (ctxG.subst uG) eG (node (Term.var 1) (Term.var 2)) := by
  refine HasType.lam (HasType.app (τ₁ := Term.var 1) ?_ ?_)
  · have h := HasType.var (Γ := ("x", toScheme (Term.var 1)) :: ctxG.subst uG) (x := "g")
      (fun _ => Term.var 0) (by simp [ctxG, Ctx.subst, Ctx.lookup]; rfl)
    simpa [Scheme.inst, Scheme.substTy, toScheme, Scheme.eval, uG] using h
  · have h := HasType.var (Γ := ("x", toScheme (Term.var 1)) :: ctxG.subst uG) (x := "x")
      (σ := toScheme (Term.var 1)) (fun _ => Term.var 0) (by simp [Ctx.lookup])
    rwa [inst_toScheme] at h

/-- **T5.** The freshness hypothesis of `W_isSome_iff` cannot be dropped: at counter `0` the
equivalence fails for `{g : α₀}` and `λx. g x`. -/
theorem W_isSome_iff_needs_freshness :
    ¬ ((W ctxG eG 0).isSome ↔
      ∃ (u : Subst Base) (τ' : Ty Base), HasType (ctxG.subst u) eG τ') := by
  intro h
  have := h.mpr ⟨_, _, hasType_uG⟩
  rw [W_ctxG_eG_zero] at this
  exact absurd this (by simp)

/-- **T5, contrast.** At counter `1`, above `α₀`, W succeeds on `{g : α₀}` and `λx. g x`. -/
example : (W ctxG eG 1).isSome := by
  refine (W_isSome_iff fun z hz => ?_).mpr ⟨_, _, hasType_uG⟩
  rw [ftv_ctxG, Finset.mem_singleton] at hz
  omega

end CSLibExtTest.Languages.LambdaCalculus.HindleyMilner.Principality
