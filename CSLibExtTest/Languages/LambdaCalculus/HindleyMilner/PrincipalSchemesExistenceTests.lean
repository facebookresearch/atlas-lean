/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.HindleyMilner.PrincipalSchemesExistence
import CSLibExtTest.Languages.LambdaCalculus.HindleyMilner.PrincipalSchemesTests

/-!
# Tests for existence of principal type schemes

A specialized scheme still gives existence in the empty context, but the substitution producing
that scheme need not be a most general restorer. In an open context the principal scheme must
keep the free variable of the context and still admit arbitrary instances of its bound variable.
-/

set_option autoImplicit false

namespace CSLibExtTest.Languages.LambdaCalculus.HindleyMilner.PrincipalSchemesExistence

open Cslib.HindleyMilner Cslib.Unification Cslib.Unification.Term
open CSLibExtTest.Languages.LambdaCalculus.HindleyMilner.PrincipalSchemes

/-- Even starting from the scheme `nat → nat` obtained by a nonprincipal restorer, the
existence theorem gives a scheme with every instance `t → t` of the polymorphic identity. -/
example :
    ∃ σ : Scheme Base, IsPrincipalScheme [] idE σ ∧
      (∀ t : Ty Base, ∃ ts, σ.inst ts = node t t) ∧
      ¬ IsPrincipalScheme [] idE (gen [] ((node (var 0) (var 0)).subst natR)) := by
  obtain ⟨σ, hσ⟩ := exists_isPrincipalScheme ⟨_, hasScheme_idE_natR⟩
  refine ⟨σ, hσ, fun t ↦ ?_, not_isPrincipalScheme_natR⟩
  obtain ⟨ts, hts⟩ := (hσ.2 _ isPrincipalScheme_idE.1).1 (fun _ ↦ t)
  exact ⟨ts, hts.trans (by rfl)⟩

/-- Every monotype of `λx. x g` in the open context mentions `α₀`. -/
private theorem mem_vars_of_hasType_ctxG_eXG {τ : Ty Base} (h : HasType ctxG eXG τ) :
    0 ∈ τ.vars := by
  change HasType ctxG (.lam "x" (.app (.var "x") (.var "g"))) τ at h
  obtain ⟨a, b, rfl, hb⟩ := hasType_lam_iff.mp h
  obtain ⟨c, hx, hg⟩ := hasType_app_iff.mp hb
  obtain ⟨σx, _, hlookupX, hx'⟩ := hasType_var_iff.mp hx
  obtain ⟨σg, _, hlookupG, hg'⟩ := hasType_var_iff.mp hg
  have hsx : toScheme a = σx := by simpa [Ctx.lookup] using hlookupX
  have hsg : toScheme (var 0) = σg := by simpa [ctxG, Ctx.lookup] using hlookupG
  rw [← hsx, inst_toScheme] at hx'
  rw [← hsg, inst_toScheme] at hg'
  rw [← hx', hg']
  simp [Term.vars]

/-- Under `{g : α₀}`, the principal scheme of `λx. x g` retains `α₀` as a free variable
and admits every instance `(α₀ → t) → t`, including ones with `t = α₀`. -/
example :
    ∃ σ : Scheme Base, IsPrincipalScheme ctxG eXG σ ∧ 0 ∈ σ.vars ∧
      ∀ t : Ty Base, ∃ ts, σ.inst ts = node (node (var 0) t) t := by
  let τ : Ty Base := node (node (var 0) (var 1)) (var 1)
  have hgen : HasScheme ctxG eXG (gen ctxG τ) :=
    ⟨τ, hasType_ctxG_eXG, Scheme.MoreGeneral.refl _⟩
  obtain ⟨σ, hσ⟩ := exists_isPrincipalScheme ⟨_, hgen⟩
  have hmore := hσ.2 _ hgen
  have hftv : ctxG.ftv = {0} := by
    simp [ctxG, Ctx.ftv, Ctx.visibleVars, Ctx.lookup, vars_toScheme, Term.vars]
  refine ⟨σ, hσ, ?_, fun t ↦ ?_⟩
  · obtain ⟨τ', hτ', hσ'⟩ := hσ.1
    apply hσ'.2
    have hvars : 0 ∈ τ'.vars := mem_vars_of_hasType_ctxG_eXG hτ'
    simp [vars_gen, hftv, hvars]
  · obtain ⟨ts, hts⟩ := hmore.1 (fun _ ↦ t)
    exact ⟨ts, hts.trans (by simp [inst_gen, hftv, τ])⟩

end CSLibExtTest.Languages.LambdaCalculus.HindleyMilner.PrincipalSchemesExistence
