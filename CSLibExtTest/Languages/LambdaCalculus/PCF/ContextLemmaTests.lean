/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.PCF.ContextLemma

/-!
# Tests for Milner's context lemma for PCF

* Positive cases: `zero` approximates itself (closed), and in context `x : nat` the variable
  `x` approximates `ifz x x x`, which returns the value of `x` whenever `x` has one (open).
* Separation: `zero` does not approximate `succ zero` (closed), and the variable `x` does not
  approximate `zero` (open: the closed instance `x := 1` tells them apart, so the quantifier
  over closed instances has force).
* Extensionality at a function type: `λx. ifz x x x` approximates `λx. x`.
* The denotational characterization at a function type: the denotation of `λx. ifz x x x`
  formally approximates the term `λx. x` at `nat → nat`.
* Contextual equivalence needs CIU approximation in both directions: `fix (λx. x)` approximates
  `zero` on closed instances, but the two are not contextually equivalent.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.PCF.ContextLemmaTests

open scoped CslibStlc
open Tm

/-- The closed term `zero` contextually approximates itself. -/
theorem zero_ctxApprox_zero : CtxApprox (Tm.zero : Tm [] .nat) .zero := by
  exact ctxApprox_nat_iff.mpr fun _ h => h

/-- In context `x : nat`, the variable `x` contextually approximates `ifz x x x`. -/
theorem var_ctxApprox_ifz :
    CtxApprox (.var .zero : Tm [Ty.nat] .nat) (.ifz (.var .zero) (.var .zero) (.var .zero)) := by
  refine ctxApprox_iff_ciuApprox.mpr fun σ n h => ?_
  change Eval (σ .zero) (numeral n) at h
  change Eval (.ifz (σ .zero) (σ .zero) (σ .zero)) (numeral n)
  cases n with
  | zero => exact .ifzZero h h
  | succ k => exact .ifzSucc h h

/-- The closed term `zero` does not contextually approximate `succ zero`. -/
theorem not_zero_ctxApprox_one : ¬ CtxApprox (Tm.zero : Tm [] .nat) (.succ .zero) := by
  intro h
  have h₀ : Eval (.succ .zero : Tm [] .nat) (numeral 0) := ctxApprox_nat_iff.mp h 0 .zero
  have h₁ : Eval (.succ .zero : Tm [] .nat) (numeral 1) := .succ (Eval.numeral 0)
  exact absurd (numeral_injective (Eval.deterministic h₀ h₁)) (by decide)

/-- The closed function `λx. ifz x x x` contextually approximates `λx. x`. -/
theorem lam_ifz_ctxApprox_lam_var :
    CtxApprox (.lam (.ifz (.var .zero) (.var .zero) (.var .zero)) : Tm [] (Ty.nat ⇒ Ty.nat))
      (.lam (.var .zero)) := by
  refine ctxApprox_arr_iff.mpr fun P => ctxApprox_nat_iff.mpr fun n h => ?_
  cases h with
  | app hf hb =>
    cases hf
    refine .app .lam ?_
    change Eval P (numeral n)
    change Eval (.ifz P P P) (numeral n) at hb
    cases hb with
    | ifzZero _ hs => exact hs
    | ifzSucc _ hs => exact hs

/-- In context `x : nat`, the variable `x` does not contextually approximate `zero`. -/
theorem not_var_ctxApprox_zero : ¬ CtxApprox (.var .zero : Tm [Ty.nat] .nat) .zero := by
  intro h
  have h₁ : Eval (.zero : Tm [] .nat) (numeral 1) :=
    ctxApprox_iff_ciuApprox.mp h (Sub.single (numeral 1)) 1 (Eval.numeral 1)
  exact absurd (numeral_injective (Eval.deterministic h₁ (Eval.numeral 0))) (by decide)

/-- The denotation of `λx. ifz x x x` formally approximates the term `λx. x` at `nat → nat`. -/
theorem approx_denote_lam_ifz_lam_var :
    Approx (Ty.nat ⇒ Ty.nat)
      (denote (.lam (.ifz (.var .zero) (.var .zero) (.var .zero)) : Tm [] (Ty.nat ⇒ Ty.nat))
        PUnit.unit)
      (.lam (.var .zero)) :=
  ctxApprox_iff_approx_denote.mp lam_ifz_ctxApprox_lam_var

/-- The closed term `fix (λx. x)` of type `nat`. -/
def omegaNat : Tm [] .nat := .fix (.lam (.var .zero))

/-- `fix (λx. x)` evaluates to no numeral. -/
theorem omegaNat_not_eval (n : ℕ) : ¬ Eval omegaNat (numeral n) := by
  intro h
  have hd := h.denote_numeral PUnit.unit
  rw [omegaNat, denote_fix,
    le_bot_iff.mp (OmegaCompletePartialOrder.ContinuousHom.lfp_le _ le_rfl)] at hd
  exact Part.some_ne_none n hd.symm

/-- `fix (λx. x)` approximates `zero` on every closed instance. -/
theorem omegaNat_ciuApprox_zero : CIUApprox omegaNat (.zero : Tm [] .nat) :=
  fun σ n h => by
    rw [subst_congr (σ := σ) (τ := Sub.id) (fun x => nomatch x), subst_id] at h
    exact absurd h (omegaNat_not_eval n)

/-- `fix (λx. x)` and `zero` are not contextually equivalent: one-way CIU approximation does not
give contextual equivalence. -/
theorem not_omegaNat_ctxEquiv_zero : ¬ CtxEquiv omegaNat (.zero : Tm [] .nat) := by
  intro h
  have h' := (ctxEquiv_iff_mutual_ciuApprox.mp h).2 Sub.id 0
  rw [subst_id, subst_id] at h'
  exact omegaNat_not_eval 0 (h' .zero)

end Cslib.Languages.LambdaCalculus.PCF.ContextLemmaTests
