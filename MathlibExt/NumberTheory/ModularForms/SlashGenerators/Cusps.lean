/-
Copyright (c) the Sphere-Packing-Lean contributors. The source file carries no
copyright line of its own; the project is licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/ForMathlib/Cusps.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved into the namespace
`MathlibExt.SlashGenerators`; adapted the proofs to the current Mathlib API; added the
level-one constructor `cuspFormOfSIFTendstoZero` (adapted from
`SpherePacking/ModularForms/IsCuspForm.lean`, Apache License 2.0, Sphere Packing Lean
contributors), stated for `𝒮ℒ`.
-/

module

public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic

/-!
# Cusps

Zero/boundedness at `i∞` (after slashing by `𝒮ℒ`) implies zero/boundedness at all cusps, and a
function invariant under `S` and `T` is level-one slash invariant, and a holomorphic level-one
slash-invariant form that tends to `0` at `i∞` is a cusp form.
-/

namespace MathlibExt.SlashGenerators

open scoped MatrixGroups ModularForm UpperHalfPlane Manifold
open ModularGroup

/-- If `f` vanishes at `i∞` after slashing by all `A ∈ 𝒮ℒ`, then `f` vanishes at every cusp. -/
public theorem zero_at_cusps_of_zero_at_infty {f : ℍ → ℂ} {c : OnePoint ℝ} {k : ℤ}
    {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic] (hc : IsCusp c 𝒢)
    (hb : ∀ A ∈ 𝒮ℒ, UpperHalfPlane.IsZeroAtImInfty (f ∣[k] A)) : c.IsZeroAt f k :=
  (OnePoint.isZeroAt_iff_forall_SL2Z
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).1 hc)).2 fun A _ ↦ hb A ⟨A, rfl⟩

/-- If `f` is bounded at `i∞` after slashing by all `A ∈ 𝒮ℒ`, then `f` is bounded at every cusp. -/
public theorem bounded_at_cusps_of_bounded_at_infty {f : ℍ → ℂ} {c : OnePoint ℝ} {k : ℤ}
    {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic] (hc : IsCusp c 𝒢)
    (hb : ∀ A ∈ 𝒮ℒ, UpperHalfPlane.IsBoundedAtImInfty (f ∣[k] A)) : c.IsBoundedAt f k :=
  (OnePoint.isBoundedAt_iff_forall_SL2Z
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).1 hc)).2 fun A _ ↦ hb A ⟨A, rfl⟩

/-- If `f ∣[k] A = f` for all `A ∈ SL(2,ℤ)`, boundedness of `f` at `i∞` implies boundedness of
`f ∣[k] A` at `i∞` for all `A ∈ 𝒮ℒ`. -/
public theorem isBoundedAtImInfty_slash_of_slash_eq {f : ℍ → ℂ} {k : ℤ}
    (hslash : ∀ A' : SL(2, ℤ), f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ A') = f)
    (hbdd : UpperHalfPlane.IsBoundedAtImInfty f) :
    ∀ A ∈ 𝒮ℒ, UpperHalfPlane.IsBoundedAtImInfty (f ∣[k] (A : GL (Fin 2) ℝ)) := by
  rintro A ⟨A', rfl⟩; simpa [hslash A'] using hbdd

/-- A function invariant under the weight-`k` slash actions of `S` and `T` is invariant under
the weight-`k` slash action of every element of `𝒮ℒ`, the image of `SL(2, ℤ)` in `GL(2, ℝ)`. -/
public theorem slash_eq_of_mem_SL_of_S_T
    {f : ℍ → ℂ} {k : ℤ} (hS : f ∣[k] S = f) (hT : f ∣[k] T = f) :
    ∀ γ ∈ 𝒮ℒ, f ∣[k] γ = f := by
  rintro γ ⟨A, rfl⟩
  exact SlashInvariantForm.slash_action_generators_SL2Z hS hT A

/-- A holomorphic slash-invariant form of level `𝒮ℒ` that tends to `0` at `i∞` is a cusp form;
this is that cusp form, with the same underlying function. -/
@[expose] public noncomputable def cuspFormOfSIFTendstoZero {k : ℤ}
    (f : SlashInvariantForm 𝒮ℒ k) (h_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f.toFun)
    (h_zero : Filter.Tendsto f.toFun UpperHalfPlane.atImInfty (nhds 0)) : CuspForm 𝒮ℒ k where
  toSlashInvariantForm := f
  holo' := h_mdiff
  zero_at_cusps' hc := zero_at_cusps_of_zero_at_infty hc fun A hA ↦ by
    rw [f.slash_action_eq' A hA]
    exact h_zero

end MathlibExt.SlashGenerators
