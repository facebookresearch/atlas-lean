/-
Copyright (c) the Sphere-Packing-Lean contributors. The source file carries no
copyright line of its own; the project is licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/ModularForms/Lv1Lv2Identities.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved into the namespace
`MathlibExt.ThetaConstants`; adapted the proofs to the current Mathlib API; stated the level-one
forms for `𝒮ℒ` and used Mathlib's `ModularForm.E₄`, `ModularForm.E₆` and cusp-form dimension
results.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.Basic
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.Positivity
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.SlashActions
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.JacobiIdentity
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.Eisenstein

/-!
# Level 1 / Level 2 identities

This file proves the classical identities expressing the level-1 Eisenstein series `E₄`, `E₆`
through the level-2 theta modular forms `H₂`, `H₃`, `H₄`, as used in
M. Viazovska, *The sphere packing problem in dimension 8*, Ann. of Math. (2) 185 (2017),
991–1015, arXiv:1603.04246.

We follow the same strategy as in the proof of `jacobi_identity`:
1. Build the theta-polynomials and prove they are SL₂(ℤ)-invariant using the explicit S/T action.
2. Compare them with `E₄`, `E₆` by showing the difference is a weight-`<12` cusp form, hence zero.

## Main statements
* `E₄_eq_thetaE4`
* `E₆_eq_thetaE6`
-/

namespace MathlibExt.ThetaConstants

open MathlibExt.Discriminant MathlibExt.ImaginaryAxis MathlibExt.QSeries MathlibExt.Quasimodular
  MathlibExt.SlashGenerators


open scoped MatrixGroups CongruenceSubgroup ModularForm Manifold Topology

open UpperHalfPlane hiding I
open Complex Filter TopologicalSpace
open ModularForm
open ModularGroup SlashAction MatrixGroups
open SlashInvariantFormClass ModularFormClass

/-- The theta-polynomial `H₂² + H₂H₄ + H₄²`, equal to `E₄` by `E₄_eq_thetaE4`. -/
@[expose] public noncomputable def thetaE4 : ℍ → ℂ :=
  H₂ ^ 2 + H₂ * H₄ + H₄ ^ 2

-- Helper: avoid `k1+k2` ambiguity in rewriting slashes of products.
private lemma mul_slash_SL2_2_2 (A : SL(2, ℤ)) (f g : ℍ → ℂ) :
    (f * g) ∣[(4 : ℤ)] A = f ∣[(2 : ℤ)] A * g ∣[(2 : ℤ)] A := by
  simpa using (ModularForm.mul_slash_SL2 (k1 := 2) (k2 := 2) A f g)

lemma thetaE4_S_action : (thetaE4 ∣[(4 : ℤ)] S) = thetaE4 := by
  ext z
  simp [thetaE4, pow_two, add_slash, mul_slash_SL2_2_2, H₂_S_action, H₄_S_action]
  ring

lemma thetaE4_T_action : (thetaE4 ∣[(4 : ℤ)] T) = thetaE4 := by
  ext z
  simp [thetaE4, pow_two, add_slash, mul_slash_SL2_2_2, H₂_T_action, H₄_T_action,
    jacobi_identity.symm]
  ring

lemma thetaE4_MDifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) thetaE4 := by
  exact ((H₂_SIF_MDifferentiable.pow 2).add
    (H₂_SIF_MDifferentiable.mul H₄_SIF_MDifferentiable)).add (H₄_SIF_MDifferentiable.pow 2)

lemma thetaE4_tendsto_atImInfty : Tendsto thetaE4 atImInfty (𝓝 (1 : ℂ)) := by
  have hH2 : Tendsto H₂ atImInfty (𝓝 (0 : ℂ)) := H₂_tendsto_atImInfty
  have hH4 : Tendsto H₄ atImInfty (𝓝 (1 : ℂ)) := H₄_tendsto_atImInfty
  have h : Tendsto (fun z ↦ H₂ z ^ 2 + H₂ z * H₄ z + H₄ z ^ 2) atImInfty (𝓝 (1 : ℂ)) := by
    simpa using ((hH2.pow 2).add (hH2.mul hH4)).add (hH4.pow 2)
  exact h

noncomputable def thetaE4_SIF : SlashInvariantForm 𝒮ℒ 4 where
  toFun := thetaE4
  slash_action_eq' := slash_eq_of_mem_SL_of_S_T thetaE4_S_action thetaE4_T_action

/-- The theta-polynomial `thetaE4` agrees with the Eisenstein series `E₄`. -/
public theorem E₄_eq_thetaE4 : (E₄ : ℍ → ℂ) = thetaE4 := by
  let diffSIF : SlashInvariantForm 𝒮ℒ 4 := E₄.toSlashInvariantForm - thetaE4_SIF
  let diffCF : CuspForm 𝒮ℒ 4 :=
    cuspFormOfSIFTendstoZero diffSIF (E₄.holo'.sub thetaE4_MDifferentiable)
      (by
        have h := (EisensteinSeries.tendsto_E_atImInfty (k := 4)).sub thetaE4_tendsto_atImInfty
        rw [sub_self] at h
        exact h)
  have hzero : diffCF = 0 :=
    rank_zero_iff_forall_zero.mp
      (CuspForm.rank_eq_zero_of_weight_lt_twelve (k := 4) (by norm_num)) diffCF
  funext z
  have h : diffSIF.toFun z = 0 := congrFun (congrArg (·.toFun) hzero) z
  exact sub_eq_zero.mp h

/-- The theta-polynomial `(H₂ + 2H₄)(2H₂ + H₄)(H₄ - H₂) / 2`, equal to `E₆` by `E₆_eq_thetaE6`. -/
@[expose] public noncomputable def thetaE6 : ℍ → ℂ :=
  (1 / 2 : ℂ) • ((H₂ + (2 : ℂ) • H₄) * (((2 : ℂ) • H₂ + H₄) * (H₄ - H₂)))

lemma thetaE6_S_action : (thetaE6 ∣[(6 : ℤ)] S) = thetaE6 := by
  ext z
  simp [thetaE6, add_slash, sub_eq_add_neg, SlashAction.neg_slash, SL_smul_slash,
    mul_slash_SL2_2_2, mul_slash_SL2_2_4, H₂_S_action, H₄_S_action, smul_eq_mul]
  ring

lemma thetaE6_T_action : (thetaE6 ∣[(6 : ℤ)] T) = thetaE6 := by
  ext z
  simp [thetaE6, add_slash, sub_eq_add_neg, SlashAction.neg_slash, SL_smul_slash,
    mul_slash_SL2_2_2, mul_slash_SL2_2_4, H₂_T_action, H₄_T_action, jacobi_identity.symm,
    smul_eq_mul]
  ring

lemma thetaE6_MDifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) thetaE6 := by
  exact
    (((H₂_SIF_MDifferentiable.add (H₄_SIF_MDifferentiable.const_smul (2 : ℂ))).mul
      (((H₂_SIF_MDifferentiable.const_smul (2 : ℂ)).add H₄_SIF_MDifferentiable).mul
        (H₄_SIF_MDifferentiable.sub H₂_SIF_MDifferentiable))).const_smul (1 / 2 : ℂ))

lemma thetaE6_tendsto_atImInfty : Tendsto thetaE6 atImInfty (𝓝 (1 : ℂ)) := by
  have hH2 : Tendsto H₂ atImInfty (𝓝 (0 : ℂ)) := H₂_tendsto_atImInfty
  have hH4 : Tendsto H₄ atImInfty (𝓝 (1 : ℂ)) := H₄_tendsto_atImInfty
  have h : Tendsto (fun z ↦ (1 / 2 : ℂ) • ((H₂ z + (2 : ℂ) • H₄ z) *
      (((2 : ℂ) • H₂ z + H₄ z) * (H₄ z - H₂ z)))) atImInfty (𝓝 (1 : ℂ)) := by
    have := ((hH2.add (hH4.const_smul (2 : ℂ))).mul
      (((hH2.const_smul (2 : ℂ)).add hH4).mul (hH4.sub hH2))).const_smul (1 / 2 : ℂ)
    norm_num at this
    simpa using this
  exact h

noncomputable def thetaE6_SIF : SlashInvariantForm 𝒮ℒ 6 where
  toFun := thetaE6
  slash_action_eq' := slash_eq_of_mem_SL_of_S_T thetaE6_S_action thetaE6_T_action

/-- The theta-polynomial `thetaE6` agrees with the Eisenstein series `E₆`. -/
public theorem E₆_eq_thetaE6 : (E₆ : ℍ → ℂ) = thetaE6 := by
  let diffSIF : SlashInvariantForm 𝒮ℒ 6 := E₆.toSlashInvariantForm - thetaE6_SIF
  let diffCF : CuspForm 𝒮ℒ 6 :=
    cuspFormOfSIFTendstoZero diffSIF (E₆.holo'.sub thetaE6_MDifferentiable)
      (by
        have h := (EisensteinSeries.tendsto_E_atImInfty (k := 6)).sub thetaE6_tendsto_atImInfty
        rw [sub_self] at h
        exact h)
  have hzero : diffCF = 0 :=
    rank_zero_iff_forall_zero.mp
      (CuspForm.rank_eq_zero_of_weight_lt_twelve (k := 6) (by norm_num)) diffCF
  funext z
  have h : diffSIF.toFun z = 0 := congrFun (congrArg (·.toFun) hzero) z
  exact sub_eq_zero.mp h


end MathlibExt.ThetaConstants
