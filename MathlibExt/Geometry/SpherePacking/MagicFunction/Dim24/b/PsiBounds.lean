/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`SpherePacking/MagicFunction/b/PsiBounds.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) 2025 Sphere Packing in Lean contributors. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Sphere Packing in Lean contributors

Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt` namespace,
and adapted the statements and proofs to this file and to the current Mathlib API.
-/

module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.IntegralParametrisations
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.Expansions
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.Psi
public import MathlibExt.NumberTheory.ModularForms.ImaginaryAxis.Restriction
public import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Generators

import MathlibExt.Analysis.Distribution.RadialSchwartzCutoff

/-!
# The contour integrals defining the `-1` eigenfunction `b` in dimension 24

Cohn, Kumar, Miller, Radchenko and Viazovska [CKMRV, proof of Lemma 3.1] write the `-1` Fourier
eigenfunction of their 24-dimensional magic function, as a function of `u = ‖x‖² ≥ 0` (so
`u = r²` for their radius `r = ‖x‖`), as

`b(u) = ∫_{-1}^{i} ψ_T(z) e^{πiuz} dz + ∫_{1}^{i} ψ_T(z) e^{πiuz} dz
  - 2 ∫_{0}^{i} ψ_I(z) e^{πiuz} dz - 2 ∫_{i}^{i∞} ψ_S(z) e^{πiuz} dz`,

with the weight `-10` kernels `ψ_I`, `ψ_S`, `ψ_T` of [CKMRV, (3.1), (3.2)] (`ψI₂₄`, `ψS₂₄`,
`ψT₂₄`). We parametrise the paths `-1 → -1 + i → i`, `1 → 1 + i → i`, `0 → i` and `i → i∞` by
`z₁', …, z₆'` and define the six pieces `J₁', …, J₆'` and their sum `b₂₄'`.

We also record the facts about the kernels used to show that `b₂₄'` is smooth with Schwartz
decay: continuity, the slash relation for `S * T * S`, the decay `ψ_S(it) = O(e^{-πt})`, and the
identifications of `ψ_T` on the paths `z₁'`, `z₃'` with `ψ_I` on `z₅'`.

## Main definitions

* `b.RealIntegrals.J₁'`, …, `b.RealIntegrals.J₆'`: the six contour pieces.
* `b.RealIntegrals.b₂₄'`: their sum, the radial profile of `b`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 3.
-/

open MathlibExt.ImaginaryAxis MathlibExt.SlashGenerators

open UpperHalfPlane hiding I
open Complex Real Filter Topology Set ModularGroup
open scoped ModularForm MatrixGroups

noncomputable section

namespace MathlibExt.Geometry.SpherePacking.Dim24.b

/-! ### Slash relations and continuity of the kernels -/

/-- `ψ_S ∣₋₁₀ (S T S) = -ψ_T`, from `ψ_S ∣ S = ψ_I`, `ψ_I ∣ T = ψ_T` and `ψ_T ∣ S = -ψ_T`. -/
public theorem ψS₂₄_slash_STS : ψS₂₄ ∣[(-10 : ℤ)] (S * T * S) = -ψT₂₄ := by
  rw [SlashAction.slash_mul, SlashAction.slash_mul, ψS₂₄_slash_S, ψI₂₄_slash_T, ψT₂₄_slash_S]

/-- `ψ_I` is continuous on the upper half-plane. -/
public theorem continuous_ψI₂₄ : Continuous ψI₂₄ := ψI₂₄_mdifferentiable.continuous

/-- `ψ_S` is continuous on the upper half-plane. -/
public theorem continuous_ψS₂₄ : Continuous ψS₂₄ := ψS₂₄_mdifferentiable.continuous

/-- `ψ_T` is continuous on the upper half-plane. -/
public theorem continuous_ψT₂₄ : Continuous ψT₂₄ := ψT₂₄_mdifferentiable.continuous

/-- `ψ_S(z) → 0` as `Im z → ∞`. -/
public theorem tendsto_ψS₂₄_atImInfty : Tendsto ψS₂₄ atImInfty (𝓝 (0 : ℂ)) := by
  obtain ⟨C, hC⟩ := norm_ψS₂₄_le
  have him : Tendsto (fun z : ℍ => z.im) atImInfty atTop := tendsto_comap
  have hexp : Tendsto (fun z : ℍ => C * Real.exp (-π * z.im)) atImInfty (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (him.const_mul_atTop_of_neg (neg_lt_zero.2 Real.pi_pos))).const_mul C
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [him.eventually_gt_atTop (1 / 2)] with z hz
  exact hC z hz

/-- `ψ_S(it) = O(e^{-πt})` for `t ≥ 1`, on the imaginary axis (from `exists_bound_psiS_I_mul`). -/
public theorem exists_bound_norm_ψS₂₄_resToImagAxis_exp_Ici_one :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ‖ψS₂₄.resToImagAxis t‖ ≤ C * Real.exp (-π * t) := by
  obtain ⟨C, hC⟩ := exists_bound_psiS_I_mul
  refine ⟨C, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have h := hC t (by linarith)
  simpa [Function.resToImagAxis, ht0, ψS₂₄', mul_comm] using h

/-- `ψ_S(it)` is bounded for `t ≥ 1`. -/
public theorem exists_bound_norm_ψS₂₄_resToImagAxis_Ici_one :
    ∃ M : ℝ, ∀ t : ℝ, 1 ≤ t → ‖ψS₂₄.resToImagAxis t‖ ≤ M := by
  obtain ⟨C, hC⟩ := exists_bound_norm_ψS₂₄_resToImagAxis_exp_Ici_one
  refine ⟨|C|, fun t ht => (hC t ht).trans ?_⟩
  calc C * Real.exp (-π * t) ≤ |C| * Real.exp (-π * t) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])) (abs_nonneg C)
    _ = |C| := mul_one _

end MathlibExt.Geometry.SpherePacking.Dim24.b

namespace MathlibExt.Geometry.SpherePacking.Dim24.b.PsiParamRelations

open MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations

/-- On the paths, `ψ_T(z₁'(t)) = ψ_I(z₅'(t))` for `t ∈ [0, 1]`, since `z₁'(t) + 1 = z₅'(t)` and
`ψ_T(z) = ψ_I(z + 1)` (the values at `t = 0` are both `0` by the extension convention). -/
public lemma ψT₂₄'_z₁'_eq_ψI₂₄'_z₅' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ψT₂₄' (z₁' t) = ψI₂₄' (z₅' t) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp [ψT₂₄', ψI₂₄', z₁'_eq_of_mem (t := 0) (by simp), z₅'_eq_of_mem (t := 0) (by simp)]
  · have htIoc : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
    have hz1 : 0 < (z₁' t).im := im_z₁'_pos (t := t) htIoc
    have hz5 : 0 < (z₅' t).im := im_z₅'_pos (t := t) htIoc
    have heq : ((1 : ℝ) +ᵥ (⟨z₁' t, hz1⟩ : ℍ) : ℍ) = ⟨z₅' t, hz5⟩ := by
      ext1; simp [z₁'_eq_of_mem (t := t) ht, z₅'_eq_of_mem (t := t) ht, add_left_comm, add_comm]
    have h : ψT₂₄ (⟨z₁' t, hz1⟩ : ℍ) = ψI₂₄ ((1 : ℝ) +ᵥ ⟨z₁' t, hz1⟩) := by
      rw [← ψI₂₄_slash_T, modular_slash_T_apply]
    simpa [ψT₂₄', ψI₂₄', hz1, hz5, heq] using h

/-- On the paths, `ψ_T(z₃'(t)) = ψ_I(z₅'(t))` for `t ∈ [0, 1]`, since `z₃'(t) = z₅'(t) + 1` and
`ψ_T(z + 1) = ψ_I(z)` (the values at `t = 0` are both `0` by the extension convention). -/
public lemma ψT₂₄'_z₃'_eq_ψI₂₄'_z₅' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ψT₂₄' (z₃' t) = ψI₂₄' (z₅' t) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp [ψT₂₄', ψI₂₄', z₃'_eq_of_mem (t := 0) (by simp), z₅'_eq_of_mem (t := 0) (by simp)]
  · have htIoc : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
    have hz3 : 0 < (z₃' t).im := im_z₃'_pos (t := t) htIoc
    have hz5 : 0 < (z₅' t).im := im_z₅'_pos (t := t) htIoc
    have heq : ((1 : ℝ) +ᵥ (⟨z₅' t, hz5⟩ : ℍ) : ℍ) = ⟨z₃' t, hz3⟩ := by
      ext1; simp [z₃'_eq_of_mem (t := t) ht, z₅'_eq_of_mem (t := t) ht, add_comm]
    have h : ψT₂₄ ((1 : ℝ) +ᵥ (⟨z₅' t, hz5⟩ : ℍ)) = ψI₂₄ (⟨z₅' t, hz5⟩ : ℍ) := by
      simpa [modular_slash_T_apply] using congrFun ψT₂₄_slash_T (⟨z₅' t, hz5⟩ : ℍ)
    simpa [ψT₂₄', ψI₂₄', hz3, hz5, heq] using h

end MathlibExt.Geometry.SpherePacking.Dim24.b.PsiParamRelations

namespace MathlibExt.Geometry.SpherePacking.Dim24.b.RealIntegrals

open MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations

/-- The contour piece `J₁'(u) = ∫₀¹ i ψ_T(z₁'(t)) e^{πiu z₁'(t)} dt`, the integral of
`ψ_T(z) e^{πiuz}` over the segment `-1 → -1 + i` [CKMRV, proof of Lemma 3.1]. -/
@[expose] public def J₁' (u : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, I * ψT₂₄' (z₁' t) * cexp (π * I * u * (z₁' t))

/-- The contour piece `J₂'(u) = ∫₀¹ ψ_T(z₂'(t)) e^{πiu z₂'(t)} dt`, the integral of
`ψ_T(z) e^{πiuz}` over the segment `-1 + i → i` [CKMRV, proof of Lemma 3.1]. -/
@[expose] public def J₂' (u : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ψT₂₄' (z₂' t) * cexp (π * I * u * (z₂' t))

/-- The contour piece `J₃'(u) = ∫₀¹ i ψ_T(z₃'(t)) e^{πiu z₃'(t)} dt`, the integral of
`ψ_T(z) e^{πiuz}` over the segment `1 → 1 + i` [CKMRV, proof of Lemma 3.1]. -/
@[expose] public def J₃' (u : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, I * ψT₂₄' (z₃' t) * cexp (π * I * u * (z₃' t))

/-- The contour piece `J₄'(u) = ∫₀¹ -ψ_T(z₄'(t)) e^{πiu z₄'(t)} dt`, the integral of
`ψ_T(z) e^{πiuz}` over the segment `1 + i → i` [CKMRV, proof of Lemma 3.1]. -/
@[expose] public def J₄' (u : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, -1 * ψT₂₄' (z₄' t) * cexp (π * I * u * (z₄' t))

/-- The contour piece `J₅'(u) = -2 ∫₀¹ i ψ_I(z₅'(t)) e^{πiu z₅'(t)} dt`, which is `-2` times
the integral of `ψ_I(z) e^{πiuz}` over the segment `0 → i` [CKMRV, proof of Lemma 3.1]. -/
@[expose] public def J₅' (u : ℝ) : ℂ :=
  -2 * ∫ t in (0 : ℝ)..1, I * ψI₂₄' (z₅' t) * cexp (π * I * u * (z₅' t))

/-- The contour piece `J₆'(u) = -2 ∫_{t ≥ 1} i ψ_S(z₆'(t)) e^{πiu z₆'(t)} dt`, which is `-2`
times the integral of `ψ_S(z) e^{πiuz}` over the ray `i → i∞` [CKMRV, proof of Lemma 3.1]. -/
@[expose] public def J₆' (u : ℝ) : ℂ :=
  -2 * ∫ t in Ici (1 : ℝ), I * ψS₂₄' (z₆' t) * cexp (π * I * u * (z₆' t))

/-- The radial profile of the `-1` eigenfunction `b` of [CKMRV, proof of Lemma 3.1], as a function
of `u = ‖x‖²`: `b₂₄' = J₁' + J₂' + J₃' + J₄' + J₅' + J₆'`. -/
@[expose] public def b₂₄' (u : ℝ) : ℂ := J₁' u + J₂' u + J₃' u + J₄' u + J₅' u + J₆' u

end MathlibExt.Geometry.SpherePacking.Dim24.b.RealIntegrals

end
