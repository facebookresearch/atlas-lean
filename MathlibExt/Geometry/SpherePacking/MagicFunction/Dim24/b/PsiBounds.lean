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

/-- The weight $-10$ slash action of $STS$ sends $\psi_S$ to $-\psi_T$:
$\psi_S \mid_{-10} (S T S) = -\psi_T$. -/
public theorem ψS₂₄_slash_STS : ψS₂₄ ∣[(-10 : ℤ)] (S * T * S) = -ψT₂₄ := by
  rw [SlashAction.slash_mul, SlashAction.slash_mul, ψS₂₄_slash_S, ψI₂₄_slash_T, ψT₂₄_slash_S]

/-- $\psi_I$ is continuous on the upper half-plane $\mathbb{H}$. -/
public theorem continuous_ψI₂₄ : Continuous ψI₂₄ := ψI₂₄_mdifferentiable.continuous

/-- $\psi_S$ is continuous on the upper half-plane $\mathbb{H}$. -/
public theorem continuous_ψS₂₄ : Continuous ψS₂₄ := ψS₂₄_mdifferentiable.continuous

/-- $\psi_T$ is continuous on the upper half-plane $\mathbb{H}$. -/
public theorem continuous_ψT₂₄ : Continuous ψT₂₄ := ψT₂₄_mdifferentiable.continuous

/-- $\psi_S(z) \to 0$ as $\operatorname{Im} z \to \infty$ in $\mathbb{H}$. -/
public theorem tendsto_ψS₂₄_atImInfty : Tendsto ψS₂₄ atImInfty (𝓝 (0 : ℂ)) := by
  obtain ⟨C, hC⟩ := norm_ψS₂₄_le
  have him : Tendsto (fun z : ℍ => z.im) atImInfty atTop := tendsto_comap
  have hexp : Tendsto (fun z : ℍ => C * Real.exp (-π * z.im)) atImInfty (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (him.const_mul_atTop_of_neg (neg_lt_zero.2 Real.pi_pos))).const_mul C
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [him.eventually_gt_atTop (1 / 2)] with z hz
  exact hC z hz

/-- There is a real constant $C$ with $\lvert \psi_S(it) \rvert \le C e^{-\pi t}$ for every
$t \ge 1$. -/
public theorem exists_bound_norm_ψS₂₄_resToImagAxis_exp_Ici_one :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ‖ψS₂₄.resToImagAxis t‖ ≤ C * Real.exp (-π * t) := by
  obtain ⟨C, hC⟩ := exists_bound_psiS_I_mul
  refine ⟨C, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have h := hC t (by linarith)
  simpa [Function.resToImagAxis, ht0, ψS₂₄', mul_comm] using h

/-- There is a real constant $M$ with $\lvert \psi_S(it) \rvert \le M$ for every $t \ge 1$. -/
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

/-- For $t \in [0, 1]$, $\psi_T(z_1'(t)) = \psi_I(z_5'(t))$, where $z_1'(t) = -1 + it$ and
$z_5'(t) = it$, written with the extensions `ψT₂₄'` and `ψI₂₄'` (by $0$ off $\mathbb{H}$; at
$t = 0$ both sides are $0$). -/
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

/-- For $t \in [0, 1]$, $\psi_T(z_3'(t)) = \psi_I(z_5'(t))$, where $z_3'(t) = 1 + it$ and
$z_5'(t) = it$, written with the extensions `ψT₂₄'` and `ψI₂₄'` (by $0$ off $\mathbb{H}$; at
$t = 0$ both sides are $0$). -/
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

/-- For real $u$, the contour piece

$$J_1'(u) = \int_0^1 i\, \psi_T(z_1'(t))\, e^{\pi i u z_1'(t)}\, dt, \qquad z_1'(t) = -1 + it,$$

the integral of $\psi_T(z) e^{\pi i u z}$ over the segment from $-1$ to $-1 + i$ [CKMRV, proof of
Lemma 3.1], with $\psi_T$ extended by $0$ off $\mathbb{H}$ (`ψT₂₄'`). -/
@[expose] public def J₁' (u : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, I * ψT₂₄' (z₁' t) * cexp (π * I * u * (z₁' t))

/-- For real $u$, the contour piece

$$J_2'(u) = \int_0^1 \psi_T(z_2'(t))\, e^{\pi i u z_2'(t)}\, dt, \qquad z_2'(t) = -1 + t + i,$$

the integral of $\psi_T(z) e^{\pi i u z}$ over the segment from $-1 + i$ to $i$ [CKMRV, proof of
Lemma 3.1], with $\psi_T$ extended by $0$ off $\mathbb{H}$ (`ψT₂₄'`). -/
@[expose] public def J₂' (u : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ψT₂₄' (z₂' t) * cexp (π * I * u * (z₂' t))

/-- For real $u$, the contour piece

$$J_3'(u) = \int_0^1 i\, \psi_T(z_3'(t))\, e^{\pi i u z_3'(t)}\, dt, \qquad z_3'(t) = 1 + it,$$

the integral of $\psi_T(z) e^{\pi i u z}$ over the segment from $1$ to $1 + i$ [CKMRV, proof of
Lemma 3.1], with $\psi_T$ extended by $0$ off $\mathbb{H}$ (`ψT₂₄'`). -/
@[expose] public def J₃' (u : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, I * ψT₂₄' (z₃' t) * cexp (π * I * u * (z₃' t))

/-- For real $u$, the contour piece

$$J_4'(u) = \int_0^1 -\psi_T(z_4'(t))\, e^{\pi i u z_4'(t)}\, dt, \qquad z_4'(t) = 1 - t + i,$$

the integral of $\psi_T(z) e^{\pi i u z}$ over the segment from $1 + i$ to $i$ [CKMRV, proof of
Lemma 3.1], with $\psi_T$ extended by $0$ off $\mathbb{H}$ (`ψT₂₄'`). -/
@[expose] public def J₄' (u : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, -1 * ψT₂₄' (z₄' t) * cexp (π * I * u * (z₄' t))

/-- For real $u$, the contour piece

$$J_5'(u) = -2 \int_0^1 i\, \psi_I(z_5'(t))\, e^{\pi i u z_5'(t)}\, dt, \qquad z_5'(t) = it,$$

which is $-2$ times the integral of $\psi_I(z) e^{\pi i u z}$ over the segment from $0$ to $i$
[CKMRV, proof of Lemma 3.1], with $\psi_I$ extended by $0$ off $\mathbb{H}$ (`ψI₂₄'`). -/
@[expose] public def J₅' (u : ℝ) : ℂ :=
  -2 * ∫ t in (0 : ℝ)..1, I * ψI₂₄' (z₅' t) * cexp (π * I * u * (z₅' t))

/-- For real $u$, the contour piece

$$J_6'(u) = -2 \int_1^\infty i\, \psi_S(z_6'(t))\, e^{\pi i u z_6'(t)}\, dt, \qquad z_6'(t) = it,$$

which is $-2$ times the integral of $\psi_S(z) e^{\pi i u z}$ over the ray from $i$ to $i\infty$
[CKMRV, proof of Lemma 3.1], with $\psi_S$ extended by $0$ off $\mathbb{H}$ (`ψS₂₄'`). The integral
over $[1, \infty)$ is a Lebesgue (Bochner) integral, taken to be $0$ when the integrand is not
integrable. -/
@[expose] public def J₆' (u : ℝ) : ℂ :=
  -2 * ∫ t in Ici (1 : ℝ), I * ψS₂₄' (z₆' t) * cexp (π * I * u * (z₆' t))

/-- The radial profile of the $-1$ Fourier eigenfunction $b$ of [CKMRV, proof of Lemma 3.1], as a
function of $u = \lVert x \rVert^2$: for real $u$,
$b_{24}'(u) = J_1'(u) + J_2'(u) + J_3'(u) + J_4'(u) + J_5'(u) + J_6'(u)$. -/
@[expose] public def b₂₄' (u : ℝ) : ℂ := J₁' u + J₂' u + J₃' u + J₄' u + J₅' u + J₆' u

end MathlibExt.Geometry.SpherePacking.Dim24.b.RealIntegrals

end
