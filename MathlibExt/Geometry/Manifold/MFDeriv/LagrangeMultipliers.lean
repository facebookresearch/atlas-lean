/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Fermat's theorem and Lagrange multipliers on manifolds

Let `M` be a real manifold modelled on `I : ModelWithCorners ℝ E H`, possibly with boundary or
corners, and let `x₀` be an interior point of `M` (`I.IsInteriorPoint x₀`; every point of a
manifold without boundary is one).

* **Fermat's theorem.** If `f : M → ℝ` has a local minimum or maximum at `x₀`, then its manifold
  derivative `mfderiv I 𝓘(ℝ) f x₀` vanishes (`IsLocalMin.mfderiv_eq_zero`,
  `IsLocalMax.mfderiv_eq_zero`, `IsLocalExtr.mfderiv_eq_zero`). No differentiability is assumed:
  `mfderiv` is zero at points where `f` is not differentiable.
* **Lagrange multipliers.** Assume moreover that `E` is complete. If `f` and finitely many
  constraint functions `φ i : M → ℝ` are `C¹` at `x₀` and `f` has a local extremum at `x₀` among
  the points `x` with `φ i x = φ i x₀` for all `i`, then the derivatives at `x₀` of `f` and the
  `φ i` are linearly dependent (`IsLocalExtrOn.exists_multipliers_of_contMDiffAt`). When the
  derivatives of the `φ i` are linearly independent, the derivative of `f` is a linear
  combination of them
  (`IsLocalExtrOn.exists_eq_sum_smul_mfderiv_of_linearIndependent`), and for a single
  constraint with nonzero derivative it is a multiple of the derivative of the constraint
  (`IsLocalExtrOn.exists_eq_smul_mfderiv`).

Both results are reduced to the normed-space statements `IsLocalMin.hasFDerivAt_eq_zero` and
`IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt` through the extended chart at `x₀`. At an
interior point, `range I` is a neighbourhood of the image of `x₀` in the model space, so the
derivatives within `range I` that define `mfderiv` are ordinary derivatives there.

The interior hypothesis cannot be dropped: on the closed half-line `EuclideanHalfSpace 1`, the
coordinate function has a local minimum at the boundary point `0` and a nonzero derivative there
(see the tests).

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Proposition A.29, whose
  hypersurface is described here as a level set `{x | φ x = φ x₀}` of a function with nonzero
  derivative at an interior point (`IsLocalExtrOn.exists_eq_smul_mfderiv`).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Function
open scoped Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {x₀ : M}

/-- At an interior point, a map with a manifold derivative has, when read in the extended chart,
the same derivative in the ordinary sense. -/
private theorem hasFDerivAt_comp_extChartAt_symm (hx : I.IsInteriorPoint x₀)
    (hf : MDifferentiableAt I 𝓘(ℝ) f x₀) :
    HasFDerivAt (f ∘ (extChartAt I x₀).symm) (mfderiv I 𝓘(ℝ) f x₀) (extChartAt I x₀ x₀) := by
  have h := hf.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    id_comp] at h
  exact h.hasFDerivAt (range_mem_nhds_isInteriorPoint hx)

/-- The inverse of the extended chart at `x₀` tends to `𝓝[s] x₀` along the neighbourhoods of the
image of `x₀` within the preimage of `s`. -/
private theorem tendsto_extChartAt_symm_nhdsWithin (s : Set M) :
    Tendsto (extChartAt I x₀).symm (𝓝[(extChartAt I x₀).symm ⁻¹' s] (extChartAt I x₀ x₀))
      (𝓝[s] x₀) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin⟩
  have h := (continuousAt_extChartAt_symm (I := I) x₀).tendsto
  rw [extChartAt_to_inv] at h
  exact h.mono_left nhdsWithin_le_nhds

private theorem tendsto_extChartAt_symm_nhds :
    Tendsto (extChartAt I x₀).symm (𝓝 (extChartAt I x₀ x₀)) (𝓝 x₀) := by
  have h := (continuousAt_extChartAt_symm (I := I) x₀).tendsto
  rwa [extChartAt_to_inv] at h

/-- **Fermat's theorem** on a manifold: if `f : M → ℝ` has a local minimum at an interior point
`x₀` of a real manifold `M` (possibly with boundary or corners), then
`mfderiv I 𝓘(ℝ) f x₀ = 0`. No differentiability of `f` is assumed: `mfderiv` is `0` at points
where `f` is not differentiable. -/
theorem IsLocalMin.mfderiv_eq_zero (h : IsLocalMin f x₀) (hx : I.IsInteriorPoint x₀) :
    mfderiv I 𝓘(ℝ) f x₀ = 0 := by
  by_cases hf : MDifferentiableAt I 𝓘(ℝ) f x₀
  · have hmin : IsLocalMin (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x₀) :=
      IsMinFilter.comp_of_tendsto (by rwa [extChartAt_to_inv]) tendsto_extChartAt_symm_nhds
    exact hmin.hasFDerivAt_eq_zero (hasFDerivAt_comp_extChartAt_symm hx hf)
  · exact mfderiv_zero_of_not_mdifferentiableAt hf

/-- **Fermat's theorem** on a manifold: if `f : M → ℝ` has a local maximum at an interior point
`x₀` of a real manifold `M` (possibly with boundary or corners), then
`mfderiv I 𝓘(ℝ) f x₀ = 0`. No differentiability of `f` is assumed: `mfderiv` is `0` at points
where `f` is not differentiable. -/
theorem IsLocalMax.mfderiv_eq_zero (h : IsLocalMax f x₀) (hx : I.IsInteriorPoint x₀) :
    mfderiv I 𝓘(ℝ) f x₀ = 0 := by
  by_cases hf : MDifferentiableAt I 𝓘(ℝ) f x₀
  · have hmax : IsLocalMax (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x₀) :=
      IsMaxFilter.comp_of_tendsto (by rwa [extChartAt_to_inv]) tendsto_extChartAt_symm_nhds
    exact hmax.hasFDerivAt_eq_zero (hasFDerivAt_comp_extChartAt_symm hx hf)
  · exact mfderiv_zero_of_not_mdifferentiableAt hf

/-- **Fermat's theorem** on a manifold: if `f : M → ℝ` has a local extremum at an interior point
`x₀` of a real manifold `M` (possibly with boundary or corners), then
`mfderiv I 𝓘(ℝ) f x₀ = 0`. No differentiability of `f` is assumed: `mfderiv` is `0` at points
where `f` is not differentiable. -/
theorem IsLocalExtr.mfderiv_eq_zero (h : IsLocalExtr f x₀) (hx : I.IsInteriorPoint x₀) :
    mfderiv I 𝓘(ℝ) f x₀ = 0 :=
  h.elim (fun h ↦ h.mfderiv_eq_zero hx) fun h ↦ h.mfderiv_eq_zero hx

/-- If `∑ i, Λ i • L i + Λ₀ • L₀ = 0` with `(Λ, Λ₀) ≠ 0` and the `L i` are linearly independent,
then `L₀` is a linear combination of the `L i`. -/
private theorem exists_eq_sum_smul_of_linearIndependent {V ι : Type*} [AddCommGroup V]
    [Module ℝ V] [Fintype ι] (L : ι → V) (L₀ : V) (hind : LinearIndependent ℝ L) {Λ : ι → ℝ}
    {Λ₀ : ℝ} (hne : (Λ, Λ₀) ≠ 0) (hsum : ∑ i, Λ i • L i + Λ₀ • L₀ = 0) :
    ∃ Λ' : ι → ℝ, L₀ = ∑ i, Λ' i • L i := by
  have hΛ₀ : Λ₀ ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hsum
    have hΛ : Λ = 0 := funext (Fintype.linearIndependent_iff.mp hind Λ hsum)
    exact hne (by simp [hΛ])
  refine ⟨fun i ↦ -Λ₀⁻¹ * Λ i, ?_⟩
  have h : L₀ = -Λ₀⁻¹ • ∑ i, Λ i • L i := by
    have h1 : Λ₀ • L₀ = -∑ i, Λ i • L i := eq_neg_of_add_eq_zero_right hsum
    rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hΛ₀, one_smul]
  rw [h, Finset.smul_sum]
  simp only [smul_smul]

section Lagrange

variable [CompleteSpace E]

omit [CompleteSpace E] in
/-- At an interior point, a `C¹` map read in the extended chart is strictly differentiable, with
derivative its manifold derivative. -/
private theorem hasStrictFDerivAt_comp_extChartAt_symm {g : M → ℝ} (hx : I.IsInteriorPoint x₀)
    (hg : ContMDiffAt I 𝓘(ℝ) 1 g x₀) :
    HasStrictFDerivAt (g ∘ (extChartAt I x₀).symm) (mfderiv I 𝓘(ℝ) g x₀)
      (extChartAt I x₀ x₀) := by
  have hcd := (contMDiffAt_iff.mp hg).2
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp] at hcd
  exact (hcd.contDiffAt (range_mem_nhds_isInteriorPoint hx)).hasStrictFDerivAt
    (hasFDerivAt_comp_extChartAt_symm hx (hg.mdifferentiableAt one_ne_zero)) one_ne_zero

/-- **Lagrange multipliers** on a manifold. Let `x₀` be an interior point of a real manifold `M`
modelled on a complete real normed space `E` (possibly with boundary or corners), and let
`f : M → ℝ` and a finite family `φ : ι → M → ℝ` be `C¹` at `x₀`. If `f` has a local extremum at
`x₀` on the set `{x | ∀ i, φ i x = φ i x₀}`, then there are real numbers `Λ i` and `Λ₀`, not all
zero, with `∑ i, Λ i • mfderiv I 𝓘(ℝ) (φ i) x₀ + Λ₀ • mfderiv I 𝓘(ℝ) f x₀ = 0`. -/
theorem IsLocalExtrOn.exists_multipliers_of_contMDiffAt {ι : Type*} [Fintype ι]
    {φ : ι → M → ℝ} (hextr : IsLocalExtrOn f {x | ∀ i, φ i x = φ i x₀} x₀)
    (hx : I.IsInteriorPoint x₀) (hf : ContMDiffAt I 𝓘(ℝ) 1 f x₀)
    (hφ : ∀ i, ContMDiffAt I 𝓘(ℝ) 1 (φ i) x₀) :
    ∃ (Λ : ι → ℝ) (Λ₀ : ℝ), (Λ, Λ₀) ≠ 0 ∧
      (∑ i, Λ i • (mfderiv I 𝓘(ℝ) (φ i) x₀ : E →L[ℝ] ℝ)) +
        Λ₀ • (mfderiv I 𝓘(ℝ) f x₀ : E →L[ℝ] ℝ) = 0 := by
  set e := extChartAt I x₀
  have hset : e.symm ⁻¹' {x | ∀ i, φ i x = φ i x₀} =
      {y | ∀ i, (φ i ∘ e.symm) y = (φ i ∘ e.symm) (e x₀)} := by
    ext y
    simp [e]
  have hextr' : IsLocalExtrOn (f ∘ e.symm) {y | ∀ i, (φ i ∘ e.symm) y = (φ i ∘ e.symm) (e x₀)}
      (e x₀) := by
    rw [← hset]
    exact IsExtrFilter.comp_of_tendsto (by rwa [extChartAt_to_inv])
      (tendsto_extChartAt_symm_nhdsWithin _)
  exact hextr'.exists_multipliers_of_hasStrictFDerivAt
    (fun i ↦ hasStrictFDerivAt_comp_extChartAt_symm hx (hφ i))
    (hasStrictFDerivAt_comp_extChartAt_symm hx hf)

/-- **Lagrange multipliers** on a manifold, for independent constraints. Let `x₀` be an interior
point of a real manifold `M` modelled on a complete real normed space `E` (possibly with boundary
or corners), and let `f : M → ℝ` and a finite family `φ : ι → M → ℝ` be `C¹` at `x₀`, with
linearly independent derivatives `mfderiv I 𝓘(ℝ) (φ i) x₀`. If `f` has a local extremum at `x₀`
on the set `{x | ∀ i, φ i x = φ i x₀}`, then
`mfderiv I 𝓘(ℝ) f x₀ = ∑ i, Λ i • mfderiv I 𝓘(ℝ) (φ i) x₀` for some real numbers `Λ i`. -/
theorem IsLocalExtrOn.exists_eq_sum_smul_mfderiv_of_linearIndependent {ι : Type*} [Fintype ι]
    {φ : ι → M → ℝ} (hextr : IsLocalExtrOn f {x | ∀ i, φ i x = φ i x₀} x₀)
    (hx : I.IsInteriorPoint x₀) (hf : ContMDiffAt I 𝓘(ℝ) 1 f x₀)
    (hφ : ∀ i, ContMDiffAt I 𝓘(ℝ) 1 (φ i) x₀)
    (hind : LinearIndependent ℝ (M := E →L[ℝ] ℝ) fun i ↦ mfderiv I 𝓘(ℝ) (φ i) x₀) :
    ∃ Λ : ι → ℝ, (mfderiv I 𝓘(ℝ) f x₀ : E →L[ℝ] ℝ) =
      ∑ i, Λ i • (mfderiv I 𝓘(ℝ) (φ i) x₀ : E →L[ℝ] ℝ) := by
  obtain ⟨Λ, Λ₀, hne, hsum⟩ := hextr.exists_multipliers_of_contMDiffAt hx hf hφ
  exact exists_eq_sum_smul_of_linearIndependent _ _ hind hne hsum

/-- **Lagrange multipliers** on a manifold, for a single constraint. Let `x₀` be an interior point
of a real manifold `M` modelled on a complete real normed space `E` (possibly with boundary or
corners), and let `f, φ : M → ℝ` be `C¹` at `x₀` with `mfderiv I 𝓘(ℝ) φ x₀ ≠ 0`. If `f` has a
local extremum at `x₀` on the level set `{x | φ x = φ x₀}`, then
`mfderiv I 𝓘(ℝ) f x₀ = λ • mfderiv I 𝓘(ℝ) φ x₀` for some real `λ`. -/
theorem IsLocalExtrOn.exists_eq_smul_mfderiv {φ : M → ℝ}
    (hextr : IsLocalExtrOn f {x | φ x = φ x₀} x₀) (hx : I.IsInteriorPoint x₀)
    (hf : ContMDiffAt I 𝓘(ℝ) 1 f x₀) (hφ : ContMDiffAt I 𝓘(ℝ) 1 φ x₀)
    (hφ0 : (mfderiv I 𝓘(ℝ) φ x₀ : E →L[ℝ] ℝ) ≠ 0) :
    ∃ c : ℝ, (mfderiv I 𝓘(ℝ) f x₀ : E →L[ℝ] ℝ) = c • (mfderiv I 𝓘(ℝ) φ x₀ : E →L[ℝ] ℝ) := by
  have hset : {x | ∀ _ : Unit, φ x = φ x₀} = {x | φ x = φ x₀} := by
    ext x
    simp
  have hextr' : IsLocalExtrOn f {x | ∀ _ : Unit, φ x = φ x₀} x₀ := by
    rwa [hset]
  obtain ⟨Λ, hΛ⟩ := IsLocalExtrOn.exists_eq_sum_smul_mfderiv_of_linearIndependent
    (φ := fun _ : Unit ↦ φ) hextr' hx hf (fun _ ↦ hφ) (linearIndependent_unique_iff.mpr hφ0)
  refine ⟨Λ (), hΛ.trans ?_⟩
  exact Fintype.sum_unique (fun i : Unit ↦ Λ i • (mfderiv I 𝓘(ℝ) φ x₀ : E →L[ℝ] ℝ))

end Lagrange
