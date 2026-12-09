/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import MathlibExt.Geometry.Manifold.IntegralCurve.MaximalFlowDomain

/-!
# Tests for the domain of the maximal flow

The zero field and a smooth bump field on `ℝ` are complete by the compact-support criterion;
the other examples instantiate the results for a general `C¹` field.
-/

@[expose] public section

open Set
open scoped Manifold

namespace MathlibExtTest.Geometry.Manifold.IntegralCurve.MaximalFlowDomain

/-- The zero vector field on `ℝ`, seen as a manifold modelled on itself. -/
noncomputable def zeroVectorField : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x := fun _ ↦ 0

theorem zeroVectorField_cmdiff :
    CMDiff 1 (fun x ↦ (⟨x, zeroVectorField x⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
  Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)

-- The zero field has compact support, so its maximal integral curves are defined on `ℝ`.
example (p : ℝ) : maximalMIntegralCurveDomain zeroVectorField p = univ :=
  maximalMIntegralCurveDomain_eq_univ_of_hasCompactSupport zeroVectorField_cmdiff
    (HasCompactSupport.zero (α := ℝ) (β := ℝ)) p

/-- A smooth bump function on `ℝ`, equal to `1` on `[-1, 1]` and vanishing outside `(-2, 2)`. -/
noncomputable def supportBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The compactly supported, non-zero smooth vector field on `ℝ` given by `supportBump`. -/
noncomputable def bumpField : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x := fun x ↦ supportBump x

theorem bumpField_cmdiff : CMDiff 1 (fun x ↦ (⟨x, bumpField x⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
  intro x
  rw [Bundle.contMDiffAt_section_iff]
  simp only [trivializationAt_model_space_apply, bumpField]
  exact (supportBump.contDiff (n := 1)).contMDiff.contMDiffAt

-- The bump field has compact support, so its maximal integral curves are defined on `ℝ`.
example (p : ℝ) : maximalMIntegralCurveDomain bumpField p = univ :=
  maximalMIntegralCurveDomain_eq_univ_of_hasCompactSupport bumpField_cmdiff
    supportBump.hasCompactSupport p

-- It is not the zero field.
example : supportBump 0 = 1 :=
  supportBump.one_of_mem_closedBall (by simp [supportBump])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [BoundarylessManifold I M] {v : (x : M) → TangentSpace I x}

-- The flow domain is open and the flow is continuous on it.
example (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    IsOpen (maximalMFlowDomain v) ∧ ContinuousOn (maximalMFlow v) (maximalMFlowDomain v) :=
  ⟨isOpen_maximalMFlowDomain hv, continuousOn_maximalMFlow hv⟩

-- For a fixed time `t`, the points whose maximal integral curve reaches time `t` form an open set.
example (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (t : ℝ) :
    IsOpen {p : M | (t, p) ∈ maximalMFlowDomain v} :=
  (isOpen_maximalMFlowDomain hv).preimage (continuous_const.prodMk continuous_id)

-- A common existence time on a compact set.
example (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {K : Set M} (hK : IsCompact K) :
    ∃ ε > 0, ∀ x ∈ K, Ioo (-ε) ε ⊆ maximalMIntegralCurveDomain v x :=
  exists_pos_forall_Ioo_subset_maximalMIntegralCurveDomain hv hK

-- A maximal integral curve that stays in a compact set after time `0` is defined for all
-- positive times.
example (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {p : M} {K : Set M}
    (hK : IsCompact K)
    (hstay : ∀ t ∈ maximalMIntegralCurveDomain v p, 0 ≤ t → maximalMIntegralCurve v p t ∈ K) :
    ¬ BddAbove (maximalMIntegralCurveDomain v p) := fun hbdd ↦ by
  obtain ⟨t, ht, ht0, htK⟩ := exists_ge_maximalMIntegralCurve_notMem_of_bddAbove hv hK hbdd
    (zero_mem_maximalMIntegralCurveDomain_of_contMDiffAt (hv p))
  exact htK (hstay t ht ht0)

-- The same backward in time.
example (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {p : M} {K : Set M}
    (hK : IsCompact K)
    (hstay : ∀ t ∈ maximalMIntegralCurveDomain v p, t ≤ 0 → maximalMIntegralCurve v p t ∈ K) :
    ¬ BddBelow (maximalMIntegralCurveDomain v p) := fun hbdd ↦ by
  obtain ⟨t, ht, ht0, htK⟩ := exists_le_maximalMIntegralCurve_notMem_of_bddBelow hv hK hbdd
    (zero_mem_maximalMIntegralCurveDomain_of_contMDiffAt (hv p))
  exact htK (hstay t ht ht0)

-- On a compact manifold the flow is defined on all of `ℝ × M`.
example [CompactSpace M] (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    maximalMFlowDomain v = univ :=
  maximalMFlowDomain_eq_univ_of_compactSpace hv

end MathlibExtTest.Geometry.Manifold.IntegralCurve.MaximalFlowDomain
