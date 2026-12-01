/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.IntegralCurve.Maximal

/-!
# Tests for maximal integral curves and the maximal flow

Examples on `ℝ`, seen as a manifold modelled on itself: the zero vector field, whose maximal
curves and flow are constant, and the constant field `1`, whose flow is `(t, p) ↦ p + t`; and
two examples checking the domain lemmas for general fields on normed and Banach spaces.
-/

@[expose] public section

open Set
open scoped Manifold

namespace MathlibExtTest.Geometry.Manifold.IntegralCurve.Maximal

/-- The zero vector field on `ℝ`, seen as a manifold modelled on itself. -/
noncomputable def zeroField : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x := fun _ ↦ 0

theorem zeroField_cmdiff :
    CMDiff 1 (fun x ↦ (⟨x, zeroField x⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
  Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)

-- For the zero field every constant curve is an integral curve, so the maximal domain is `ℝ`.
theorem maximalMIntegralCurveDomain_zeroField (p : ℝ) :
    maximalMIntegralCurveDomain zeroField p = univ :=
  eq_univ_of_univ_subset <| subset_maximalMIntegralCurveDomain isOpen_univ ordConnected_univ
    (mem_univ 0) rfl ((isMIntegralCurve_const (x := p) rfl).isMIntegralCurveOn univ)

-- The maximal curve of the zero field is constant.
theorem maximalMIntegralCurve_zeroField (p t : ℝ) : maximalMIntegralCurve zeroField p t = p :=
  eqOn_maximalMIntegralCurve zeroField_cmdiff isOpen_univ ordConnected_univ (mem_univ 0)
    (γ := fun _ ↦ p) rfl ((isMIntegralCurve_const rfl).isMIntegralCurveOn univ) (mem_univ t)

-- The maximal curve is an integral curve on its domain.
example (p : ℝ) : IsMIntegralCurveOn (maximalMIntegralCurve zeroField p) zeroField univ := by
  simpa [maximalMIntegralCurveDomain_zeroField] using
    isMIntegralCurveOn_maximalMIntegralCurve zeroField_cmdiff p

-- The maximal domain contains `0`, for any `C¹` field on a manifold modelled on a Banach space.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v : (x : E) → TangentSpace 𝓘(ℝ, E) x)
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) E))) (p : E) :
    (0 : ℝ) ∈ maximalMIntegralCurveDomain v p ∧ ((0 : ℝ), p) ∈ maximalMFlowDomain v :=
  ⟨zero_mem_maximalMIntegralCurveDomain_of_contMDiffAt hv.contMDiffAt,
    zero_mem_maximalMFlowDomain_of_contMDiffAt hv.contMDiffAt⟩

-- The domain is an open interval, whatever the field.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : (x : E) → TangentSpace 𝓘(ℝ, E) x) (p : E) :
    IsOpen (maximalMIntegralCurveDomain v p) ∧ (maximalMIntegralCurveDomain v p).OrdConnected :=
  ⟨isOpen_maximalMIntegralCurveDomain v p, ordConnected_maximalMIntegralCurveDomain v p⟩

-- The group law, the translation of domains and the inverse identities for the zero field.
example (p s t : ℝ) :
    maximalMFlow zeroField (t, maximalMFlow zeroField (s, p)) =
      maximalMFlow zeroField (t + s, p) :=
  maximalMFlow_add zeroField_cmdiff
    (by simp [mem_maximalMFlowDomain, maximalMIntegralCurveDomain_zeroField])
    (by simp [mem_maximalMFlowDomain, maximalMIntegralCurveDomain_zeroField])

example (p s : ℝ) :
    maximalMIntegralCurveDomain zeroField (maximalMIntegralCurve zeroField p s) =
      (· + s) ⁻¹' maximalMIntegralCurveDomain zeroField p :=
  maximalMIntegralCurveDomain_maximalMIntegralCurve zeroField_cmdiff
    (by simp [maximalMIntegralCurveDomain_zeroField])

example (t : ℝ) :
    BijOn (fun p ↦ maximalMFlow zeroField (t, p)) {p | (t, p) ∈ maximalMFlowDomain zeroField}
      {p | (-t, p) ∈ maximalMFlowDomain zeroField} :=
  bijOn_maximalMFlow zeroField_cmdiff t

example (t p : ℝ) : maximalMFlow zeroField (-t, maximalMFlow zeroField (t, p)) = p :=
  leftInvOn_maximalMFlow zeroField_cmdiff t
    (by simp [mem_maximalMFlowDomain, maximalMIntegralCurveDomain_zeroField])

-- Values of the flow: here it is the identity at every time.
example (t p : ℝ) : maximalMFlow zeroField (t, p) = p := by
  rw [maximalMFlow_apply, maximalMIntegralCurve_zeroField]

/-- The constant vector field `1` on `ℝ`. -/
noncomputable def oneField : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x := fun _ ↦ (1 : ℝ)

theorem oneField_cmdiff : CMDiff 1 (fun x ↦ (⟨x, oneField x⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
  intro x
  rw [Bundle.contMDiffAt_section_iff]
  simp only [trivializationAt_model_space_apply, oneField]
  exact contMDiffAt_const

theorem isMIntegralCurve_oneField (p : ℝ) : IsMIntegralCurve (fun t ↦ p + t) oneField :=
  fun t ↦ ((hasDerivAt_id t).const_add p).hasFDerivAt.hasMFDerivAt

-- For the field `1`, the maximal domain is `ℝ`, the flow domain is `ℝ × ℝ`, and the flow is
-- `(t, p) ↦ p + t`.
theorem maximalMIntegralCurveDomain_oneField (p : ℝ) :
    maximalMIntegralCurveDomain oneField p = univ :=
  eq_univ_of_univ_subset <| subset_maximalMIntegralCurveDomain isOpen_univ ordConnected_univ
    (mem_univ 0) (by simp) ((isMIntegralCurve_oneField p).isMIntegralCurveOn univ)

example : maximalMFlowDomain oneField = univ := by
  ext ⟨t, p⟩
  simp [mem_maximalMFlowDomain, maximalMIntegralCurveDomain_oneField]

theorem maximalMFlow_oneField (t p : ℝ) : maximalMFlow oneField (t, p) = p + t := by
  rw [maximalMFlow_apply]
  exact eqOn_maximalMIntegralCurve oneField_cmdiff isOpen_univ ordConnected_univ (mem_univ 0)
    (γ := fun s ↦ p + s) (by simp) ((isMIntegralCurve_oneField p).isMIntegralCurveOn univ)
    (mem_univ t)

-- The group law, checked against the explicit flow.
example (p s t : ℝ) :
    maximalMFlow oneField (t, maximalMFlow oneField (s, p)) = maximalMFlow oneField (t + s, p) :=
  maximalMFlow_add oneField_cmdiff
    (by simp [mem_maximalMFlowDomain, maximalMIntegralCurveDomain_oneField])
    (by simp [mem_maximalMFlowDomain, maximalMIntegralCurveDomain_oneField])

example (p s t : ℝ) : maximalMFlow oneField (t, maximalMFlow oneField (s, p)) = p + (t + s) := by
  rw [maximalMFlow_oneField, maximalMFlow_oneField]
  ring

end MathlibExtTest.Geometry.Manifold.IntegralCurve.Maximal
