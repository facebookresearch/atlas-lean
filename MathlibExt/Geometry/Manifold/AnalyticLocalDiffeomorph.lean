/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# An analytic function with nonzero derivative is a local biholomorphism

`AnalyticAt.isLocalDiffeomorphAt`: if $f : \mathbb{C} \to \mathbb{C}$ is analytic at $z$ with
$f'(z) \ne 0$, then $f$ is a local diffeomorphism of class $C^\omega$ at $z$ for the model `𝓘(ℂ)`,
in the sense of Mathlib's `IsLocalDiffeomorphAt`.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff Manifold

/-- **An analytic function with nonzero derivative is a local biholomorphism.** If
$f : \mathbb{C} \to \mathbb{C}$ is analytic at $z$ and $f'(z) \ne 0$, then $f$ is a local
diffeomorphism of class $C^\omega$ (a local biholomorphism) at $z$ for the model `𝓘(ℂ)`.

This is the holomorphic inverse function theorem in the language of manifolds. The proof restricts
the local homeomorphism given by the strict derivative to an open set on which $f$ is analytic with
nonzero derivative; there the inverse is complex differentiable, hence analytic. -/
theorem AnalyticAt.isLocalDiffeomorphAt {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hf' : deriv f z ≠ 0) : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω f z := by
  obtain ⟨U, hU, hUo, hzU⟩ := mem_nhds_iff.1
    (hf.eventually_analyticAt.and (hf.deriv.continuousAt.eventually_ne hf'))
  set e := (hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hf').toOpenPartialHomeomorph f
  set e' := e.restrOpen U hUo
  have hsrc : e'.source ⊆ U := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact Set.inter_subset_right
  have hcoe : (e' : ℂ → ℂ) = f := by
    simp [e', e, OpenPartialHomeomorph.coe_restrOpen]
  have h1 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e'.toPartialEquiv e'.toPartialEquiv.source := by
    rw [contMDiffOn_iff_contDiffOn]
    refine DifferentiableOn.contDiffOn (fun w hw ↦ ?_) e'.open_source
    have : (e'.toPartialEquiv : ℂ → ℂ) = f := hcoe
    rw [this]
    exact (hU (hsrc hw)).1.differentiableAt.differentiableWithinAt
  have h2 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e'.toPartialEquiv.invFun e'.toPartialEquiv.target := by
    rw [contMDiffOn_iff_contDiffOn]
    refine DifferentiableOn.contDiffOn (fun a ha ↦ ?_) e'.open_target
    have hs : e'.symm a ∈ e'.source := e'.map_target ha
    have hd : HasDerivAt e' (deriv f (e'.symm a)) (e'.symm a) := by
      rw [hcoe]
      exact (hU (hsrc hs)).1.differentiableAt.hasDerivAt
    exact (e'.hasDerivAt_symm ha (hU (hsrc hs)).2 hd).differentiableAt.differentiableWithinAt
  have hz : z ∈ e'.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _, hzU⟩
  have key := (PartialDiffeomorph.mk e'.toPartialEquiv e'.open_source e'.open_target h1
    h2).isLocalDiffeomorphAt _ _ _ hz
  convert key using 1
  exact hcoe.symm
