/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.SubdiffusiveTumour
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Support

/-! # Regression tests for the fractional mechanically coupled tumour model -/

open Domains.Biology.PopulationDynamics.SubdiffusiveTumour
open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.PDE.CylinderSobolev
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace DomainsTest.Biology.PopulationDynamics.SubdiffusiveTumour

private def coefficients : Model where
  Ω := univ
  Γu := ∅
  Γψ := ∅
  T := 1
  α := 1 / 2
  G := 2
  ν := 1 / 4
  c := 20
  coupling := 3
  Nφ := 2
  Pφ := 5
  Nψ := 7
  Nχ := 11
  Pχ := 13
  Mφ := fun _ => 1
  Mψ := fun _ => 2
  Mχ := fun _ => 3
  M₀ := 1
  Mmax := 3
  f := fun φ ψ => φ + 2 * ψ
  g := fun φ χ => 3 * φ + χ
  Cf := 1
  Cg := 1

-- This coefficient fixture is for algebra, not a witness of Model.Assumptions: its
-- unbounded uptake functions and unbounded domain intentionally fail those hypotheses.

example : coefficients.tumourReaction 2 3 7 = -49 := by
  norm_num [Model.tumourReaction, coefficients]

example : coefficients.nutrientReaction 100 2 3 = 44 := by
  norm_num [Model.nutrientReaction, coefficients]

example : coefficients.chemotherapyReaction 200 2 7 = -46 := by
  norm_num [Model.chemotherapyReaction, coefficients]

-- The two uptake channels must not be interchanged, and chemotherapy degradation is
-- present even when the uptake function vanishes.
example : coefficients.tumourReaction 2 3 7 ≠ coefficients.tumourReaction 2 7 3 := by
  norm_num [Model.tumourReaction, coefficients]

example : ({ coefficients with g := fun _ _ => 0 } : Model).chemotherapyReaction 0 2 7 = -77 := by
  norm_num [Model.chemotherapyReaction, coefficients]

private def gradient : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]

example : symmetricGradient gradient 0 1 = 5 / 2 := by
  norm_num [symmetricGradient, gradient]

example : gradientDivergence gradient = 5 := by
  norm_num [gradientDivergence, gradient, Fin.sum_univ_two]

example : coefficients.stress 2 gradient 0 1 = 10 := by
  norm_num [Model.stress, symmetricGradient, gradient, coefficients]

example : coefficients.stress 2 gradient 0 0 = 20 := by
  norm_num [Model.stress, symmetricGradient, gradientDivergence, gradient, coefficients,
    Fin.sum_univ_two]

example : coefficients.stress 2 gradient 1 1 = 32 := by
  norm_num [Model.stress, symmetricGradient, gradientDivergence, gradient, coefficients,
    Fin.sum_univ_two]

example (α : ℝ) (φ₀ : Space → ℝ) (t : ℝ) (x : Space) :
    initialConvolution α φ₀ (fun _ => φ₀) t x = 0 := by simp

example (α : ℝ) (φ₀ : Space → ℝ) (φ : ℝ → Space → ℝ) (x : Space) :
    initialConvolution α φ₀ φ 0 x = 0 := by simp

example (β t : ℝ) (ht : t ≤ 0) : fractionalKernel β t = 0 := by
  simp [fractionalKernel, not_lt.mpr ht]

private lemma zero_gradient (Ω : Set Space) : HasSpatialGradient Ω 0 0 :=
  ⟨MemLp.zero, fun _i => ⟨MemLp.zero, isWeakDerivOn_zero Ω _⟩⟩

private lemma zero_trace (Ω : Set Space) : HasSobolevTrace Ω 0 0 := by
  refine ⟨memSobolevOn_zero 1 2 Ω, MemLp.zero, fun _ => 0, ?_, ?_, ?_⟩
  · intro n
    exact ⟨contDiff_const, HasCompactSupport.zero⟩
  · simp
  · simp

private lemma zero_dirichlet (Ω Γ : Set Space) : HasZeroSobolevTrace Ω Γ 0 :=
  ⟨0, zero_trace Ω, ae_of_all _ fun _ => rfl⟩

private lemma zero_l2_continuous (T : ℝ) (Ω : Set Space) : IsL2Continuous T Ω 0 := by
  refine ⟨fun _ _ => MemLp.zero, ?_⟩
  intro t ht
  simpa only [Pi.zero_apply, sub_self, eLpNorm_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) (𝓝[Icc 0 T] t) (𝓝 0))

private lemma zero_dual (T : ℝ) (Ω Γ : Set Space) :
    HasWeakDualTimeDerivative T Ω Γ 0 := by
  refine ⟨0, ?_⟩
  intro η hη htrace
  simp

private lemma zero_fractional (T α : ℝ) (Ω : Set Space) :
    HasFractionalTimeDerivative T Ω α 0 0 0 := by
  refine ⟨MemLp.zero, MemLp.zero, 0, MemLp.zero, zero_l2_continuous T Ω,
    ae_of_all _ fun _ => rfl, ?_, isWeakTimeDerivOn_zero T Ω⟩
  exact ae_of_all _ fun y => by simp [Function.uncurry, initialConvolution]

example (Ω : Set Space) : HasSpatialGradient Ω 0 0 := zero_gradient Ω
example (Ω : Set Space) : HasSobolevTrace Ω 0 0 := zero_trace Ω
example (Ω Γ : Set Space) : HasZeroSobolevTrace Ω Γ 0 := zero_dirichlet Ω Γ
example (T : ℝ) (Ω : Set Space) : IsL2Continuous T Ω 0 := zero_l2_continuous T Ω
example (T : ℝ) (Ω Γ : Set Space) : HasWeakDualTimeDerivative T Ω Γ 0 := zero_dual T Ω Γ

-- A rough representative is not required to have a pointwise tumour initial value:
-- the convolution of a constant profile is zero at every time, for every fractional order.
example (T α : ℝ) (Ω : Set Space) : HasFractionalTimeDerivative T Ω α 0 0 0 :=
  zero_fractional T α Ω

private def zeroData : Data where
  φ₀ := 0
  ψ₀ := 0
  χ₀ := 0
  Sψ := 0
  Sχ := 0
  ψb := 0
  χb := 0

private def zeroState : State where
  φ := 0
  μ := 0
  u := 0
  ψ := 0
  χ := 0

example (P : Model) : zeroData.Admissible P := by
  exact ⟨MemLp.zero, MemLp.zero, MemLp.zero, MemLp.zero, MemLp.zero, MemLp.zero, MemLp.zero⟩

-- This tests the entire weak system, not a definition of a desired solution: for any
-- geometry and positive physical coefficients, zero sources and zero uptake permit all
-- five zero fields, including fractional and mixed-boundary conditions.
example (P : Model) (hf : P.f = 0) (hg : P.g = 0) :
    P.IsWeakSolution zeroData zeroState := by
  have hreg : P.Regularity zeroState := by
    refine ⟨MemLp.zero, memLqSobolev_zero 2 1 2 P.T P.Ω,
      memLqSobolev_zero 2 1 2 P.T P.Ω, memLqSobolev_zero 2 1 2 P.T P.Ω, ?_, ?_,
      zero_l2_continuous P.T P.Ω, zero_l2_continuous P.T P.Ω,
      zero_dual P.T P.Ω P.Γψ, zero_dual P.T P.Ω P.Γψ⟩
    · intro i
      convert memLqSobolev_zero 2 1 2 P.T P.Ω using 1; ext; simp [zeroState]
    · refine ae_of_all _ fun t => ⟨zero_dirichlet P.Ω P.Γψ, zero_dirichlet P.Ω P.Γψ, ?_⟩
      intro i
      convert zero_dirichlet P.Ω P.Γu using 1; ext; simp [zeroState]
  refine ⟨hreg, ae_of_all _ fun _ => rfl, ae_of_all _ fun _ => rfl,
    0, 0, 0, 0, 0, zero_fractional P.T P.α P.Ω, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => ⟨MemLp.zero, MemLp.zero, MemLp.zero, fun j => MemLp.zero⟩
  · refine ae_of_all _ fun t => ⟨zero_gradient P.Ω, zero_gradient P.Ω, zero_gradient P.Ω, ?_⟩
    intro i
    convert zero_gradient P.Ω using 1; ext; simp [zeroState]
  · simp [zeroState, gradientDivergence]
  · intro v Dv hv η hη
    simp [zeroState, Model.tumourReaction, hf, hg]
  · intro v Dv hv η hη
    simp [zeroState, symmetricGradient, gradientDivergence]
  · intro v b Dv hv hb hz η hη
    simp [zeroState, zeroData, Model.nutrientReaction, hf]
  · intro v b Dv hv hb hz η hη
    simp [zeroState, zeroData, Model.chemotherapyReaction, hg]

-- The repaired source-domain convention is a real hypothesis: disconnected regions
-- cannot satisfy the model's assumptions, even if their boundary pieces have positive length.
example (P : Model) (hP : P.Assumptions) : IsConnected P.Ω := hP.2.1

example (P : Model) (hdisconnected : ¬ IsConnected P.Ω) : ¬ P.Assumptions := by
  intro hP
  exact hdisconnected hP.2.1

end DomainsTest.Biology.PopulationDynamics.SubdiffusiveTumour
