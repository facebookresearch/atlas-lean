/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.CStarAlgebra.CrossedProduct.FullToCanonicalReducedAlgebra
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Data.ZMod.Basic

/-!
# A concrete coefficient in the canonical reduced counting crossed product

Use the actual two-element group, counting Haar measure and trivial scalar
coefficient action. An identity-supported nonreal coefficient is integrated in
the chosen faithful canonical Hilbert representation, then mapped from the
actual maximal completion into the canonical reduced operator closure.
-/

noncomputable section
open MeasureTheory
open scoped CStarAlgebra CompactlySupported

namespace MathlibExtTest.CanonicalReducedConsumer

private abbrev G := Multiplicative (ZMod 2)
local instance : TopologicalSpace G := ⊥
local instance : DiscreteTopology G := ⟨rfl⟩
local instance : Fintype G := inferInstanceAs (Fintype (ZMod 2))
local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩
local instance : IsTopologicalGroup G where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

-- Counting measure gives mass one to each of the two group elements.
local instance : (Measure.count : Measure G).IsHaarMeasure := by
  refine Measure.isHaarMeasure_of_isCompact_nonempty_interior Measure.count
    ({(1 : G)} : Set G) (Set.finite_singleton _).isCompact ?_ ?_ ?_
  · have hopen : IsOpen ({(1 : G)} : Set G) := isOpen_discrete _
    simpa only [hopen.interior_eq] using Set.singleton_nonempty (1 : G)
  · simp
  · simp

private abbrev μ : Measure G := Measure.count
private abbrev action := PointNormCStarAction.trivial G ℂ
private def flip : G := Multiplicative.ofAdd (1 : ZMod 2)
private theorem flip_ne_one : flip ≠ (1 : G) := by decide
private theorem flip_mul_flip : flip * flip = (1 : G) := by decide
private theorem two_cases : ∀ g : G, g = 1 ∨ g = flip := by decide


private abbrev K := PointNormCStarAction.CanonicalRegularSpace (A := ℂ) μ
private abbrev pair := PointNormCStarAction.canonicalRegularCovariantRepresentation μ action

private def coefficientCc : C_c(G, ℂ) where
  toFun g := if g = 1 then 1 + Complex.I else 0
  continuous_toFun := continuous_of_discreteTopology
  hasCompactSupport' := HasCompactSupport.of_compactSpace _

private def coefficient : HaarTwistedCore.Carrier μ action :=
  HaarTwistedCore.fromCc μ action coefficientCc

private theorem coefficient_apply (g : G) :
    coefficient g = if g = 1 then 1 + Complex.I else 0 := rfl

private theorem regular_integrated_eq :
    PointNormCStarAction.canonicalRegularIntegratedHom μ action coefficient =
      pair.algebra (1 + Complex.I) := by
  classical
  apply ContinuousLinearMap.ext
  intro ξ
  rw [show PointNormCStarAction.canonicalRegularIntegratedHom μ action =
    CovariantRepresentation.haarIntegratedHom μ pair from rfl,
    CovariantRepresentation.haarIntegratedHom_apply_vector, integral_count]
  have huniv : (Finset.univ : Finset G) = {1, flip} := by
    apply Finset.ext
    intro g
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact two_cases g
  rw [huniv]
  have h1 : (1 : G) ∉ ({flip} : Finset G) := by
    simpa only [Finset.mem_singleton] using Ne.symm flip_ne_one
  rw [Finset.sum_insert h1, Finset.sum_singleton]
  simp [coefficient_apply, flip_ne_one]

example :
    NonUnitalCStarAlgebra (PointNormCStarAction.CanonicalReducedAlgebra μ action) :=
  inferInstance

example :
    PointNormCStarAction.canonicalReducedAlgebraInclusion μ action
      (PointNormCStarAction.toCanonicalReducedAlgebra μ action coefficient) =
        pair.algebra (1 + Complex.I) := by
  rw [PointNormCStarAction.toCanonicalReducedAlgebra_apply, regular_integrated_eq]

example :
    ‖PointNormCStarAction.toCanonicalReducedAlgebra μ action coefficient‖ =
      ‖pair.algebra (1 + Complex.I)‖ := by
  rw [PointNormCStarAction.norm_toCanonicalReducedAlgebra,
    PointNormCStarAction.canonicalRegularSeminorm_apply, regular_integrated_eq]

example :
    ‖PointNormCStarAction.toCanonicalReducedAlgebra μ action coefficient‖ ≤
      HaarTwistedCore.maximalCStarSeminorm μ action coefficient :=
  PointNormCStarAction.norm_toCanonicalReducedAlgebra_le_full μ action coefficient

local instance : NonUnitalCStarAlgebra (HaarTwistedCore.FullCovariantCompletion μ action) :=
  HaarTwistedCore.fullCovariantCompletionCStarAlgebra μ action

example :
    PointNormCStarAction.fullToCanonicalReducedAlgebra μ action
      (HaarTwistedCore.toFullCovariantCompletion μ action coefficient) =
        PointNormCStarAction.toCanonicalReducedAlgebra μ action coefficient :=
  PointNormCStarAction.fullToCanonicalReducedAlgebra_apply μ action coefficient

example :
    PointNormCStarAction.canonicalReducedAlgebraInclusion μ action
      (PointNormCStarAction.fullToCanonicalReducedAlgebra μ action
        (HaarTwistedCore.toFullCovariantCompletion μ action coefficient)) =
      pair.algebra (1 + Complex.I) := by
  rw [PointNormCStarAction.fullToCanonicalReducedAlgebra_apply,
    PointNormCStarAction.toCanonicalReducedAlgebra_apply, regular_integrated_eq]


private abbrev H := PointNormCStarAction.CanonicalCoefficientSpace ℂ

private def deltaContinuous (v : H) : C(G, H) :=
  ⟨fun g => if g = 1 then v else 0, continuous_of_discreteTopology⟩

private def deltaVector (v : H) : K := (deltaContinuous v).toLp 2 μ ℂ

private theorem deltaVector_apply (v : H) (g : G) :
    deltaVector v g = if g = 1 then v else 0 :=
  (Measure.ae_count_iff.mp
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (deltaContinuous v))) g

private theorem canonical_nonzero_vector :
    ∃ v : H, PointNormCStarAction.canonicalCoefficientRepresentation ℂ
      (1 + Complex.I) v ≠ 0 := by
  by_contra h
  have hz : PointNormCStarAction.canonicalCoefficientRepresentation ℂ (1 + Complex.I) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : PointNormCStarAction.canonicalCoefficientRepresentation ℂ
        (1 + Complex.I) v = 0 := by
      by_contra hv
      exact h ⟨v, hv⟩
    simpa only [zero_apply] using hv
  have ha := PointNormCStarAction.canonicalCoefficientRepresentation_injective ℂ
    (hz.trans (map_zero (PointNormCStarAction.canonicalCoefficientRepresentation ℂ)).symm)
  have hre := congrArg Complex.re ha
  simp at hre

private theorem reduced_operator_nonzero :
    ∃ ξ : K,
      (PointNormCStarAction.canonicalReducedAlgebraInclusion μ action
        (PointNormCStarAction.toCanonicalReducedAlgebra μ action coefficient)) ξ ≠ 0 := by
  obtain ⟨v, hv⟩ := canonical_nonzero_vector
  refine ⟨deltaVector v, ?_⟩
  rw [PointNormCStarAction.toCanonicalReducedAlgebra_apply, regular_integrated_eq]
  intro hz
  have hpoint := Measure.ae_count_iff.mp
    (PointNormCStarAction.canonicalRegularCoefficient_ae_eq μ action
      (1 + Complex.I) (deltaVector v)) (1 : G)
  have heval := congrArg (fun ξ : K => ξ (1 : G)) hz
  rw [hpoint] at heval
  dsimp only at heval
  rw [deltaVector_apply] at heval
  have hzero := Measure.ae_count_iff.mp (Lp.coeFn_zero H 2 μ) (1 : G)
  rw [hzero] at heval
  simp only [ite_true, PointNormCStarAction.trivial_apply] at heval
  exact hv heval

example :
    ∃ ξ : K,
      (PointNormCStarAction.canonicalReducedAlgebraInclusion μ action
        (PointNormCStarAction.toCanonicalReducedAlgebra μ action coefficient)) ξ ≠ 0 :=
  reduced_operator_nonzero

example : 0 < ‖PointNormCStarAction.toCanonicalReducedAlgebra μ action coefficient‖ := by
  apply norm_pos_iff.mpr
  intro hz
  obtain ⟨ξ, hξ⟩ := reduced_operator_nonzero
  apply hξ
  rw [hz, map_zero, zero_apply]

end MathlibExtTest.CanonicalReducedConsumer
