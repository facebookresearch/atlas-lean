/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.CStarAlgebra.CrossedProduct.HaarL1IntegratedForm
import MathlibExt.Analysis.CStarAlgebra.CrossedProduct.HaarMaximalIntegratedForm
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Data.ZMod.Basic

/-!
# A two-element Haar-integrated sign representation

A coefficient with value `1 + I` only at the nonidentity element integrates to
`-(1 + I)` in the sign representation. Its operator adjoint has value `-(1 - I)`.
-/

noncomputable section
open MeasureTheory
open scoped CStarAlgebra CompactlySupported

namespace MathlibExtTest.HaarIntegratedFormsConsumer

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

private abbrev action := PointNormCStarAction.trivial G ℂ
private def flip : G := Multiplicative.ofAdd (1 : ZMod 2)
private theorem flip_ne_one : flip ≠ (1 : G) := by decide
private theorem flip_mul_flip : flip * flip = (1 : G) := by decide
private theorem two_cases : ∀ g : G, g = 1 ∨ g = flip := by decide

private theorem star_negative_one :
    star (-1 : ℂ →L[ℂ] ℂ) = -(1 : ℂ →L[ℂ] ℂ) :=
  (star_neg (1 : ℂ →L[ℂ] ℂ)).trans
    (congrArg (fun T : ℂ →L[ℂ] ℂ => -T) (star_one (R := ℂ →L[ℂ] ℂ)))

private theorem negative_operator_sq : (-1 : ℂ →L[ℂ] ℂ) * (-1) = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  change -(-z) = z
  exact neg_neg z

private def negativeUnitary : unitary (ℂ →L[ℂ] ℂ) :=
  ⟨-1, by
    change star (-1 : ℂ →L[ℂ] ℂ) * (-1) = 1 ∧
      (-1 : ℂ →L[ℂ] ℂ) * star (-1) = 1
    constructor
    · rw [star_negative_one]
      exact negative_operator_sq
    · rw [star_negative_one]
      exact negative_operator_sq⟩

private theorem negativeUnitary_sq : negativeUnitary * negativeUnitary = 1 := by
  apply Subtype.ext
  change (-1 : ℂ →L[ℂ] ℂ) * (-1) = 1
  exact negative_operator_sq

private def signUnitary (g : G) : unitary (ℂ →L[ℂ] ℂ) :=
  if g = 1 then 1 else negativeUnitary

private def signRepresentation : StronglyContinuousUnitaryRepresentation G ℂ where
  toMonoidHom :=
    { toFun := signUnitary
      map_one' := by simp [signUnitary]
      map_mul' := by
        intro g h
        rcases two_cases g with rfl | rfl <;>
          rcases two_cases h with rfl | rfl <;>
            simp [signUnitary, flip_ne_one, flip_mul_flip, negativeUnitary_sq] }
  continuous_orbit := fun _ => continuous_of_discreteTopology

private theorem signRepresentation_coe (g : G) :
    (signRepresentation g : ℂ →L[ℂ] ℂ) = (signUnitary g : ℂ →L[ℂ] ℂ) := rfl

private theorem signRepresentation_one :
    (signRepresentation (1 : G) : ℂ →L[ℂ] ℂ) = 1 := rfl

private theorem signRepresentation_flip :
    (signRepresentation flip : ℂ →L[ℂ] ℂ) = -1 :=
  (signRepresentation_coe flip).trans
    (congrArg (fun U : unitary (ℂ →L[ℂ] ℂ) => (U : ℂ →L[ℂ] ℂ))
      (show signUnitary flip = negativeUnitary from ite_eq_right flip_ne_one))

private def scalarRepresentation : ℂ →⋆ₙₐ[ℂ] (ℂ →L[ℂ] ℂ) :=
  (StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)).toNonUnitalStarAlgHom

@[simp] private theorem scalarRepresentation_apply (a z : ℂ) :
    scalarRepresentation a z = a * z := by
  change (algebraMap ℂ (ℂ →L[ℂ] ℂ) a) z = a * z
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

private def representation : CovariantRepresentation action ℂ where
  algebra := scalarRepresentation
  group := signRepresentation
  covariance := by
    intro g a
    change (signRepresentation g : ℂ →L[ℂ] ℂ) * scalarRepresentation a *
      star (signRepresentation g : ℂ →L[ℂ] ℂ) = scalarRepresentation a
    rcases two_cases g with rfl | rfl
    · simp only [signRepresentation_one]
      rw [star_one, one_mul, mul_one]
    · simp only [signRepresentation_flip]
      rw [star_negative_one]
      apply ContinuousLinearMap.ext
      intro z
      change -(scalarRepresentation a (-z)) = scalarRepresentation a z
      rw [map_neg (scalarRepresentation a) z, neg_neg]

private def coefficientCc : C_c(G, ℂ) where
  toFun g := if g = flip then 1 + Complex.I else 0
  continuous_toFun := continuous_of_discreteTopology
  hasCompactSupport' := HasCompactSupport.of_compactSpace _

private def coefficient : HaarTwistedCore.Carrier (Measure.count : Measure G) action :=
  HaarTwistedCore.fromCc Measure.count action coefficientCc

private theorem coefficient_apply (g : G) :
    coefficient g = if g = flip then 1 + Complex.I else 0 := rfl

private theorem integrated_operator_eq :
    CovariantRepresentation.haarIntegratedHom (Measure.count : Measure G) representation
        coefficient = -(1 + Complex.I) • (1 : ℂ →L[ℂ] ℂ) := by
  classical
  apply ContinuousLinearMap.ext
  intro z
  rw [CovariantRepresentation.haarIntegratedHom_apply_vector, integral_count]
  have huniv : (Finset.univ : Finset G) = {1, flip} := by
    apply Finset.ext
    intro g
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact two_cases g
  rw [huniv]
  change (∑ g ∈ ({1, flip} : Finset G), scalarRepresentation (coefficient g)
      ((signRepresentation g : ℂ →L[ℂ] ℂ) z)) = -(1 + Complex.I) * z
  have h1 : (1 : G) ∉ ({flip} : Finset G) := by
    simpa only [Finset.mem_singleton] using Ne.symm flip_ne_one
  rw [Finset.sum_insert h1, Finset.sum_singleton]
  simp only [coefficient_apply, ite_eq_right (Ne.symm flip_ne_one),
    signRepresentation_one, signRepresentation_flip,
    scalarRepresentation_apply]
  change (0 : ℂ) * z + (1 + Complex.I) * (-z) = -(1 + Complex.I) * z
  rw [zero_mul, zero_add, mul_neg, neg_mul]

example :
    CovariantRepresentation.haarIntegratedHom (Measure.count : Measure G) representation
      coefficient 1 = -(1 + Complex.I) := by
  rw [integrated_operator_eq]
  simp

example :
    (star (CovariantRepresentation.haarIntegratedHom (Measure.count : Measure G)
      representation coefficient)) 1 = -(1 - Complex.I) ∧
    CovariantRepresentation.haarIntegratedHom (Measure.count : Measure G) representation
      (star coefficient) 1 = -(1 - Complex.I) := by
  have hadjoint :
      (star (CovariantRepresentation.haarIntegratedHom (Measure.count : Measure G)
        representation coefficient)) 1 = -(1 - Complex.I) := by
    rw [integrated_operator_eq]
    simp [sub_eq_add_neg]
  refine ⟨hadjoint, ?_⟩
  rw [map_star]
  exact hadjoint


local instance : NonUnitalNormedRing (HaarTwistedCore.L1Completion Measure.count action) :=
  HaarTwistedCore.l1CompletionNonUnitalNormedRing Measure.count action
local instance : NormedSpace ℂ (HaarTwistedCore.L1Completion Measure.count action) :=
  HaarTwistedCore.l1CompletionNormedSpace Measure.count action
local instance : StarRing (HaarTwistedCore.L1Completion Measure.count action) :=
  HaarTwistedCore.l1CompletionStarRing Measure.count action

example :
    CovariantRepresentation.haarL1IntegratedHom (Measure.count : Measure G) representation
      (HaarTwistedCore.toL1Completion Measure.count action coefficient) 1 =
        -(1 + Complex.I) := by
  rw [CovariantRepresentation.haarL1IntegratedHom_apply, integrated_operator_eq]
  simp

example :
    CovariantRepresentation.haarL1IntegratedHom (Measure.count : Measure G) representation
      (HaarTwistedCore.toL1Completion Measure.count action coefficient) 1 =
        ∫ g : G, representation.algebra (coefficient g)
          ((representation.group g : ℂ →L[ℂ] ℂ) 1) ∂Measure.count := by
  exact CovariantRepresentation.haarL1IntegratedHom_apply_vector
    Measure.count representation coefficient 1

example :
    ‖CovariantRepresentation.haarL1IntegratedHom (Measure.count : Measure G) representation
      (HaarTwistedCore.toL1Completion Measure.count action coefficient)‖ ≤
        ‖HaarTwistedCore.toL1Completion Measure.count action coefficient‖ :=
  CovariantRepresentation.norm_haarL1IntegratedHom_le Measure.count representation _

local instance : NonUnitalCStarAlgebra
    (HaarTwistedCore.maximalCStarSeminorm (Measure.count : Measure G) action).NonUnitalCompletion :=
  (HaarTwistedCore.maximalCStarSeminorm Measure.count action).nonUnitalCompletionCStarAlgebra

example :
    CovariantRepresentation.haarMaximalIntegratedHom (Measure.count : Measure G) representation
      ((HaarTwistedCore.maximalCStarSeminorm Measure.count action).toNonUnitalCompletion
        coefficient) 1 = -(1 + Complex.I) := by
  rw [CovariantRepresentation.haarMaximalIntegratedHom_apply, integrated_operator_eq]
  simp

example :
    CovariantRepresentation.haarMaximalIntegratedHom (Measure.count : Measure G) representation
      ((HaarTwistedCore.maximalCStarSeminorm Measure.count action).toNonUnitalCompletion
        coefficient) 1 =
        ∫ g : G, representation.algebra (coefficient g)
          ((representation.group g : ℂ →L[ℂ] ℂ) 1) ∂Measure.count :=
  CovariantRepresentation.haarMaximalIntegratedHom_apply_vector
    Measure.count representation coefficient 1

example :
    CovariantRepresentation.haarMaximalIntegratedHom (Measure.count : Measure G) representation
      ((HaarTwistedCore.maximalCStarSeminorm Measure.count action).toNonUnitalCompletion
        coefficient) =
      CovariantRepresentation.haarL1IntegratedHom Measure.count representation
        (HaarTwistedCore.toL1Completion Measure.count action coefficient) := by
  rw [CovariantRepresentation.haarMaximalIntegratedHom_apply,
    CovariantRepresentation.haarL1IntegratedHom_apply]

end MathlibExtTest.HaarIntegratedFormsConsumer
