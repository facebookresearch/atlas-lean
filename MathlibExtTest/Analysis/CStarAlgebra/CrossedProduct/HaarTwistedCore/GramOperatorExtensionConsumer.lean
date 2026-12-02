/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.Analysis.CStarAlgebra.CrossedProduct.HaarTwistedCore.GramOperatorExtension
import Mathlib.MeasureTheory.Group.Circle

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory HaarTwistedCore
open scoped CompactlySupported

noncomputable section

namespace MathlibExtTest.HaarTwistedCoreGramOperatorExtensionConsumer

private abbrev circleAction : PointNormCStarAction Circle ℂ :=
  PointNormCStarAction.trivial Circle ℂ

private def coordinate (μ : Measure Circle) : Carrier μ circleAction :=
  fromCc μ circleAction
    { toFun := fun s => (s : ℂ)
      continuous_toFun := continuous_subtype_val
      hasCompactSupport' := HasCompactSupport.of_compactSpace _ }

variable (μ : Measure Circle) [μ.IsHaarMeasure]

private theorem coefficient_coordinate :
    coefficientLeft μ circleAction Complex.I (coordinate μ) = Complex.I • coordinate μ := by
  apply HaarTwistedCore.ext μ circleAction
  intro s
  rfl

private theorem translate_coordinate :
    groupLeft μ circleAction (-1 : Circle) (coordinate μ) = (-1 : ℂ) • coordinate μ := by
  apply HaarTwistedCore.ext μ circleAction
  intro s
  change ((((-1 : Circle)⁻¹ * s : Circle) : ℂ)) = (-1 : ℂ) * (s : ℂ)
  simp

attribute [local instance] CStarSeminorm.nonUnitalCompletionCStarAlgebra

universe uH
variable (p : CStarSeminorm (Carrier μ circleAction)) (H : Type uH)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ρ : p.NonUnitalCompletion →⋆ₙₐ[ℂ] (H →L[ℂ] H))

private abbrev generatingVector (ξ : ρ.essentialSpace) : ρ.essentialSpace :=
  ρ.essentialRepresentation (p.toNonUnitalCompletion (coordinate μ)) ξ

private theorem coefficient_generator (hRegular : μ.Regular) (ξ : ρ.essentialSpace) :
    gramCoefficientOperator μ circleAction p H ρ Complex.I (generatingVector μ p H ρ ξ) =
      Complex.I • generatingVector μ p H ρ ξ := by
  let : μ.Regular := hRegular
  rw [generatingVector, gramCoefficientOperator_apply_generator, coefficient_coordinate]
  simp only [map_smul, smul_apply]

private theorem group_generator (hRegular : μ.Regular) (ξ : ρ.essentialSpace) :
    gramGroupOperator μ circleAction p H ρ (-1 : Circle) (generatingVector μ p H ρ ξ) =
      -generatingVector μ p H ρ ξ := by
  let : μ.Regular := hRegular
  rw [generatingVector, gramGroupOperator_apply_generator, translate_coordinate]
  rw [neg_one_smul, map_neg, map_neg, neg_apply]

-- These are the actual operators extended from the dense Gram span.  The representation
-- is an input of that constructor; no action formula or boundedness conclusion is assumed.
example (hRegular : μ.Regular) (ξ : ρ.essentialSpace) :
    gramCoefficientOperator μ circleAction p H ρ Complex.I
        (gramGroupOperator μ circleAction p H ρ (-1 : Circle)
          (generatingVector μ p H ρ ξ)) =
      (-Complex.I) • generatingVector μ p H ρ ξ := by
  let : μ.Regular := hRegular
  rw [group_generator μ p H ρ hRegular ξ, map_neg,
    coefficient_generator μ p H ρ hRegular ξ, neg_smul]

example (hRegular : μ.Regular) (ξ : ρ.essentialSpace) :
    ‖gramCoefficientOperator μ circleAction p H ρ Complex.I
        (gramGroupOperator μ circleAction p H ρ (-1 : Circle)
          (generatingVector μ p H ρ ξ))‖ = ‖generatingVector μ p H ρ ξ‖ := by
  let : μ.Regular := hRegular
  rw [group_generator μ p H ρ hRegular ξ, map_neg,
    coefficient_generator μ p H ρ hRegular ξ, norm_neg, norm_smul, Complex.norm_I, one_mul]

-- A nonreal finite formal coefficient is evaluated through the actual range constructor.
example (hRegular : μ.Regular) (ξ : ρ.essentialSpace) :
    gramCoefficientOnDomain μ circleAction p H ρ Complex.I
        ⟨gramEvaluation μ circleAction p H ρ
            (Finsupp.single (coordinate μ, ξ) ((2 : ℂ) + Complex.I)),
          LinearMap.mem_range_self _ _⟩ =
      ((2 : ℂ) + Complex.I) • (Complex.I • generatingVector μ p H ρ ξ) := by
  let : μ.Regular := hRegular
  rw [gramCoefficientOnDomain_apply]
  simp only [gramCoefficientTransform, Finsupp.linearCombination_single]
  rw [coefficient_coordinate]
  simp only [generatingVector, map_smul, smul_apply]

example (hRegular : μ.Regular) (ξ : ρ.essentialSpace) :
    ‖gramGroupOperator μ circleAction p H ρ (-1 : Circle)
      (generatingVector μ p H ρ ξ)‖ = ‖generatingVector μ p H ρ ξ‖ := by
  let : μ.Regular := hRegular
  exact norm_gramGroupOperator_apply μ circleAction p H ρ (-1 : Circle) _

end MathlibExtTest.HaarTwistedCoreGramOperatorExtensionConsumer
