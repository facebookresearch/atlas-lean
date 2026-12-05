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

import MathlibExt.Analysis.CStarAlgebra.CrossedProduct.HaarTwistedCore.L1Completion
import MathlibExt.Analysis.CStarAlgebra.CrossedProduct.HaarTwistedCore.L1ToSeminormCompletion
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory HaarTwistedCore
open scoped CompactlySupported

noncomputable section

namespace MathlibExtTest.HaarTwistedCoreL1CompletionConsumer

-- Activate only the producer's canonical L¹ completion structures.
attribute [local instance] HaarTwistedCore.l1CompletionNonUnitalNormedRing
  HaarTwistedCore.l1CompletionNormedSpace HaarTwistedCore.l1CompletionStarRing
  HaarTwistedCore.l1CompletionNormedStarGroup HaarTwistedCore.l1CompletionStarModule
  HaarTwistedCore.l1CompletionCompleteSpace CStarSeminorm.nonUnitalCompletionCStarAlgebra

section General

universe uG uA
variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {A : Type uA} [NonUnitalCStarAlgebra A]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (α : PointNormCStarAction G A)

example : CompleteSpace (L1Completion μ α) := inferInstance
example : StarModule ℂ (L1Completion μ α) := inferInstance
example : NormedStarGroup (L1Completion μ α) := inferInstance

-- The complex star conjugates i, and the multiplication remains in source order.
example (f g : Carrier μ α) :
    toL1Completion μ α (star (Complex.I • f) * ((2 : ℂ) • g)) =
      ((-Complex.I) • star (toL1Completion μ α f)) * ((2 : ℂ) • toL1Completion μ α g) := by
  rw [map_mul, map_star, map_smul, map_smul, star_smul]
  simp

example (f : Carrier μ α) :
    ‖toL1Completion μ α ((3 : ℂ) • f)‖ = 3 * l1Gauge μ α f := by
  rw [map_smul, norm_smul, norm_toL1Completion]
  norm_num

private theorem zero_dense (f : Carrier μ α) :
    l1ToSeminormCompletion μ α (0 : CStarSeminorm (Carrier μ α))
        (zero_mem_admissibleCStarSeminorms μ α) (toL1Completion μ α f) = 0 := by
  rw [l1ToSeminormCompletion_apply]
  apply norm_eq_zero.mp
  rw [CStarSeminorm.norm_toNonUnitalCompletion, CStarSeminorm.zero_apply]

-- Degeneracy follows from the genuine zero-seminorm completion on its dense core,
-- then continuity and density; the target is not replaced with a singleton model.
private theorem zero_all (x : L1Completion μ α) :
    l1ToSeminormCompletion μ α (0 : CStarSeminorm (Carrier μ α))
      (zero_mem_admissibleCStarSeminorms μ α) x = 0 := by
  refine (denseRange_toL1Completion μ α).induction_on x
    (isClosed_eq
      (continuous_l1ToSeminormCompletion μ α (0 : CStarSeminorm (Carrier μ α))
        (zero_mem_admissibleCStarSeminorms μ α)) continuous_const) ?_
  intro f
  exact zero_dense μ α f

example (x : L1Completion μ α) :
    l1ToSeminormCompletionCLM μ α (0 : CStarSeminorm (Carrier μ α))
      (zero_mem_admissibleCStarSeminorms μ α) x = 0 := by
  rw [l1ToSeminormCompletionCLM_apply]
  exact zero_all μ α x

end General

section CircleWitness

private abbrev circleAction : PointNormCStarAction Circle ℂ :=
  PointNormCStarAction.trivial Circle ℂ

private def coordinate (μ : Measure Circle) : Carrier μ circleAction :=
  fromCc μ circleAction
    { toFun := fun s => (s : ℂ)
      continuous_toFun := continuous_subtype_val
      hasCompactSupport' := HasCompactSupport.of_compactSpace _ }

variable (μ : Measure Circle) [μ.IsHaarMeasure]

private theorem norm_coordinate (hRegular : μ.Regular) :
    ‖toL1Completion μ circleAction (coordinate μ)‖ = μ.real Set.univ := by
  let : μ.Regular := hRegular
  let : IsFiniteMeasure μ := CompactSpace.isFiniteMeasure
  rw [norm_toL1Completion]
  change (∫ s : Circle, ‖(s : ℂ)‖ ∂μ) = μ.real Set.univ
  simp only [Circle.norm_coe, integral_const, smul_eq_mul, mul_one]

-- A nonzero L¹ class is sent to zero by the actual p=0 comparison homomorphism.
example (hRegular : μ.Regular) :
    toL1Completion μ circleAction (coordinate μ) ≠ 0 ∧
      l1ToSeminormCompletion μ circleAction (0 : CStarSeminorm (Carrier μ circleAction))
        (zero_mem_admissibleCStarSeminorms μ circleAction)
        (toL1Completion μ circleAction (coordinate μ)) = 0 := by
  let : μ.Regular := hRegular
  let : IsFiniteMeasure μ := CompactSpace.isFiniteMeasure
  constructor
  · intro h
    have hn := norm_coordinate μ hRegular
    rw [h, norm_zero] at hn
    exact (measureReal_univ_pos (μ := μ)).ne' hn.symm
  · exact zero_dense μ circleAction (coordinate μ)

end CircleWitness

end MathlibExtTest.HaarTwistedCoreL1CompletionConsumer
