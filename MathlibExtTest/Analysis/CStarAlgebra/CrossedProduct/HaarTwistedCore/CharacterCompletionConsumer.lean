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

import MathlibExt.Analysis.CStarAlgebra.CrossedProduct.HaarTwistedCore.CharacterCompletion
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory HaarTwistedCore
open scoped CompactlySupported

noncomputable section

namespace MathlibExtTest.HaarTwistedCoreCharacterCompletionConsumer

private abbrev circleAction : PointNormCStarAction Circle ℂ :=
  PointNormCStarAction.trivial Circle ℂ

private def identityCharacter : PontryaginDual Circle := ContinuousMonoidHom.id Circle

private def coordinate (μ : Measure Circle) : Carrier μ circleAction :=
  fromCc μ circleAction
    { toFun := fun s => (s : ℂ)
      continuous_toFun := continuous_subtype_val
      hasCompactSupport' := HasCompactSupport.of_compactSpace _ }

private def squareCoordinate (μ : Measure Circle) : Carrier μ circleAction :=
  fromCc μ circleAction
    { toFun := fun s => (s : ℂ) ^ 2
      continuous_toFun := by
        have h : Continuous (fun s : Circle => (s : ℂ) * (s : ℂ)) :=
          (continuous_subtype_val : Continuous (fun s : Circle => (s : ℂ))).mul
            continuous_subtype_val
        simpa only [pow_two] using h
      hasCompactSupport' := HasCompactSupport.of_compactSpace _ }

-- This is the identity character of the circle, rather than the trivial character.
example : identityCharacter ≠ (1 : PontryaginDual Circle) := by
  intro h
  have hvalue := congrArg (fun χ : PontryaginDual Circle => (χ (-1 : Circle) : ℂ)) h
  change (-1 : ℂ) = 1 at hvalue
  norm_num at hvalue

variable (μ : Measure Circle)

attribute [local instance] HaarTwistedCore.fullCovariantCompletionCStarAlgebra

private theorem modulate_coordinate :
    characterModulation μ circleAction identityCharacter (coordinate μ) = squareCoordinate μ := by
  apply HaarTwistedCore.ext μ circleAction
  intro s
  change (s : ℂ) * (s : ℂ) = (s : ℂ) ^ 2
  rw [pow_two]

-- The core changes at -1; this does not postulate a norm or an embedding certificate.
example [μ.IsHaarMeasure] (hRegular : μ.Regular) :
    characterModulation μ circleAction identityCharacter (coordinate μ) ≠ coordinate μ := by
  let : μ.Regular := hRegular
  intro h
  have hvalue := congrArg (fun f : Carrier μ circleAction => f (-1 : Circle)) h
  change (-1 : ℂ) * (-1) = -1 at hvalue
  norm_num at hvalue

example [μ.IsHaarMeasure] (hRegular : μ.Regular) :
    NonUnitalCStarAlgebra (FullCovariantCompletion μ circleAction) := by
  let : μ.Regular := hRegular
  infer_instance

-- The genuine completion extension sends the dense coordinate class to its square.
example [μ.IsHaarMeasure] (hRegular : μ.Regular) :
    completedCharacterHom μ circleAction identityCharacter
        (toFullCovariantCompletion μ circleAction (coordinate μ)) =
      toFullCovariantCompletion μ circleAction (squareCoordinate μ) := by
  let : μ.Regular := hRegular
  rw [completedCharacterHom_apply, modulate_coordinate]

-- The completed inverse recovers the original dense class from that square class.
example [μ.IsHaarMeasure] (hRegular : μ.Regular) :
    (completedCharacterEquiv μ circleAction identityCharacter).symm
        (toFullCovariantCompletion μ circleAction (squareCoordinate μ)) =
      toFullCovariantCompletion μ circleAction (coordinate μ) := by
  let : μ.Regular := hRegular
  rw [← modulate_coordinate μ, ← completedCharacterEquiv_apply]
  exact (completedCharacterEquiv μ circleAction identityCharacter).symm_apply_apply _

example [μ.IsHaarMeasure] (hRegular : μ.Regular)
    (x : FullCovariantCompletion μ circleAction) :
    (completedCharacterEquiv μ circleAction identityCharacter).symm
      (completedCharacterEquiv μ circleAction identityCharacter x) = x := by
  let : μ.Regular := hRegular
  exact (completedCharacterEquiv μ circleAction identityCharacter).symm_apply_apply x

end MathlibExtTest.HaarTwistedCoreCharacterCompletionConsumer
