/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.DualNumber.NilpotentAugmentation
import Mathlib.Basic.Real.Basic

open DualNumber

noncomputable section

namespace DualNumberAugmentationTest

private abbrev α : DualNumber ℝ →ₐ[ℝ] ℝ := augmentationAlong (AlgHom.id ℝ ℝ)

private theorem hscalar : RingHom.ker (AlgHom.id ℝ ℝ).toRingHom ^ 1 = ⊥ := by
  rw [pow_one, ← RingHom.injective_iff_ker_eq_bot]
  exact Function.injective_id

example : RingHom.ker α.toRingHom ^ 2 = ⊥ :=
  ker_augmentationAlong_pow_succ (AlgHom.id ℝ ℝ) 1 hscalar

example : RingHom.ker (augmentationAlong α).toRingHom ^ 3 = ⊥ :=
  ker_augmentationAlong_pow_succ α 2 (ker_augmentationAlong_pow_succ _ 1 hscalar)

-- The two copies of the scalar basis give the ordinary unit and the infinitesimal generator.
example : basisAlong (Module.Basis.singleton Unit ℝ) (Sum.inl ()) = (1 : DualNumber ℝ) := by
  simp

example : basisAlong (Module.Basis.singleton Unit ℝ) (Sum.inr ()) = (eps : DualNumber ℝ) := by
  rw [basisAlong_inr, Module.Basis.singleton_apply]
  rfl

example : augmentationAlong α (TrivSqZeroExt.inr (1 : DualNumber ℝ)) = 0 := by
  simp

end DualNumberAugmentationTest
