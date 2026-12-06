/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.AugmentedSmoothGermFactorization
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
The first jet is evaluated as an algebra homomorphism on smooth germ classes. A piecewise
representative near zero has the jet of its affine branch, with its nonzero slope intact.
-/

noncomputable section

open ContDiffTaylor Filter
open scoped ContDiff Topology

namespace AugmentedSmoothGermFactorizationTest

private theorem differentiableAt_zero (f : smoothFunctions ℝ) : DifferentiableAt ℝ f.val 0 :=
  (show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp) 0

private def firstJet : smoothFunctions ℝ →ₐ[ℝ] DualNumber ℝ where
  toFun f := ⟨f.val 0, deriv f.val 0⟩
  map_one' := TrivSqZeroExt.ext rfl (deriv_const _ _)
  map_zero' := TrivSqZeroExt.ext rfl (deriv_const _ _)
  map_add' f g := TrivSqZeroExt.ext rfl
    (deriv_add (differentiableAt_zero f) (differentiableAt_zero g))
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · rfl
    · change deriv (f.val * g.val) 0 = f.val 0 * deriv g.val 0 + deriv f.val 0 * g.val 0
      rw [deriv_mul (differentiableAt_zero f) (differentiableAt_zero g), add_comm]
  commutes' _ := TrivSqZeroExt.ext rfl (deriv_const _ _)

private def augmentation : DualNumber ℝ →ₐ[ℝ] ℝ := TrivSqZeroExt.fstHom ℝ ℝ ℝ

private theorem reducesToEvaluation (f : smoothFunctions ℝ) :
    augmentation (firstJet f) = f.val 0 := rfl

private theorem unitsAtOne (z : DualNumber ℝ) (hz : augmentation z = 1) : IsUnit z :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr (hz.trans_ne one_ne_zero))

private def germJet : smoothGerms (0 : ℝ) →ₐ[ℝ] DualNumber ℝ :=
  liftSmoothGerm augmentation unitsAtOne firstJet reducesToEvaluation

private def affine : smoothFunctions ℝ :=
  ⟨fun t ↦ 2 + 3 * t, by
    change ContDiff ℝ ∞ (fun t : ℝ ↦ 2 + 3 * t)
    exact contDiff_const.add (contDiff_const.mul contDiff_id)⟩

private def localFunction (t : ℝ) : ℝ := if t < 1 then affine.val t else 0

private theorem localSmooth : ContDiffOn ℝ ∞ localFunction (Set.Iio 1) :=
  (show ContDiff ℝ ∞ affine.val from affine.property).contDiffOn.congr
    (fun _ hy ↦ ite_eq_left hy)

private def localClass : smoothGerms (0 : ℝ) :=
  smoothGermOfContDiffOn localSmooth isOpen_Iio (show 0 ∈ Set.Iio (1 : ℝ) from zero_lt_one)

private theorem localAgrees : localFunction =ᶠ[𝓝 (0 : ℝ)] affine.val :=
  Filter.mem_of_superset (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
    (fun _ hy ↦ ite_eq_left hy)

/-- The first jet factors as an algebra homomorphism through actual smooth germ classes. -/
example : germJet.comp (smoothGerm (0 : ℝ)) = firstJet :=
  liftSmoothGerm_comp augmentation unitsAtOne firstJet reducesToEvaluation

/-- The piecewise representative is not the global affine function, but its literal native
class has a first jet with ordinary coefficient two and infinitesimal coefficient three. -/
example : localFunction 2 ≠ affine.val 2 ∧
    localClass.val = (localFunction : Germ (𝓝 (0 : ℝ)) ℝ) ∧
    germJet localClass = ⟨2, 3⟩ := by
  have hx : (0 : ℝ) ∈ Set.Iio 1 := zero_lt_one
  refine ⟨?_, smoothGermOfContDiffOn_val localSmooth isOpen_Iio hx, ?_⟩
  · change (if (2 : ℝ) < 1 then 2 + 3 * 2 else 0) ≠ 2 + 3 * 2
    norm_num
  · have hjet : germJet localClass = firstJet affine :=
      liftSmoothGerm_of_contDiffOn augmentation unitsAtOne firstJet reducesToEvaluation
        localSmooth isOpen_Iio hx localAgrees
    rw [hjet]
    apply TrivSqZeroExt.ext
    · change (2 : ℝ) + 3 * 0 = 2
      norm_num
    · change deriv (fun t : ℝ ↦ 2 + 3 * t) 0 = 3
      have hd := (((hasDerivAt_id' (0 : ℝ)).const_mul (3 : ℝ)).const_add (2 : ℝ)).deriv
      simpa only [mul_one] using hd

end AugmentedSmoothGermFactorizationTest
