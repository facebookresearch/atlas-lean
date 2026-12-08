/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.KahlerHiggsCorrespondenceNativeSmoothBundleSectionCalculus
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! # Tests for native smooth bundle section calculus -/

open TopologicalSpace Set
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open scoped Manifold ContDiff Matrix

namespace MathlibExtTest.AlgebraicGeometry.KahlerHiggsCorrespondenceNativeSmoothBundleSectionCalculus

noncomputable section

private abbrev line : SmoothComplexBundle 1 (Coordinates 1) 1 where
  count := 1
  core := trivialVectorBundleCore ℂ (Coordinates 1) (FiberCoordinates 1) (Fin 1)
  smooth _ _ := contMDiffOn_const

private abbrev whole : Opens (Coordinates 1) := ⊤
private def ball : Opens (Coordinates 1) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
private abbrev atZero : whole := ⟨0, Set.mem_univ _⟩
private abbrev ballZero : ball := ⟨0, Metric.mem_ball_self zero_lt_one⟩
private def direction : Coordinates 1 := WithLp.toLp 2 (1 : FiberCoordinates 1)
private def matrix : OneFormValue line := fun _ _ _ ↦ (2 : ℂ) • (1 : Matrices 1)

private def linear : Coordinates 1 →L[ℝ] FiberCoordinates 1 :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 1 ↦ ℂ)).toContinuousLinearMap.restrictScalars ℝ

private def affine (z : Coordinates 1) : FiberCoordinates 1 := linear z + 1

private abbrev sectionOf (U : Opens (Coordinates 1)) (f : Coordinates 1 → FiberCoordinates 1) :
    RoughSection line U := fun z ↦ f z.val

private theorem sectionOf_repr (U : Opens (Coordinates 1)) (i : Fin line.count)
    (f : Coordinates 1 → FiberCoordinates 1) (z : U) :
    f z.val = ((line.core.localTriv i) ⟨z.val, sectionOf U f z⟩).2 := by
  rw [VectorBundleCore.localTriv_apply]
  rfl

private theorem smooth_of_contMDiff (U : Opens (Coordinates 1))
    (f : Coordinates 1 → FiberCoordinates 1)
    (hf : ContMDiff 𝓘(ℝ, Coordinates 1) 𝓘(ℝ, FiberCoordinates 1) ∞ f) :
    IsSmoothSection line U (sectionOf U f) :=
  (isSmoothSection_iff_of_localTriv line U _ (fun _ ↦ f) (fun i z _ ↦ sectionOf_repr U i f z)).2
    (fun _ ↦ hf.contMDiffOn)

private theorem value_at_zero (U : Opens (Coordinates 1)) (h0 : (0 : Coordinates 1) ∈ U)
    (s : RoughSection line U) (f : Coordinates 1 → FiberCoordinates 1)
    (hf : ∀ z : U, f z.val = ((line.core.localTriv 0) ⟨z.val, s z⟩).2)
    (D : Coordinates 1 →L[ℝ] FiberCoordinates 1) (hD : HasFDerivAt f D 0) :
    connectionValue line matrix 0 U s ⟨0, h0⟩ direction = D direction + (2 : ℂ) • f 0 := by
  rw [connectionValue_eq_of_localTriv line matrix 0 U s f (fun z _ ↦ hf z) _ (Set.mem_univ _),
    hD.hasMFDerivAt.mfderiv]
  simp only [matrix, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

-- Zero and a sum are smooth, directly from their explicit coordinate functions.
example : IsSmoothSection line whole 0 :=
  smooth_of_contMDiff whole _ contMDiff_const

example : IsSmoothSection line whole (sectionOf whole affine + sectionOf whole (fun _ ↦ 2)) :=
  smooth_of_contMDiff whole _ ((linear.contMDiff.add contMDiff_const).add contMDiff_const)

-- A non-real constant acts by a real continuous linear map in the test chart.
private abbrev scaleI : FiberCoordinates 1 →L[ℝ] FiberCoordinates 1 :=
  Complex.I • ContinuousLinearMap.id ℝ _

example : IsSmoothSection line whole (Complex.I • sectionOf whole affine) :=
  smooth_of_contMDiff whole _ (scaleI.contMDiff.comp (linear.contMDiff.add contMDiff_const))

example : IsSmoothSection line ball (restrictSection line le_top (sectionOf whole affine)) := by
  refine (isSmoothSection_iff_of_localTriv line ball _ (fun _ ↦ affine) ?_).2 ?_
  · intro i z hz
    exact localTriv_restrictSection line i le_top _ _ (fun y _ ↦ sectionOf_repr whole i affine y) z hz
  · intro i
    exact (linear.contMDiff.add contMDiff_const).contMDiffOn

example : connectionValue line matrix 0 whole 0 atZero direction 0 = 0 := by
  rw [value_at_zero whole atZero.property 0 (fun _ ↦ 0)
    (fun z ↦ sectionOf_repr whole 0 (fun _ ↦ 0) z) 0 (hasFDerivAt_const 0 0)]
  simp

-- For the sum, the derivative at zero is 1 and the matrix term is 2 * (1 + 2).
example : connectionValue line matrix 0 whole (sectionOf whole affine + sectionOf whole (fun _ ↦ 2))
    atZero direction 0 = 7 := by
  change connectionValue line matrix 0 whole (sectionOf whole (fun z ↦ affine z + 2))
    atZero direction 0 = 7
  rw [value_at_zero whole atZero.property _ (fun z ↦ affine z + 2)
    (fun z ↦ sectionOf_repr whole 0 (fun y ↦ affine y + 2) z)
    linear ((linear.hasFDerivAt.add_const 1).add_const 2)]
  have hdir : linear direction 0 = 1 := rfl
  simp only [affine, Pi.add_apply, Pi.smul_apply, map_zero, Pi.zero_apply, hdir]
  norm_num [smul_eq_mul]

example : connectionValue line matrix 0 whole (Complex.I • sectionOf whole affine)
    atZero direction 0 = 3 * Complex.I := by
  change connectionValue line matrix 0 whole (sectionOf whole (scaleI ∘ affine))
    atZero direction 0 = 3 * Complex.I
  rw [value_at_zero whole atZero.property _ (scaleI ∘ affine)
    (fun z ↦ sectionOf_repr whole 0 (scaleI ∘ affine) z)
    (scaleI.comp linear) (scaleI.hasFDerivAt.comp 0 (linear.hasFDerivAt.add_const 1))]
  change (Complex.I • linear direction + (2 : ℂ) • (Complex.I • (linear 0 + 1))) 0 = _
  have hdir : linear direction 0 = 1 := rfl
  simp only [Pi.add_apply, Pi.smul_apply, hdir, map_zero, zero_add, Pi.one_apply, smul_eq_mul]
  ring

-- The same affine representative gives 1 + 2 * 1 after restriction to the ball.
example : connectionValue line matrix 0 ball (restrictSection line le_top (sectionOf whole affine))
    ballZero direction 0 = 3 := by
  rw [value_at_zero ball ballZero.property _ affine ?_ linear (linear.hasFDerivAt.add_const 1)]
  · have hdir : linear direction 0 = 1 := rfl
    simp only [affine, Pi.add_apply, Pi.smul_apply, hdir, map_zero, Pi.zero_apply]
    norm_num [smul_eq_mul]
  · intro z
    exact localTriv_restrictSection line 0 le_top _ _ (fun y _ ↦ sectionOf_repr whole 0 affine y)
      z (Set.mem_univ _)

-- The public theorem supplies the calculus to a client without an assumed instance.
example : let _ : SectionCalculus line matrix := native_smooth_bundle_section_calculus line matrix
    0 ∈ horizontalModule line matrix whole :=
  Submodule.zero_mem _

end

end MathlibExtTest.AlgebraicGeometry.KahlerHiggsCorrespondenceNativeSmoothBundleSectionCalculus
