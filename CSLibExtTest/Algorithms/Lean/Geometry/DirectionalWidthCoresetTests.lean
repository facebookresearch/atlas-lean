/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.DirectionalWidthCoreset
import Mathlib.Tactic.NormNum

/-!
# Directional-width coreset tests

A planar segment has positive width along its axis and zero width across it. A singleton
endpoint therefore fails the coreset condition despite being a nonempty subset. The
zero-dimensional case checks the absence of unit directions.
-/

namespace Cslib.Algorithms.Lean.Geometry

private noncomputable def horizontal : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

private noncomputable def vertical : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 1 1

private noncomputable def endpoint : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 2

private noncomputable def segmentPoints : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {endpoint, 0}

private lemma segmentPoints_nonempty : segmentPoints.Nonempty := by
  simp [segmentPoints]

private lemma width_horizontal :
    directionalWidth segmentPoints segmentPoints_nonempty horizontal = 2 := by
  norm_num [directionalWidth, segmentPoints, endpoint, horizontal,
    EuclideanSpace.inner_single_right, PiLp.single_apply, max_def, min_def]

example : directionalWidth segmentPoints segmentPoints_nonempty vertical = 0 := by
  norm_num [directionalWidth, segmentPoints, endpoint, vertical, EuclideanSpace.inner_single_right,
    PiLp.single_apply]

example : directionalWidth {endpoint} (Finset.singleton_nonempty _) horizontal = 0 := by
  simp

example : IsDirectionalWidthCoreset segmentPoints segmentPoints (1 / 2) :=
  IsDirectionalWidthCoreset.self segmentPoints_nonempty (by norm_num) (by norm_num)

example : ¬ IsDirectionalWidthCoreset segmentPoints ({0} : Finset (EuclideanSpace ℝ (Fin 2)))
    (1 / 2) := by
  rintro ⟨_, _, hC, _, hWidth⟩
  have hu : ‖horizontal‖ = 1 := by simp [horizontal]
  have h := hWidth horizontal hu
  rw [width_horizontal, directionalWidth_singleton] at h
  norm_num at h

example : ¬ IsDirectionalWidthCoreset segmentPoints segmentPoints 1 := by
  rintro ⟨_, h, _⟩
  exact (lt_irrefl 1) h

example (P C : Finset (EuclideanSpace ℝ (Fin 0))) (hC : C.Nonempty) (hCP : C ⊆ P) :
    IsDirectionalWidthCoreset P C (1 / 2) := by
  refine ⟨by norm_num, by norm_num, hC, hCP, fun u hu => ?_⟩
  have hzero : u = 0 := by
    ext i
    exact Fin.elim0 i
  simp [hzero] at hu

example (P : Finset (EuclideanSpace ℝ (Fin 0))) : ¬ IsDirectionalWidthCoreset P ∅ (1 / 2) := by
  rintro ⟨_, _, hC, _, _⟩
  exact Finset.not_nonempty_empty hC

end Cslib.Algorithms.Lean.Geometry
