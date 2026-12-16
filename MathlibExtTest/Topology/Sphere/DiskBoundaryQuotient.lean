/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sphere.DiskBoundaryQuotient

/-! # Tests of the disk quotient and its chosen pole -/

open AlgebraicTopology Metric Module
open scoped OnePoint

-- The distinct endpoints of a one-dimensional disk represent the same point of the circle.
example (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    let e := diskBoundaryQuotientSphere ℝ (by simp) p
    let b : closedBall (0 : ℝ) 1 := ⟨1, by simp⟩
    let a : closedBall (0 : ℝ) 1 := ⟨-1, by simp⟩
    a ≠ b ∧ e (Quotient.mk _ a) = p ∧ e (Quotient.mk _ b) = p := by
  dsimp only
  refine ⟨fun h => ?_, (diskBoundaryQuotientSphere_eq_pole_iff _ _ _ _).mpr (by simp),
    (diskBoundaryQuotientSphere_eq_pole_iff _ _ _ _).mpr (by simp)⟩
  have hh := congrArg Subtype.val h
  norm_num at hh

-- The center is a finite value, not the collapsed boundary class.
example : diskBoundaryQuotientOnePoint ℝ (Quotient.mk _ ⟨0, by simp⟩) = (0 : ℝ) := by
  rw [diskBoundaryQuotientOnePoint_interior _ _ (by simp)]
  simp

-- CW characteristic disks may use the maximum norm; the target sphere is Euclidean.
example (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (x : closedBall (0 : Fin 2 → ℝ) 1) (hx : ‖x.val‖ < 1) :
    diskBoundaryQuotientSphere (Fin 2 → ℝ) (by simp) p (Quotient.mk _ x) ≠ p :=
  fun he => hx.ne ((diskBoundaryQuotientSphere_eq_pole_iff _ _ _ _).mp he)
