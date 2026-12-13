/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Gluing.SolidTorus.Identity
import MathlibExt.Topology.Gluing.SolidTorus.Regions
import MathlibExt.Topology.Gluing.SolidTorus.Twists
import Mathlib.Tactic

/-!
# Coordinate and boundary clients for the two closed gluings
-/

noncomputable section
open Set Metric Topology Function Topology.SolidTorusGluing
namespace SolidTorusGluingTest
local notation "D" => closedBall (0 : ℂ) 1
local notation "V" => Circle × D
local notation "T" => Circle × Circle
local notation "ι" => Homeomorph.refl T
local notation "swap" => Homeomorph.prodComm Circle Circle
local notation "S²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "S³" => sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

-- These use the usual Euclidean spheres, not spheres in the supremum norm.
private def threeCoords := ((Complex.orthonormalBasisOneI.prod
  (OrthonormalBasis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv).repr.toContinuousLinearEquiv
private def fourCoords := ((Complex.orthonormalBasisOneI.prod Complex.orthonormalBasisOneI).reindex
  finSumFinEquiv).repr.toContinuousLinearEquiv
example : Space ι ≃ₜ Circle × S² := identityDouble.trans <|
  (Homeomorph.refl Circle).prodCongr threeCoords.unitSphereHomeomorph
example : Space swap ≃ₜ S³ := swapDouble.trans fourCoords.unitSphereHomeomorph

example (p : T) : left swap (rim p) = right swap (rim (p.2, p.1)) := seam swap p
example (p : T) : left ι (rim p) = right ι (rim p) := seam ι p
example (h : T ≃ₜ T) (x y : V) (hne : ∀ p : T, rim p = x → rim (h p) ≠ y) :
    left h x ≠ right h y := fun eq => by
  obtain ⟨p, e, k⟩ := (cross_iff h x y).mp eq; exact hne p e k
example (p : T) : (identityDouble (right ι (rim p))).2.val = WithLp.toLp 2 ((p.2 : ℂ), 0) := by
  rw [← show left ι (rim p) = right ι (rim p) from seam ι p]; exact identity_seam p
example (p : T) : (swapDouble (right swap (rim (p.2, p.1)))).val =
    (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ((p.1 : ℂ), (p.2 : ℂ)) := by
  rw [← show left swap (rim p) = right swap (rim (p.2, p.1)) from seam ..]; exact swap_seam p
example (u : Circle) : (swapDouble (left swap (u, ⟨0, mem_closedBall_self zero_le_one⟩))).val =
    WithLp.toLp 2 ((u : ℂ), 0) := (swap_cores u).1
example (u : Circle) : (identityDouble (right ι (u, ⟨0, mem_closedBall_self zero_le_one⟩))).2.val =
    WithLp.toLp 2 (0, -1) := (identity_cores u).2
example (q : Space swap) (h : q ∈ range (left swap)) (k : q ∈ range (right swap)) :
    ∃ p : T, left swap (rim p) = q :=
  (seam_range q).mpr (le_antisymm ((regions q).2.mp k) ((regions q).1.mp h))
example (q : Space swap) (h : ‖(swapDouble q).val.snd‖ < ‖(swapDouble q).val.fst‖) :
    q ∈ range (left swap) ∧ q ∉ range (right swap) :=
  ⟨(regions q).1.mpr h.le, fun k => h.not_ge ((regions q).2.mp k)⟩
example (n : ℤ) : Space ((swap).trans (shear n)) ≃ₜ S³ :=
  (twisted swap n).symm.trans (swapDouble.trans fourCoords.unitSphereHomeomorph)
example (n : ℤ) : Space ((ι).trans (shear n)) ≃ₜ Circle × S² :=
  (twisted ι n).symm.trans <| identityDouble.trans <|
    (Homeomorph.refl Circle).prodCongr threeCoords.unitSphereHomeomorph
example (u v : Circle) : shear (-1) (u, v) = (u, u⁻¹ * v) := by simp [shear]
example (x : V) : bidisk (right swap x) = otherFace x := bidisk_right x
example (b c : D) : hemisphere true b = hemisphere false c ↔ b = c ∧ ‖b.val‖ = 1 := meets b c

end SolidTorusGluingTest
