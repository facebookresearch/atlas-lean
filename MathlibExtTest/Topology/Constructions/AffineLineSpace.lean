/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Constructions.AffineLineSpace.Boundary
import MathlibExt.Topology.Constructions.AffineLineSpace.Deformation
import MathlibExt.Topology.Constructions.AffineLineSpace.Infinity
import Mathlib.Tactic

/-!
# Actual affine subspaces, the missing point and both sides of the Möbius seam
-/

noncomputable section
open Set Complex Filter Topology Metric OnePoint Topology.AffineLineSpace
open scoped unitInterval LinearAlgebra.Projectivization
namespace AffineLineSpaceTest
local notation "Lines" => {A : AffineSubspace ℝ ℂ //
  Module.finrank ℝ (AffineSubspace.direction A) = 1}
attribute [local instance] lineTopology
local notation "P" => ℙ ℝ (ℂ × ℝ)
local notation "J" => Icc (-1 : ℝ) 1
local notation "K" => Ioo (-1 : ℝ) 1

example (L : Lines) : ∃ u : Circle, ∃ t : ℝ, normalLine (u,t) = L := by
  obtain ⟨⟨u,t⟩,h⟩ := onto_lines L; exact ⟨u,t,h⟩
example (z : ℂ) (r : ℝ) : z ∈ (normalLine (1,r)).val ↔ z.re = r := by simp [incidence]
example (u : Circle) (t : ℝ) : normalLine (u,t) = normalLine (-u,-t) := (flip_line ..).symm
example (u : Circle) : normalLine (u,2) ≠ normalLine (u,-2) := by
  rw [ne_eq,same_line]; rintro (h | h)
  · norm_num at h
  · have eq := congrArg (fun v : Circle => (v : ℂ)) h.1
    have e : (u : ℂ) = 0 := by change (u : ℂ) = -(u : ℂ) at eq; linear_combination eq / 2
    exact Circle.coe_ne_zero u e
example (A : Lines) : (marking A).2 ∈ A.val := (closest A).1
example (u : Circle) (t : ℝ) : ‖(marking (normalLine (u,t))).2‖ = |t| := by
  rw [← distance_read,offset]
example {ι : Type*} (f : ι → Lines) (F : Filter ι) (A : Lines) :
    Tendsto f F (𝓝 A) ↔ Tendsto (fun i => (marking (f i)).1) F (𝓝 (marking A).1) ∧
      Tendsto (fun i => (marking (f i)).2) F (𝓝 (marking A).2) := line_convergence ..
example : Lines ≃ₜ ↥({missing}ᶜ : Set P) := projective
example (u : Circle) (s : ℝ) : (projective (normalLine (u,s))).val =
    Projectivization.mk ℝ ((u:ℂ),-s) (fun h => Circle.coe_ne_zero u (congrArg Prod.fst h)) := by
  rw [projective_read]; rfl
example (t : ℝ) (h : t ≠ 0) : Projectivization.mk ℝ ((0 : ℂ),t) (by simp [h]) = missing := by
  apply not_not.mp; exact fun e => (not_missing ..).mp e rfl
example (s : I) (u : Circle) (r : ℝ) : deformation (s,normalLine (u,r)) =
    normalLine (u,(1-s.val)*r) := deformation_read ..
example (u : Circle) : throughOrigin (normalLine (u,0)) = normalLine (u,0) := by
  have h := deformation_read (1 : I) u 0; simpa using (deformation.map_one_left _).symm.trans h
example : compactified ∞ = missing := infinity_read
example (u : Circle) : Tendsto (fun t : ℝ => (projective (normalLine (u,t))).val) atTop
    (𝓝 missing) := by
  apply (projective_escape atTop _).mpr
  simpa only [offset] using (tendsto_abs_atTop_atTop : Tendsto abs atTop atTop)
example : Quot (fun p q : J × K => p.1.val = -1 ∧ q.1.val = 1 ∧ q.2.val = -p.2.val) ≃ₜ Lines :=
  openMobius
example (s : J) (t : K) : openMobius (Quot.mk _ (s,t)) = normalLine (arc s,t.val/(1-|t.val|)) :=
  mobius_read s t
example (s : J) : (0:ℂ) ∈ (openMobius (Quot.mk _ (s,⟨0,by norm_num⟩))).val := by
  rw [mobius_read,incidence]; simp
example (L : Lines) : compactified (OnePoint.some L) ≠ missing := by
  rw [finite_read]; exact (projective L).property

end AffineLineSpaceTest
