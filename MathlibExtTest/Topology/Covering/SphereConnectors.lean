/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Covering.SphereConnectors
import Mathlib.Tactic

noncomputable section
open SphereConnectors Set Function AlgebraicTopology
namespace SphereConnectorTest
local notation "V₂" => EuclideanSpace ℝ (Fin 2)
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "S₁" => Set.Elem (Metric.sphere (0 : V₂) 1)
local notation "S₂" => Set.Elem (Metric.sphere (0 : V₃) 1)

-- With the diameter in the last direction, its midpoint is the Euclidean origin on every lift.
example (g : FreeGroup Unit) :
    (diameterCover (northPt 2) (connector g () ⟨1 / 2, by norm_num, by norm_num⟩)).val = 0 := by
  rw [diameter_edge]; norm_num

example (g : FreeGroup Unit) (t : unitInterval) :
    (diameterCover (northPt 2) (connector g () t)).val =
      (2 * t.val - 1) • (northPt 2).val := diameter_edge _ _ _

-- Translating the sphere and doubling its radius still sends the midpoint to its centre.
example (c : V₃) (g : FreeGroup Unit) :
    (scaledCover (northPt 2) c 2 (by norm_num)
      (connector g () ⟨1 / 2, by norm_num, by norm_num⟩)).val = c := by
  rw [scaled_edge]; norm_num

example (g : FreeGroup Unit) : FreeGroup.equivIntOfUnique (g * FreeGroup.of () * FreeGroup.of ()) =
    FreeGroup.equivIntOfUnique g + 2 := by rw [line_step, line_step]; omega

-- A deck translation changes the sphere label, not the point on the sphere.
example (x : S₂) : translate (FreeGroup.of false) • sphere (FreeGroup.of true) x =
    sphere (FreeGroup.of false * FreeGroup.of true) x := translate_sphere _ _ _

example (g : FreeGroup Bool) : connector g true 1 = sphere (g * FreeGroup.of true) (northPt 2) :=
  (connector g true).target

-- Distinct connector orderings land on distinct spheres in the four-valent tree.
private lemma noncommute : FreeGroup.of false * FreeGroup.of true ≠
    FreeGroup.of true * FreeGroup.of false := by
  let f : Bool → Equiv.Perm (Fin 3) := Bool.rec (Equiv.swap 0 1) (Equiv.swap 1 2)
  intro e
  have h := congrArg (fun x : FreeGroup Bool ↦ FreeGroup.lift f x 0) e
  simp only [map_mul, FreeGroup.lift_apply_of] at h
  exact (by decide : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 ≠
    (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0) h

example (x y : S₂) : sphere (FreeGroup.of false * FreeGroup.of true) x ≠
    sphere (FreeGroup.of true * FreeGroup.of false) y :=
  fun h ↦ noncommute ((separated_spheres _ _ _ _).mp h).1

-- A literal round circle in the xz-plane: (1+u,0,1+v), where u²+v²=1.
-- It meets the unit sphere exactly at (1,0,0) and (0,0,1), not at antipodal points.
private def round : C(S₁, V₃) :=
  ⟨fun u ↦ WithLp.toLp 2 ![1 + u.val 0, 0, 1 + u.val 1], by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi; intro i; fin_cases i <;> dsimp <;> fun_prop⟩
private lemma round_inj : Injective round := by
  intro u v e; apply Subtype.ext; ext i; fin_cases i
  · have h : 1 + u.val 0 = 1 + v.val 0 := congrArg (fun p : V₃ ↦ p 0) e
    exact add_left_cancel h
  · have h : 1 + u.val 1 = 1 + v.val 1 := congrArg (fun p : V₃ ↦ p 2) e
    exact add_left_cancel h
private abbrev unitSphere := ContinuousMap.subtypeVal (Metric.sphere (0 : V₃) 1)
private abbrev east : V₃ := EuclideanSpace.single 0 1
private abbrev north : V₃ := EuclideanSpace.single 2 1
private lemma distinct_marks : east ≠ north := by
  intro e; have h := congrArg (fun v : V₃ ↦ v 0) e; norm_num [PiLp.single_apply] at h
private lemma marks : range unitSphere ∩ range round = {east, north} := by
  ext x; constructor
  · rintro ⟨⟨v, hv⟩, u, rfl⟩
    have normu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    have normr : ‖round u‖ = 1 := hv ▸ mem_sphere_zero_iff_norm.mp v.property
    have hu := EuclideanSpace.real_norm_sq_eq u.val
    have h := EuclideanSpace.real_norm_sq_eq (round u)
    rw [normu, Fin.sum_univ_two] at hu
    rw [normr, Fin.sum_univ_three] at h
    change (1 : ℝ) ^ 2 = (1 + u.val 0) ^ 2 + 0 ^ 2 + (1 + u.val 1) ^ 2 at h
    have sum : u.val 0 + u.val 1 = -1 := by nlinarith
    have prod : u.val 0 * u.val 1 = 0 := by nlinarith [congrArg (· ^ 2) sum]
    rcases mul_eq_zero.mp prod with e | e
    · left; ext i; fin_cases i <;> simp [round, e]; linarith
    · right; ext i; fin_cases i <;> simp [round, e]; linarith
  · rintro (rfl | h)
    · refine ⟨⟨⟨east, by simp⟩, rfl⟩, ⟨EuclideanSpace.single 1 (-1),
        by simp⟩, ?_⟩
      ext i; fin_cases i <;> norm_num [round, PiLp.single_apply]
    · have e : x = north := h; subst x
      refine ⟨⟨⟨north, by simp⟩, rfl⟩, ⟨EuclideanSpace.single 0 (-1),
        by simp⟩, ?_⟩
      ext i; fin_cases i <;> norm_num [round, PiLp.single_apply]
private abbrev cover := circleCover unitSphere round Subtype.val_injective round_inj
  east north distinct_marks marks
example : IsCoveringMap cover ∧ Surjective cover :=
  ⟨(circle_universal ..).1, (circle_universal ..).2.1⟩
example (g : FreeGroup Bool) : (cover (sphere g (southPt 2))).val = east ∧
    (cover (sphere g (northPt 2))).val = north := circle_poles ..
example (g h : FreeGroup Bool) (t : unitInterval) (ht : t ≠ 0) (ht' : t ≠ 1) :
    cover (connector g false t) ≠ cover (connector h true t) := by
  intro e
  have h := (circle_arc_eq unitSphere round Subtype.val_injective round_inj
    east north distinct_marks marks g h false true t t).mp e
  simpa [ht, ht'] using h.2
example (g : FreeGroup Bool) : cover (circleLap g 0) = cover (circleLap g 1) :=
  lap_projects_closed ..
example (g : FreeGroup Bool) : circleLap g 1 =
    sphere (g * FreeGroup.of false * (FreeGroup.of true)⁻¹) (southPt 2) := (circleLap g).target

end SphereConnectorTest
