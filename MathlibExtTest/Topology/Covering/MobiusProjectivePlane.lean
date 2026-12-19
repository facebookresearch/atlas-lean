/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.MobiusProjectivePlane
import Mathlib.Tactic

noncomputable section
open Set Function Topology MobiusProjectivePlane
namespace MobiusProjectivePlaneTest

-- The attaching map is an arbitrary parametrization of the actual projective equator.
variable (h : Circle ≃ₜ Axis)

example : IsCoveringMap (projection h) := (universal_cover h).isCoveringMap
example : SimplyConnectedSpace Total := totalSC
example (p : Space h) : Nat.card ((projection h) ⁻¹' {p}) = 4 := four_sheets h p
example (p : Space h) : Nonempty (FundamentalGroup (Space h) p ≃* Multiplicative (ZMod 4)) :=
  ⟨fundamental h p⟩

example (z : Circle) : bandIn h (rim z) = planeIn h (h z).val := attach h z
example (z : Circle) : planeChart h (axisParam z).val = (h z).val := extends_boundary h z
example (v : Globe) : projection axisParam (sphereAt false v) =
    planeIn axisParam (sphereLine v) := canonical_upper v

-- Both boundary circles are equators. No latitude off the equator belongs to the annulus.
example (b : Bool) (u : Circle) : sphereAt b (equator u) = bandAt u (endAt b) := junction b u
example (b : Bool) (v : Globe) (hv : v.val.2 ≠ 0) (u : Circle) (t : Icc (-1 : ℝ) 1) :
    sphereAt b v ≠ bandAt u t := by
  intro e
  have eq := (seam_only b v u t).mp e
  exact hv ((congrArg (fun w : Globe ↦ w.val.2) eq.1).trans (equator_height u))

-- The generator exchanges the two disjoint spheres; its square is antipodal on either one.
example (v : Globe) : deckEquiv h generator • sphereAt false v ≠ sphereAt false v := by
  rw [deck_top]; exact Ne.symm (spheres_disjoint v (rotate spin v))
example (b : Bool) (v : Globe) : deckEquiv h (generator ^ 2) • sphereAt b v =
    sphereAt b (anti v) := deck_square h b v
example : orderOf (deckEquiv h generator) = 4 := deck_order h

-- The core and the boundary have different loop classes, computed at their own lifts.
example : groupAt h baseLift (FundamentalGroup.fromPath (.mk (coreLoop h))) = generator :=
  core_class h
example : groupAt h rimLift (FundamentalGroup.fromPath (.mk (boundaryLoop h))) = generator ^ 2 :=
  boundary_class h
example : orderOf (FundamentalGroup.fromPath (.mk (boundaryLoop h))) = 2 := by
  rw [← orderOf_injective (groupAt h rimLift).toMonoidHom (groupAt h rimLift).injective]
  change orderOf (groupAt h rimLift (FundamentalGroup.fromPath (.mk (boundaryLoop h)))) = 2
  rw [boundary_class]
  rw [orderOf_pow]
  have hg : orderOf generator = 4 := ZMod.addOrderOf_one 4
  rw [hg]; decide

example (x : Total) (hx : projection h x ∈ range (bandIn h)) : ∃ z t, bandAt z t = x :=
  (above_band h x).mp hx
example (x : Total) (hx : projection h x ∈ range (planeIn h)) : ∃ b v, sphereAt b v = x :=
  (above_plane h x).mp hx

example (u : Circle) (t : Icc (-1 : ℝ) 1) (ht : t.val = 0) : bandPoint u t ∉ range rim := by
  rw [on_boundary, ht, abs_zero]
  norm_num

end MobiusProjectivePlaneTest
