/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Category.TopCat.Sphere
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! # The product disk with its two boundary faces -/
noncomputable section
universe u
open Set Metric Topology Function TopCat

namespace DiskFamily

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev ballD (V : Type*) [NormedAddCommGroup V] := closedBall (0 : V) 1

private lemma round (r j : ℕ) : ∃ e : (E r × E j) ≃ₜ E (r + j),
    e '' ballD _ = ballD _ ∧ e '' sphere 0 1 = sphere 0 1 := by
  let L : (E r × E j) ≃L[ℝ] E (r + j) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let V := L '' Metric.ball 0 1
  have ho : IsOpen V := L.toHomeomorph.isOpenMap _ isOpen_ball
  have hc : Convex ℝ V := (convex_ball _ _).linear_image L.toLinearMap
  have hn : (interior V).Nonempty := by
    rw [ho.interior_eq]; exact (nonempty_ball.mpr zero_lt_one).image _
  have hb := L.toContinuousLinearMap.lipschitzWith.isBounded_image
    (isBounded_ball (x := (0 : E r × E j)) (r := (1 : ℝ)))
  obtain ⟨h, _, hd, hs⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hn hb
  refine ⟨L.toHomeomorph.trans h, ?_, ?_⟩
  · change (h ∘ L.toHomeomorph) '' closedBall 0 1 = _
    rw [image_comp, ← closure_ball (0 : E r × E j) one_ne_zero, L.toHomeomorph.image_closure]
    exact hd
  · change (h ∘ L.toHomeomorph) '' sphere 0 1 = _
    rw [image_comp, ← frontier_ball (0 : E r × E j) one_ne_zero, L.toHomeomorph.image_frontier]
    exact hs

private lemma rim_iff (n : ℕ) (x : disk.{u} n) : x ∈ range (diskBoundaryInclusion n) ↔
    x.down.val ∈ sphere 0 1 := by
  constructor
  · rintro ⟨y, rfl⟩; exact y.down.property
  · intro h; exact ⟨ULift.up ⟨x.down.val, h⟩, rfl⟩

/-- **The full boundary of a product of disks is the union of its two faces.**
The product of a closed $r$-disk and a closed $j$-disk is homeomorphic to a closed
$(r+j)$-disk by a homeomorphism under which the entire boundary is precisely the
union of the parameter boundary and the cell boundary. This includes zero-dimensional disks.

Source: Derived here for the family version of the extension lemma in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §4.1, Lemma 4.7, p. 348. -/
public theorem product_pair (r j : ℕ) : ∃ e : (disk.{u} r × disk.{u} j) ≃ₜ disk.{u} (r + j),
    ∀ p, e p ∈ range (diskBoundaryInclusion (r + j)) ↔
      p.1 ∈ range (diskBoundaryInclusion r) ∨ p.2 ∈ range (diskBoundaryInclusion j) := by
  obtain ⟨h, hd, hs⟩ := round r j
  let down : disk.{u} r × disk.{u} j ≃ₜ ballD (E r) × ballD (E j) :=
    Homeomorph.ulift.prodCongr Homeomorph.ulift
  let pair := (Homeomorph.Set.prod (ballD (E r)) (ballD (E j))).symm
  let rd : ↥(ballD (E r) ×ˢ ballD (E j)) ≃ₜ ballD (E (r + j)) := h.subtype (fun p ↦ by
    change p ∈ closedBall 0 1 ×ˢ closedBall 0 1 ↔ h p ∈ closedBall 0 1
    rw [closedBall_prod_same]; change p ∈ ballD _ ↔ h p ∈ ballD (E (r + j))
    rw [← hd, h.injective.mem_set_image])
  let e : disk.{u} r × disk.{u} j ≃ₜ disk.{u} (r + j) :=
    ((down.trans pair).trans rd).trans Homeomorph.ulift.symm
  refine ⟨e, fun p ↦ ?_⟩; rw [rim_iff, rim_iff, rim_iff]
  change h (p.1.down.val, p.2.down.val) ∈ sphere 0 1 ↔ _
  rw [← hs, h.injective.mem_set_image, sphere_prod]
  exact or_congr (and_iff_left p.2.down.property) (and_iff_right p.1.down.property)

end DiskFamily
end
