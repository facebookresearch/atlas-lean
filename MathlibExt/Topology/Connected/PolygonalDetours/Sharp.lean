/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.PolygonalDetours.Distance
import Mathlib.Tactic

/-!
# Sharpness for a single deleted point
-/

public noncomputable section
open Set Module
namespace Topology.PolygonalDetours

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **No one bend works for all surviving endpoints after a single point deletion.**
Remove the origin from a real normed vector space and prescribe every surviving point as an
endpoint. There is no surviving bend visible by unobstructed straight segments from all those
endpoints, even though there is just one obstacle.

Source: Derived here to distinguish simultaneous from pointwise avoidance in connection with
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §14, Problems 14.24x–14.25x, printed
p. 80. -/
theorem no_universal : bends ({0}ᶜ : Set E) (fun _ : Unit => ({0} : AffineSubspace ℝ E)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr; intro z h
  obtain ⟨outside, visible⟩ := mem_bends.mp h
  have ne : z ≠ 0 := by simpa using outside ()
  have avoids := visible (-z) (show -z ∉ ({0} : Set E) from neg_ne_zero.mpr ne) ()
  have hit : (0 : E) ∈ segment ℝ (-z) z := midpoint_neg_self ℝ z ▸ midpoint_mem_segment (-z) z
  exact disjoint_left.mp avoids hit (by simp)

/-- **Opposite points in a punctured strictly convex space have an unattained two-link infimum.**
In a finite-dimensional strictly convex real normed space of dimension at least two, the
infimum of two-segment lengths from $x\ne0$ to $-x$ in the complement of the origin is their
ordinary distance, but no admissible bend realizes it.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §14, Problems 14.24x–14.25x, printed
p. 80. -/
theorem puncture_infimum [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E] (dim : 2 ≤ finrank ℝ E)
    {x : E} (hx : x ≠ 0) :
    IsGLB (costs {0}ᶜ x (-x)) (dist x (-x)) ∧ dist x (-x) ∉ costs {0}ᶜ x (-x) := by
  let F (_ : Unit) := ({0} : AffineSubspace ℝ E)
  have eq : univ \ ⋃ i, (F i : Set E) = {0}ᶜ := by simp [F, ← compl_eq_univ_sdiff]
  have gap (i : Unit) : finrank ℝ (F i).direction + 2 ≤ finrank ℝ E := by
    rw [show (F i).direction = ⊥ from AffineSubspace.direction_singleton (k := ℝ) (0 : E),
      finrank_bot, Nat.zero_add]
    exact dim
  constructor
  · rw [← eq]; apply cost_glb F gap isOpen_univ convex_univ
    · rw [eq]; exact hx
    · rw [eq]; exact neg_ne_zero.mpr hx
  · rw [attained_iff]; intro h
    have hit : (0 : E) ∈ segment ℝ x (-x) := midpoint_self_neg ℝ x ▸ midpoint_mem_segment x (-x)
    exact h hit rfl

end Topology.PolygonalDetours
