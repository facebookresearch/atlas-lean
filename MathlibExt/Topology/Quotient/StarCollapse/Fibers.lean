/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.StarCollapse.Deformation
import Mathlib.Tactic

/-!
# Exact fibers on every ray, including at the center
-/

public noncomputable section
open Set Metric NormedSpace Function
open scoped unitInterval
namespace Topology.StarCollapse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a x y : E} {A : Set E} {t : I}

private lemma ratio_point (h : normalize (x - a) = normalize (y - a)) (hy : y ≠ a) :
    x = a + (‖x - a‖ / ‖y - a‖) • (y - a) := by
  have hn : ‖y - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
  calc
    x = a + ‖x - a‖ • normalize (x - a) := by simp
    _ = a + (‖x - a‖ / ‖y - a‖) • (‖y - a‖ • normalize (y - a)) := by
      rw [h, smul_smul, div_mul_cancel₀ _ hn]
    _ = _ := by simp

private lemma ordered (hs : StarConvex ℝ a A) (ha : a ∈ A)
    (hx : 0 < radius a A t x) (hr : radius a A t x = radius a A t y)
    (hd : normalize (x - a) = normalize (y - a)) : ‖y - a‖ ≤ ‖x - a‖ := by
  by_contra! h
  have hy : 0 < ‖y - a‖ := (norm_nonneg _).trans_lt h
  let k := ‖x - a‖ / ‖y - a‖
  have hk : 0 ≤ k := div_nonneg (norm_nonneg _) hy.le
  have hk' : k < 1 := (div_lt_one hy).mpr h
  have eq := ratio_point hd (fun e => by simp [e] at hy)
  have H := radius_shrink hs ⟨a, ha⟩ t y hk hk'.le
  rw [← eq, ← hr] at H; linarith [mul_lt_of_lt_one_left hx hk']

lemma injective_off_center (hs : StarConvex ℝ a A) (ha : a ∈ A)
    (e : radial a A t x = radial a A t y) (hn : radial a A t x ≠ a) : x = y := by
  have hx : 0 < radius a A t x := radial_dist ha t x ▸ dist_pos.mpr hn
  have hr : radius a A t x = radius a A t y := by rw [← radial_dist ha, e, radial_dist ha]
  have hy : 0 < radius a A t y := hr ▸ hx
  have hd : normalize (x - a) = normalize (y - a) := by
    rw [← radial_direction hx, e, radial_direction hy]
  have he := le_antisymm (ordered hs ha hy hr.symm hd.symm) (ordered hs ha hx hr hd)
  have d : x - a = y - a := by rw [← norm_smul_normalize (x - a), hd, he, norm_smul_normalize]
  exact sub_left_inj.mp d

/-- **The only identifications at the final time are within the collapsed star-shaped set.**
For a closed set $A$ star-shaped about $a\in A$ in a real normed space, two points have the same
final radial image if and only if they are equal or both belong to $A$.

Source: Derived here for the planar collapses posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.5(1–5), printed p. 120. -/
theorem final_fiber (hs : StarConvex ℝ a A) (ha : a ∈ A) (hA : IsClosed A) (x y : E) :
    radial a A 1 x = radial a A 1 y ↔ x = y ∨ x ∈ A ∧ y ∈ A := by
  constructor
  · intro e; by_cases h : radial a A 1 x = a
    · exact Or.inr ⟨(at_center_iff ha hA x).mp h, (at_center_iff ha hA y).mp (e ▸ h)⟩
    · exact Or.inl (injective_off_center hs ha e h)
  · rintro (rfl | ⟨hx, hy⟩); · rfl
    exact ((at_center_iff ha hA x).mpr hx).trans ((at_center_iff ha hA y).mpr hy).symm

lemma before_injective (hs : StarConvex ℝ a A) (ha : a ∈ A) (ht : t < 1) :
    Injective (radial a A t) := by
  have center {z : E} (hz : radial a A t z = a) : z = a := by
    have H := radial_dist ha t z; rw [hz, dist_self, radius] at H
    by_contra h
    have hpos := mul_pos (sub_pos.mpr (show (t : ℝ) < 1 from ht)) (dist_pos.mpr h)
    linarith [mul_nonneg t.2.1 (infDist_nonneg (x := z) (s := A))]
  intro x y e; by_cases hx : radial a A t x = a
  · exact (center hx).trans (center (e ▸ hx)).symm
  · exact injective_off_center hs ha e hx

end Topology.StarCollapse
