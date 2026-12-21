/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.CollapsedRay.Comparison
import Mathlib.Tactic

/-!
# The marked bijection and its restriction off the exceptional point
-/

public noncomputable section
open Set Metric Complex Function Topology
namespace Topology.CollapsedPlaneRay

local notation "D" => Subtype (fun z : ℂ => z ∈ ball (0 : ℂ) 1)
local notation "Q" => Quotient (identify ray)

private lemma disk_not_top (w : D) : w.val ≠ I := by
  intro e; have h := mem_ball_zero_iff.mp w.property; rw [e, norm_I] at h; exact h.false

lemma value_eq_top (p : half) : disk_value p = I ↔ p.val.im = 0 := by
  constructor
  · intro h; by_contra ne
    have pos := lt_of_le_of_ne (show 0 ≤ p.val.im from p.property) (Ne.symm ne)
    exact disk_not_top _ ((value_inside p pos).symm.trans h)
  · exact value_zero p

lemma unique_top (q : Q) : (comparison q).val = I ↔ q = tip := by
  obtain ⟨p,rfl⟩ := point_quotient.surjective q
  rw [comparison_read, value_eq_top, point_eq_tip]

/-- **The comparison with the open disk and its top boundary point is bijective.**
The continuous comparison sends just the collapsed class to $i$ and maps the remaining classes
bijectively onto the open disk. In particular it is a bijection onto the proposed subspace,
although not a homeomorphism.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §22, Problem 22.7, printed p. 120,
which asks whether the two spaces are homeomorphic. -/
theorem comparison_bijective : Bijective comparison ∧ ∀ q, (comparison q).val = I ↔ q = tip := by
  refine ⟨⟨?_,?_⟩,unique_top⟩
  · intro q r eq; obtain ⟨a,rfl⟩ := point_quotient.surjective q
    obtain ⟨b,rfl⟩ := point_quotient.surjective r
    have e := congrArg Subtype.val eq; rw [comparison_read,comparison_read] at e
    by_cases h : a.val.im = 0
    · exact ((point_eq_tip a).mpr h).trans ((point_eq_tip b).mpr ((value_eq_top b).mp
        (e.symm.trans (value_zero a h)))).symm
    · have hp := lt_of_le_of_ne (show 0 ≤ a.val.im from a.property) (Ne.symm h)
      have ne : b.val.im ≠ 0 := fun hb => h ((value_eq_top a).mp (e.trans (value_zero b hb)))
      have kp := lt_of_le_of_ne (show 0 ≤ b.val.im from b.property) ne.symm
      rw [value_inside a hp,value_inside b kp] at e
      have eqv := interior_chart.injective (Subtype.ext e)
      exact congrArg point (Subtype.ext (congrArg (fun w : {z : ℂ // 0 < z.im} => w.val) eqv))
  · intro w; rcases w.property with d | top
    · let z := interior_chart.symm ⟨w.val,d⟩; let p : half := ⟨z.val,z.property.le⟩
      refine ⟨point p, Subtype.ext ?_⟩; rw [comparison_read,value_inside p z.property]
      exact congrArg Subtype.val (interior_chart.apply_symm_apply ⟨w.val,d⟩)
    · exact ⟨tip, Subtype.ext (comparison_tip.trans (show w.val = I from top).symm)⟩

/-- **Off the collapsed point the comparison is a homeomorphism onto the open disk.**
Delete the ray class in the quotient. The restriction of the marked comparison to this open
subspace gives a homeomorphism onto the ordinary open unit disk.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §22, Problem 22.7, printed p. 120,
which asks about the full spaces. -/
def punctured_chart : {q : Q // q ≠ tip} ≃ₜ D where
  toFun q := ⟨(comparison q.val).val,(comparison q.val).property.resolve_right fun h =>
    q.property ((unique_top q.val).mp h)⟩
  invFun w := ⟨point ⟨(interior_chart.symm w).val,(interior_chart.symm w).property.le⟩,
    fun h => (interior_chart.symm w).property.ne' ((point_eq_tip _).mp h)⟩
  right_inv w := by
    apply Subtype.ext; rw [comparison_read,value_inside _ (interior_chart.symm w).property]
    exact congrArg Subtype.val (interior_chart.apply_symm_apply w)
  left_inv q := by
    apply Subtype.ext; apply comparison_bijective.1.injective; apply Subtype.ext
    rw [comparison_read,value_inside _ (interior_chart.symm _).property]
    exact congrArg Subtype.val (interior_chart.apply_symm_apply _)
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk; apply point_quotient.continuous.comp
    apply Continuous.subtype_mk; exact continuous_subtype_val.comp interior_chart.symm.continuous

lemma punctured_read (q : {q : Q // q ≠ tip}) :
    (punctured_chart q).val = (comparison q.val).val := by rfl

end Topology.CollapsedPlaneRay
