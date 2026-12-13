/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.DiskSymmetry.Rotation
public import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Tactic

/-!
# Rounding the folded target of a reflection
-/

public noncomputable section
open Set Metric Complex Filter Topology
open scoped ComplexConjugate
namespace Topology.DiskSymmetry
local notation "D" => closedBall (0 : ℂ) 1
local notation "H" => {x : D // 0 ≤ Complex.im (Subtype.val x)}

-- The target is first kept as a half-ball, so that the real mirror is not lost in rounding.
def roundCut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (l : E →L[ℝ] ℝ)
    (c : E) (hc : ‖c‖ < 1) (hl : 0 < l c) :
    {x : closedBall (0 : E) 1 // 0 ≤ l x.val} ≃ₜ closedBall (0 : E) 1 := by
  let B := closedBall (0 : E) 1
  let K := B ∩ (l ⁻¹' Ici 0)
  have hconv : Convex ℝ K := (convex_closedBall ..).inter ((convex_Ici (0 : ℝ)).linear_preimage _)
  have hopen : IsOpen (ball (0 : E) 1 ∩ (l ⁻¹' Ioi 0)) := isOpen_ball.inter
    (isOpen_Ioi.preimage l.continuous)
  have hne : (interior K).Nonempty := ⟨c, interior_maximal
    (inter_subset_inter ball_subset_closedBall (preimage_mono Ioi_subset_Ici_self)) hopen
    ⟨mem_ball_zero_iff.mpr hc, hl⟩⟩
  have hcl : IsClosed K := isClosed_closedBall.inter (isClosed_Ici.preimage l.continuous)
  have ex := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne
    (isBounded_closedBall.subset inter_subset_left)
  let e := ex.choose
  have he : e '' K = B := hcl.closure_eq ▸ ex.choose_spec.2.1
  let unnest : {x : B // 0 ≤ l x.val} ≃ₜ K := {
    toFun x := ⟨x.val.val, x.val.property, x.property⟩
    invFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact unnest.trans ((e.image K).trans (Homeomorph.setCongr he))

private lemma height_pos : 0 < Complex.imCLM ((1 / 2 : ℝ) • Complex.I) := by
  norm_num [Complex.real_smul]
private lemma height_small : ‖(1 / 2 : ℝ) • Complex.I‖ < 1 := by norm_num [norm_smul]

def roundHalf : H ≃ₜ D := roundCut Complex.imCLM _ height_small height_pos

/-- **Reflection across the real diameter gives a disk quotient homeomorphic to the disk.**
Identify each point of the closed complex unit disk with its complex conjugate. The resulting
quotient is homeomorphic to the closed disk.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.9(2), printed p. 121. -/
def reflectionDisk : Quot (fun x y : D => y.val = conj x.val) ≃ₜ D := by
  refine (present _ folding folding_onto ?_ ?_).trans roundHalf
  · intro x y h; exact Subtype.ext (Subtype.ext ((fold_eq ..).mpr (Or.inr h)))
  · intro x y h; have e := congrArg (fun z : H => z.val.val) h
    rcases (fold_eq x.val y.val).mp e with eq | eq
    · rw [Subtype.ext eq]
    · exact Quot.sound eq

lemma reflection_read (x : D) : reflectionDisk (Quot.mk _ x) = roundHalf (folding x) := by
  simp [reflectionDisk, present_read]

end Topology.DiskSymmetry
