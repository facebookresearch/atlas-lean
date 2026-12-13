/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Sphere.DiskBoundaryQuotient
public import MathlibExt.Topology.Sphere.SuspensionQuotient
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic

/-! # Two parameter squares for the metric two-sphere -/

public noncomputable section

open AlgebraicTopology Topology Metric Set Function

namespace SphereCellulation

local notation "I" => unitInterval
local notation "S" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "P" => Fin 2 → ℝ
private def scale := iccHomeoI (-1 : ℝ) 1 (by norm_num)

private def asBall (p : I × I) : closedBall (0 : P) 1 :=
  ⟨![(scale.symm p.1).val, (scale.symm p.2).val], by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro j; fin_cases j
    · exact abs_le.mpr (scale.symm p.1).property
    · exact abs_le.mpr (scale.symm p.2).property⟩

private lemma ballC : Continuous asBall := by
  apply Continuous.subtype_mk; apply continuous_pi; intro j; fin_cases j
  · exact continuous_subtype_val.comp (scale.symm.continuous.comp continuous_fst)
  · exact continuous_subtype_val.comp (scale.symm.continuous.comp continuous_snd)

private lemma ball_inj : Injective asBall := by
  intro p q e
  have h (i : Fin 2) := congrArg (fun v : closedBall (0 : P) 1 ↦ v.val i) e
  exact Prod.ext (scale.symm.injective (Subtype.ext (h 0)))
    (scale.symm.injective (Subtype.ext (h 1)))

private lemma ball_onto : Surjective asBall := by
  intro v
  have h := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp
    (mem_closedBall_zero_iff.mp v.property)
  let u (j : Fin 2) : Icc (-1 : ℝ) 1 := ⟨v.val j, abs_le.mp (h j)⟩
  refine ⟨(scale (u 0), scale (u 1)), ?_⟩; apply Subtype.ext; funext j; fin_cases j
  · exact congrArg Subtype.val (scale.symm_apply_apply (u 0))
  · exact congrArg Subtype.val (scale.symm_apply_apply (u 1))

private def Border (p : I × I) : Prop :=
  p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1

private lemma ball_rim (p : I × I) : ‖(asBall p).val‖ = 1 ↔ Border p := by
  have h := mem_closedBall_zero_iff.mp (asBall p).property
  have k (s : I) : |2 * s.val - 1| < 1 ↔ s ≠ 0 ∧ s ≠ 1 := by
    rw [abs_lt]; constructor
    · rintro ⟨a, b⟩
      constructor <;> intro e <;> subst s <;>
        first | solve | norm_num at a | norm_num at b
    · rintro ⟨a, b⟩
      have l := lt_of_le_of_ne s.property.1 (fun e ↦ a (Subtype.ext e.symm))
      have u := lt_of_le_of_ne s.property.2 (fun e ↦ b (Subtype.ext e))
      constructor <;> linarith
  have lt : ‖(asBall p).val‖ < 1 ↔ ¬Border p := by
    rw [pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)]; simp only [Fin.forall_fin_two]
    have eq (t : I) : (scale.symm t).val = 2 * t.val - 1 := by
      simp [scale, iccHomeoI_symm_apply_coe]; ring
    change |(scale.symm p.1).val| < 1 ∧ |(scale.symm p.2).val| < 1 ↔ _
    rw [eq, eq, k, k]; unfold Border
    tauto
  exact
    ⟨fun e ↦ by by_contra a; exact (lt.mpr a).ne e, fun b ↦
      le_antisymm h (le_of_not_gt (fun l ↦ (lt.mp l) b))⟩

private lemma sphereRank :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ P + 1 := by simp

def pinchedSquare : C(I × I, S) :=
  ⟨fun p ↦
    diskBoundaryQuotientSphere P sphereRank (northPt 2) (Quotient.mk _ (asBall p)),
    (diskBoundaryQuotientSphere P sphereRank (northPt 2)).continuous.comp
      (continuous_quotient_mk'.comp ballC)⟩

lemma pinched_eq (p q : I × I) :
    pinchedSquare p = pinchedSquare q ↔
      p = q ∨
        ((p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) ∧
          (q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1)) := by
  change
    (diskBoundaryQuotientSphere P sphereRank (northPt 2)) _ =
        (diskBoundaryQuotientSphere P sphereRank (northPt 2)) _ ↔
      _
  rw [(diskBoundaryQuotientSphere P sphereRank (northPt 2)).injective.eq_iff,
    Quotient.eq]
  change asBall p = asBall q ∨ ‖(asBall p).val‖ = 1 ∧ ‖(asBall q).val‖ = 1 ↔ _
  rw [ball_inj.eq_iff, ball_rim, ball_rim]; rfl

lemma pinched_surj : Surjective pinchedSquare :=
  (diskBoundaryQuotientSphere P sphereRank (northPt 2)).surjective.comp
    (Quotient.mk_surjective.comp ball_onto)

private def angle : C(I, UnitAddCircle) :=
  ⟨fun t ↦ (t.val : UnitAddCircle),
    (AddCircle.continuous_mk' 1).comp continuous_subtype_val⟩

private def directions :
    UnitAddCircle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype (p := fun z : ℂ ↦
      z ∈ sphere 0 1) (q := fun z ↦ z ∈ sphere 0 1)
      (by intro z; rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]; simp))

private lemma angleOnto : Surjective angle := by
  intro a; obtain ⟨r, hr, e⟩ := (AddCircle.coe_image_Icc_eq (1 : ℝ) 0).ge (mem_univ a)
  exact ⟨⟨r, by simpa using hr⟩, e⟩

private lemma angle_eq (s t : I) :
    angle s = angle t ↔ s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have unique {a b : I} (ha : a ≠ 1) (hb : b ≠ 1) (e : angle a = angle b) : a = b := by
    have mem (u : I) (hu : u ≠ 1) : u.val ∈ Ico 0 (0 + 1 : ℝ) :=
      ⟨u.property.1, by simpa using lt_of_le_of_ne u.property.2 (fun h ↦ hu (Subtype.ext h))⟩
    exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (mem a ha) (mem b hb)).mp e)
  have ends : angle 1 = angle 0 := AddCircle.coe_period 1
  constructor
  · intro e
    by_cases hs : s = 1
    · subst s; by_cases ht : t = 1
      · exact .inl ht.symm
      · exact .inr (.inr ⟨rfl, unique ht zero_ne_one (e.symm.trans ends)⟩)
    · by_cases ht : t = 1
      · subst t; exact .inr (.inl ⟨unique hs zero_ne_one (e.trans ends), rfl⟩)
      · exact .inl (unique hs ht e)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact ends.symm
    · exact ends

def meridianSquare : C(I × I, S) :=
  (sphereSuspensionQuotientMap 1).comp
    ⟨fun p ↦ (directions (angle p.1), p.2),
      (directions.continuous.comp (angle.continuous.comp continuous_fst)).prodMk
        continuous_snd⟩

lemma meridian_eq (p q : I × I) :
    meridianSquare p = meridianSquare q ↔
      p.2 = q.2 ∧
        (p.2 = 0 ∨ p.2 = 1 ∨ p.1 = q.1 ∨ (p.1 = 0 ∧ q.1 = 1) ∨ (p.1 = 1 ∧ q.1 = 0)) := by
  constructor
  · intro e; obtain ⟨h, k⟩ := sphereSuspensionQuotientMap_eq 1 _ _ e
    refine
      ⟨h, k.imp_right (Or.imp_right (fun u ↦ (angle_eq ..).mp (directions.injective u)))⟩
  · rintro ⟨h, k⟩; rcases p with ⟨s, t⟩; rcases q with ⟨r, t'⟩; change t = t' at h
    subst t'; rcases k with h | h | h
    · change t = 0 at h; subst t; simp [meridianSquare]
    · change t = 1 at h; subst t; simp [meridianSquare]
    · exact
        congrArg (fun z ↦ sphereSuspensionQuotientMap 1 (directions z, t))
          ((angle_eq ..).mpr h)

lemma meridian_surj : Surjective meridianSquare :=
  (sphereSuspensionQuotientMap_isQuotientMap 1).surjective.comp
    ((directions.surjective.comp angleOnto).prodMap surjective_id)

lemma pinched_pole (p : I × I) :
    pinchedSquare p = northPt 2 ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 :=
  (diskBoundaryQuotientSphere_eq_pole_iff P sphereRank (northPt 2) (asBall p)).trans
    (ball_rim p)

lemma meridian_poles (s : I) :
    meridianSquare (s, 0) = southPt 2 ∧ meridianSquare (s, 1) = northPt 2 :=
  ⟨sphereSuspensionQuotientMap_zero 1 _, sphereSuspensionQuotientMap_one 1 _⟩

lemma meridian_direction (s t : I) :
    ∃ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      w.val =
          Complex.orthonormalBasisOneI.repr
            (AddCircle.toCircle (s.val : UnitAddCircle) : ℂ) ∧
        meridianSquare (s, t) = sphereSuspensionQuotientMap 1 (w, t) := by
  refine ⟨directions (angle s), ?_, rfl⟩
  change
    Complex.orthonormalBasisOneI.repr
        ((AddCircle.homeomorphCircle one_ne_zero (s.val : UnitAddCircle) : Circle) : ℂ) =
      _
  rw [AddCircle.homeomorphCircle_apply]

/-- **A collapsed boundary and a meridian seam on the two-sphere.**

Consider two square parameterizations of the metric two-sphere. In the disk-quotient
parameterization, points on the left and right sides both go to the north pole, whatever their
heights. In the suspension parameterization, the point at height $s$ on the left side equals
the point at height $t$ on the right side if and only if $s=t$.

Source: Derived here for the cell-count construction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, Chapter 0, Exercise 14, printed p. 19. -/
lemma two_seams (s t : I) : pinchedSquare (0, s) = AlgebraicTopology.northPt 2 ∧
    pinchedSquare (1, t) = AlgebraicTopology.northPt 2 ∧
    (meridianSquare (0, s) = meridianSquare (1, t) ↔ s = t) := by
  refine ⟨(pinched_pole _).mpr (.inl rfl), (pinched_pole _).mpr (.inr (.inl rfl)), ?_⟩
  rw [meridian_eq]; exact and_iff_left (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))

end SphereCellulation
