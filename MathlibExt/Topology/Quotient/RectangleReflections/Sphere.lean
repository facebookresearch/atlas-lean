/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.RectangleReflections.Faces
import Mathlib.Tactic

/-!
# A sphere parametrization of the pillowcase
-/

public noncomputable section
open Set Metric Function Topology WithLp
namespace Topology.RectangleReflections

local notation "E" => WithLp 1 ((ℝ × ℝ) × ℝ)
local notation "S" => sphere (0 : E) 1

private lemma base_norm (q : pillow) : ‖q.val.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.property.1
private lemma zero_edge (q : pillow) : q.val.2 = 0 ↔ ‖q.val.1‖ = 1 := by
  let u : board := ⟨q.val.1,q.property.1⟩
  have sq : q.val.2^2 = depth u.val^2 := q.property.2.trans (depth_sq u.property).symm
  rw [← seam_iff u]; constructor <;> intro h <;> rw [h] at sq <;> nlinarith

private def height (q : pillow) := if 0 ≤ q.val.2 then 1-‖q.val.1‖ else -(1-‖q.val.1‖)

private lemma height_continuous : Continuous height := by
  unfold height; apply Continuous.if_le <;> try fun_prop
  intro q eq; rw [(zero_edge q).mp eq.symm]; norm_num

private def toBall (q : pillow) : S :=
  ⟨toLp 1 (q.val.1,height q),by
    rw [mem_sphere_zero_iff_norm,prod_norm_eq_of_L1]
    change ‖q.val.1‖ + |height q| = 1
    have le := base_norm q
    have a := abs_of_nonneg (sub_nonneg.mpr le)
    unfold height; split <;> simp only [abs_neg, a] <;> ring⟩

private lemma face_height (s : Bool) (u : board) :
    height (face s u) = if s then 1-‖u.val‖ else -(1-‖u.val‖) := by
  have pos : 0 ≤ depth u.val := Real.sqrt_nonneg _
  cases s
  · change (if 0 ≤ -depth u.val then 1-‖u.val‖ else -(1-‖u.val‖)) = -(1-‖u.val‖)
    split_ifs with h
    · simp [(seam_iff u).mp (by linarith : depth u.val = 0)]
    · rfl
  · change (if 0 ≤ depth u.val then 1-‖u.val‖ else -(1-‖u.val‖)) = _; simp [pos]

private lemma sphere_sum (z : S) : ‖z.val.fst‖ + |z.val.snd| = 1 := by
  simpa only [prod_norm_eq_of_L1,Real.norm_eq_abs] using mem_sphere_zero_iff_norm.mp z.property

private def fromBall (z : S) : pillow :=
  face (decide (0 ≤ z.val.snd)) ⟨z.val.fst,mem_closedBall_zero_iff.mpr (by
    linarith [sphere_sum z,abs_nonneg z.val.snd])⟩

private lemma left_inverse (q : pillow) : fromBall (toBall q) = q := by
  let u : board := ⟨q.val.1,q.property.1⟩
  have read : fromBall (toBall q) = face (decide (0 ≤ height q)) u := rfl
  rw [read]; rcases face_cases q with up|dn
  · have k := congrArg height up; rw [face_height] at k
    have pos : 0 ≤ height q := by rw [k]; exact sub_nonneg.mpr (base_norm q)
    simpa [pos,u] using up.symm
  · have k := congrArg height dn; rw [face_height] at k
    by_cases pos : 0 ≤ height q
    · have e : ‖u.val‖ = 1 := by change height q = -(1-‖u.val‖) at k; linarith [base_norm q]
      rw [decide_eq_true pos]; exact ((face_seam.2.2 u u).mpr ⟨rfl,e⟩).trans dn.symm
    · simpa [pos,u] using dn.symm

private lemma right_inverse (z : S) : toBall (fromBall z) = z := by
  apply Subtype.ext; apply (WithLp.equiv 1 _).injective; refine Prod.ext rfl ?_
  change height (face _ _) = z.val.snd; rw [face_height]; dsimp only
  have h := sphere_sum z; by_cases k : 0 ≤ z.val.snd
  · simp [k]; rw [abs_of_nonneg k] at h; linarith
  · simp [k]; rw [abs_of_neg (lt_of_not_ge k)] at h; linarith

private def polySphere : pillow ≃ₜ S := by
  let e : pillow ≃ S := ⟨toBall,fromBall,left_inverse,right_inverse⟩
  haveI : CompactSpace pillow := marks_onto.compactSpace marks_continuous
  have cont : Continuous toBall := by
    unfold toBall; apply Continuous.subtype_mk
    exact (prod_continuous_toLp 1 _ _).comp
      ((continuous_fst.comp continuous_subtype_val).prodMk height_continuous)
  exact e.toHomeomorphOfContinuousClosed cont (cont.isClosedMap)

/-- **The rectangular pillowcase is homeomorphic to the ordinary two-sphere.**
The invariant surface obtained by simultaneous conjugation on the two-torus is homeomorphic to
the Euclidean unit sphere in three dimensions. Its two square faces correspond, before radial
change of norm, to the positive and negative faces of $\|u\|_\infty+|t|=1$.

Source: Derived here for the orientation-preserving orbit space posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov, [*Elementary Topology: Problem
Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf), the
authors' undated copy (the copy prints no edition or year), §29, Problem 29.7x, printed p. 158. -/
def sphere_chart : pillow ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  let e := prodContinuousLinearEquiv 1 ℝ (ℝ × ℝ) ℝ
  let d : ((ℝ × ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      change Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
      simp [Module.finrank_prod])
  exact polySphere.trans (e.trans d).unitSphereHomeomorph

end Topology.RectangleReflections
