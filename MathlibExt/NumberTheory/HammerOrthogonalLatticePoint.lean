/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic

/-!
# Rotating a body onto a coordinate vector

A body larger than the unit ball has a point outside its closure, since the sphere has
measure zero. Symmetry and convexity supply the radial contraction to the unit sphere.
-/

namespace MetaMathlibExt
open MeasureTheory Metric Set
open scoped RealInnerProductSpace

/-- **An orthogonal image of a sufficiently large symmetric body contains a coordinate vector.**
If $\Omega\subset\mathbb R^n$, $n\ge1$, is convex, centrally symmetric and of volume greater than
that of the Euclidean unit ball, then some orthogonal image $M\Omega$ contains the first standard
unit vector $e_1$, a nonzero lattice point. The strict comparison with the Euclidean unit ball is
essential.

Source: Pete L. Clark, *Number Theory: A Contemporary Introduction*, Chapter 13,
Theorem 13.15 (Hammer), p. 169, with the definition of convex body on p. 161,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf>.
Clark states the theorem without proof; the proof, the choice of $e_1$ and the omission of
boundedness are derived here. -/
public theorem orthogonal_image_contains_nonzero_lattice_point_of_volume_gt_unit_ball
    {n : ℕ} (hn : 0 < n) (S : Set (EuclideanSpace ℝ (Fin n)))
    (conv : Convex ℝ S) (sym : ∀ x ∈ S, -x ∈ S)
    (large : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) < volume S) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) ∈ U '' S := by
  classical
  let i : Fin n := ⟨0,hn⟩
  have nonemptyI : Nonempty (Fin n) := ⟨i⟩
  have hvol := Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : EuclideanSpace ℝ (Fin n)) 1
  obtain ⟨x,hx,hnx⟩ : ∃ x ∈ S, 1 < ‖x‖ := by
    by_contra! h
    have H : S ⊆ closedBall 0 1 := fun y hy ↦ by simpa [mem_closedBall,dist_zero_right] using h y hy
    exact large.not_ge (hvol ▸ measure_mono H)
  have hz : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := by
    have H := conv hx (sym x hx) (a := (1/2:ℝ)) (b := (1/2:ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    simpa using H
  let y := ‖x‖⁻¹ • x
  have ny : ‖y‖ = 1 := by
    simp [y,norm_smul,ne_of_gt (by linarith : 0 < ‖x‖)]
  have hy : y∈S := by
    simpa [y] using conv hz hx (a:=1-‖x‖⁻¹) (b:=‖x‖⁻¹)
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hnx.le)) (by positivity) (by ring)
  let e := EuclideanSpace.single i (1:ℝ)
  have ne : ‖e‖ = 1 := by simp [e]
  exact ⟨Submodule.reflection (ℝ ∙ (y-e))ᗮ,y,hy,Submodule.reflection_sub (ny.trans ne.symm)⟩

end MetaMathlibExt
