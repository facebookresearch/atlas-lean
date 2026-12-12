/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Set
open scoped BigOperators

/-- **The best normalized Walsh separation margin is the distance to a convex hull.**
Give every cube input a sign and fix a finite band of Walsh labels. Multiply each input's
vector of band characters by its prescribed sign, and form the convex hull of these vectors.
The largest common signed score with coefficient norm at most one is the norm of a closest
point of the hull to zero. A strictly positive uniform margin exists exactly when the hull
omits zero; the maximum is attained even when the data cannot be strictly separated.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 5.7, p. 116, measures the number of parity terms in a
polynomial threshold representation. The maximum normalized margin for a prescribed finite
family of parity features and its convex-hull obstruction to strictly separating all labels are
proved here. -/
theorem walsh_separation_margin {n : ℕ} (B : Finset (Finset (Fin n))) (label : BoolCube n → Bool) :
    let E := EuclideanSpace ℝ B
    let F := fun x : BoolCube n =>
      (WithLp.toLp 2 (fun S : B => cubeVal (label x)*cubeChi n S x) : E)
    let K := convexHull ℝ (Set.range F)
    let ok := fun (a : ℝ) => ∃ w : E, ‖w‖ ≤ 1 ∧ ∀ x, a ≤ inner ℝ w (F x)
    ∃ z ∈ K, (∀ y ∈ K, ‖z‖ ≤ ‖y‖) ∧ IsGreatest {a : ℝ | ok a} ‖z‖ ∧
      ((∃ a, 0<a ∧ ok a) ↔ (0:E)∉K) := by
  classical
  intro E F K ok
  have cv : Convex ℝ K := convex_convexHull ..
  have incl x : F x∈K := subset_convexHull ℝ _ (Set.mem_range_self x)
  have cp : IsCompact K := (Set.finite_range F).isCompact_convexHull ℝ
  obtain ⟨z,hz,minz⟩ := exists_norm_eq_iInf_of_complete_convex
    (show K.Nonempty from ⟨_,incl (fun _ => true)⟩) cp.isComplete cv (0:E)
  have proj := (norm_eq_iInf_iff_real_inner_le_zero cv hz).mp minz
  have normle y (hy : y∈K) : ‖z‖≤‖y‖ := by
    have bound := ciInf_le (f := fun v : K => ‖(0:E)-v.val‖)
      ⟨0,Set.forall_mem_range.mpr fun v => norm_nonneg _⟩ (⟨y,hy⟩ : K)
    simpa only [zero_sub,norm_neg] using minz.le.trans bound
  have att : ok ‖z‖ := by
    by_cases zero : z=0
    · exact ⟨0,by simp,fun _ => by simp [zero]⟩
    have pos := norm_pos_iff.mpr zero
    refine ⟨‖z‖⁻¹ • z,by simp [norm_smul,pos.ne'],?_⟩
    intro x; rw [real_inner_smul_left,inv_mul_eq_div,le_div_iff₀ pos]
    have p := proj (F x) (incl x)
    simp only [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at p
    nlinarith only [p]
  have ceiling a (ha : ok a) : a≤‖z‖ := by
    obtain ⟨w,nw,vals⟩ := ha
    have half : Convex ℝ {y : E | a ≤ inner ℝ w y} := convex_halfSpace_ge
      ((innerSL ℝ w).toLinearMap.isLinear) a
    have v : a ≤ inner ℝ w z := convexHull_min (Set.range_subset_iff.mpr vals) half hz
    exact v.trans ((real_inner_le_norm _ _).trans (by
      simpa using mul_le_mul_of_nonneg_right nw (norm_nonneg z)))
  refine ⟨z,hz,normle,⟨att,fun a ha => ceiling a ha⟩,⟨?_,?_⟩⟩
  · rintro ⟨a,pa,ha⟩ h0; have b := normle 0 h0; simp only [norm_zero] at b
    linarith only [ceiling a ha,pa,b]
  · intro h0; exact ⟨_,norm_pos_iff.mpr (fun e => h0 (e ▸ hz)),att⟩

end BooleanCube
