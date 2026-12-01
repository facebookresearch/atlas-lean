/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Adam Kiezun, Muse Spark 1.3
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Topology.FixedPoint.Brouwer

@[expose] public section

namespace MathlibExt.Topology.FixedPoint

open scoped InnerProductSpace

section Proj

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
variable (hK_nonempty : K.Nonempty) (hK_compact : IsCompact K)
  (hK_convex : Convex ℝ K)

/-- Nearest-point projection onto a nonempty compact convex set: a choice of minimizer. -/
private noncomputable def projPt :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun x => Classical.choose
    (exists_norm_eq_iInf_of_complete_convex hK_nonempty hK_compact.isComplete
      hK_convex x)

/-- The projection lands in `K`. -/
private theorem projPt_mem (x : EuclideanSpace ℝ (Fin n)) :
    projPt hK_nonempty hK_compact hK_convex x ∈ K :=
  (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex hK_nonempty hK_compact.isComplete
      hK_convex x)).1

/-- The projection attains the infimum distance. -/
private theorem projPt_norm_eq (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - projPt hK_nonempty hK_compact hK_convex x‖ = ⨅ w : K, ‖x - w‖ :=
  (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex hK_nonempty hK_compact.isComplete
      hK_convex x)).2

/-- Variational characterization of the projection. -/
private theorem projPt_inner_le (x : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ K) :
    ⟪x - projPt hK_nonempty hK_compact hK_convex x,
      w - projPt hK_nonempty hK_compact hK_convex x⟫_ℝ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hK_convex
    (projPt_mem hK_nonempty hK_compact hK_convex x)).mp
    (projPt_norm_eq hK_nonempty hK_compact hK_convex x) w hw

end Proj

section FixLip

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
variable (hK_nonempty : K.Nonempty) (hK_compact : IsCompact K)
  (hK_convex : Convex ℝ K)

/-- The projection fixes every point of `K`. -/
private theorem projPt_eq_self {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) :
    projPt hK_nonempty hK_compact hK_convex x = x := by
  have h := projPt_inner_le hK_nonempty hK_compact hK_convex x hx
  have h0 : x - projPt hK_nonempty hK_compact hK_convex x = 0 :=
    real_inner_self_nonpos.mp h
  exact (sub_eq_zero.mp h0).symm

/-- The projection is non-expansive. -/
private theorem projPt_dist_le (x y : EuclideanSpace ℝ (Fin n)) :
    dist (projPt hK_nonempty hK_compact hK_convex x)
        (projPt hK_nonempty hK_compact hK_convex y) ≤ dist x y := by
  set a := projPt hK_nonempty hK_compact hK_convex x with ha
  set b := projPt hK_nonempty hK_compact hK_convex y with hb
  have ham : a ∈ K := projPt_mem hK_nonempty hK_compact hK_convex x
  have hbm : b ∈ K := projPt_mem hK_nonempty hK_compact hK_convex y
  have h1 : ⟪x - a, b - a⟫_ℝ ≤ 0 :=
    projPt_inner_le hK_nonempty hK_compact hK_convex x hbm
  have h2 : ⟪y - b, a - b⟫_ℝ ≤ 0 :=
    projPt_inner_le hK_nonempty hK_compact hK_convex y ham
  have key : ⟪a - b, a - b⟫_ℝ ≤ ⟪x - y, a - b⟫_ℝ := by
    have e : ⟪x - y, a - b⟫_ℝ - ⟪a - b, a - b⟫_ℝ
        = -(⟪x - a, b - a⟫_ℝ + ⟪y - b, a - b⟫_ℝ) := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    linarith
  have hsq : ‖a - b‖ ^ 2 ≤ ‖x - y‖ * ‖a - b‖ := by
    rw [← real_inner_self_eq_norm_sq]
    exact le_trans key (real_inner_le_norm _ _)
  have hle : ‖a - b‖ ≤ ‖x - y‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (a - b)) with h0 | hpos
    · rw [← h0]; exact norm_nonneg _
    · have h2' : ‖a - b‖ * ‖a - b‖ ≤ ‖x - y‖ * ‖a - b‖ := by
        rwa [pow_two] at hsq
      exact le_of_mul_le_mul_right h2' hpos
  rwa [dist_eq_norm, dist_eq_norm]

/-- The projection is 1-Lipschitz. -/
private theorem projPt_lipschitz :
    LipschitzWith 1 (projPt hK_nonempty hK_compact hK_convex) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa using projPt_dist_le hK_nonempty hK_compact hK_convex x y

/-- The projection is continuous. -/
private theorem projPt_continuous :
    Continuous (projPt hK_nonempty hK_compact hK_convex) :=
  (projPt_lipschitz hK_nonempty hK_compact hK_convex).continuous

end FixLip

section Radius

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
variable (hK_compact : IsCompact K)

/-- Radius of a closed ball around the origin containing `K`, at least `1`. -/
private noncomputable def ballRadius : ℝ :=
  max (Classical.choose (hK_compact.isBounded.subset_closedBall 0)) 1

private theorem ballRadius_ge_one : 1 ≤ ballRadius hK_compact :=
  le_max_right _ _

private theorem ballRadius_pos : 0 < ballRadius hK_compact :=
  lt_of_lt_of_le zero_lt_one (ballRadius_ge_one hK_compact)

private theorem subset_closedBall_radius :
    K ⊆ Metric.closedBall 0 (ballRadius hK_compact) := by
  refine Set.Subset.trans
    (Classical.choose_spec (hK_compact.isBounded.subset_closedBall 0))
    (Metric.closedBall_subset_closedBall (le_max_left _ _))

end Radius

section Main

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

/-- Brouwer fixed-point theorem for nonempty compact convex sets in Euclidean space. -/
theorem brouwer_fixedPoint_of_isCompact_convex
    (hK_nonempty : K.Nonempty) (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : ContinuousOn f K) (hf_maps : Set.MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  set R := ballRadius hK_compact with hR
  have hRpos : 0 < R := hR ▸ ballRadius_pos hK_compact
  have hKR : K ⊆ Metric.closedBall 0 R := hR ▸ subset_closedBall_radius hK_compact
  have hPmem : ∀ x : EuclideanSpace ℝ (Fin n),
      projPt hK_nonempty hK_compact hK_convex x ∈ K :=
    fun x => projPt_mem hK_nonempty hK_compact hK_convex x
  have hmem : ∀ u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      R⁻¹ • f (projPt hK_nonempty hK_compact hK_convex
        (R • (u : EuclideanSpace ℝ (Fin n))))
        ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro u
    have hnorm : ‖f (projPt hK_nonempty hK_compact hK_convex
        (R • (u : EuclideanSpace ℝ (Fin n))))‖ ≤ R := by
      have hsub := hKR (hf_maps (hPmem (R • (u : EuclideanSpace ℝ (Fin n)))))
      rwa [Metric.mem_closedBall, dist_zero_right] at hsub
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hRpos)]
    calc R⁻¹ * ‖f (projPt hK_nonempty hK_compact hK_convex
            (R • (u : EuclideanSpace ℝ (Fin n))))‖
        ≤ R⁻¹ * R :=
          mul_le_mul_of_nonneg_left hnorm (le_of_lt (inv_pos.mpr hRpos))
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hRpos)
  have hRc : Continuous (fun u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      R • (u : EuclideanSpace ℝ (Fin n))) :=
    continuous_subtype_val.const_smul R
  have hPc : Continuous (fun u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      projPt hK_nonempty hK_compact hK_convex (R • (u : EuclideanSpace ℝ (Fin n)))) :=
    (projPt_continuous hK_nonempty hK_compact hK_convex).comp hRc
  have hfc : Continuous (fun u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      R⁻¹ • f (projPt hK_nonempty hK_compact hK_convex
        (R • (u : EuclideanSpace ℝ (Fin n))))) :=
    (continuousOn_univ.mp
      (hf_cont.comp hPc.continuousOn (fun u _ => hPmem _))).const_smul R⁻¹
  have hg_cont : Continuous (fun u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      (⟨R⁻¹ • f (projPt hK_nonempty hK_compact hK_convex
        (R • (u : EuclideanSpace ℝ (Fin n)))), hmem u⟩ :
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    Continuous.subtype_mk hfc _
  obtain ⟨u, hu⟩ :=
    MathlibExt.Topology.FixedPoint.BrouwerWanted.brouwer_fixedPoint_closedBall
      _ hg_cont
  have huv : R⁻¹ • f (projPt hK_nonempty hK_compact hK_convex
      (R • (u : EuclideanSpace ℝ (Fin n)))) = (u : EuclideanSpace ℝ (Fin n)) :=
    congrArg Subtype.val hu
  have hfx : R • (u : EuclideanSpace ℝ (Fin n))
      = f (projPt hK_nonempty hK_compact hK_convex
        (R • (u : EuclideanSpace ℝ (Fin n)))) := by
    conv_lhs => rw [← huv]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hRpos), one_smul]
  have hxK : R • (u : EuclideanSpace ℝ (Fin n)) ∈ K := by
    rw [hfx]
    exact hf_maps (hPmem _)
  have hPx : projPt hK_nonempty hK_compact hK_convex
      (R • (u : EuclideanSpace ℝ (Fin n))) = R • (u : EuclideanSpace ℝ (Fin n)) :=
    projPt_eq_self hK_nonempty hK_compact hK_convex hxK
  rw [hPx] at hfx
  exact ⟨_, hxK, hfx.symm⟩

end Main

end MathlibExt.Topology.FixedPoint
