/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# A sharp Hausdorff bound for Minkowski functionals

A symmetric spanning convex body determines a norm by its gauge. Symmetry is not needed to
compare two gauges: an inball controls the change in the gauge as the body moves. Concentric
intervals attain the comparison bound at every prescribed Hausdorff distance.
-/

public section

open Metric Set Filter
open scoped Topology Pointwise NNReal

namespace ConvexGaugeStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S T : Set E}

/-- **The gauge norm of a compact symmetric spanning convex set.**
Let $S$ be a compact convex subset of a finite-dimensional real normed vector space. Assume $S$
contains zero, is closed under negation and spans the space. Its Minkowski functional is a
seminorm positive at every nonzero vector, and its closed unit ball is exactly $S$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2,
Exercise 8.2.19(b), p. 34; generalized from real coordinate space. -/
theorem gauge_norm [FiniteDimensional ℝ E] (hS : IsCompact S) (hc : Convex ℝ S) (h0 : 0 ∈ S)
    (hn : ∀ x ∈ S, -x ∈ S) (hspan : Submodule.span ℝ S = ⊤) :
    ∃ p : Seminorm ℝ E, (p : E → ℝ) = gauge S ∧ (∀ x, 0 < p x ↔ x ≠ 0) ∧
      p.closedBall 0 1 = S := by
  have hfull : affineSpan ℝ S = ⊤ := by
    rw [affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ S h0), hspan]; rfl
  obtain ⟨z, hz⟩ := hc.interior_nonempty_iff_affineSpan_eq_top.mpr hfull
  have hpre : Neg.neg ⁻¹' S = S := by ext x; exact ⟨fun h => by simpa using hn (-x) h, hn x⟩
  have hm : -z ∈ interior S := by
    change z ∈ Neg.neg ⁻¹' interior S
    rw [(isOpenMap_neg E).preimage_interior_eq_interior_preimage continuous_neg, hpre]; exact hz
  have hnb : S ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp (by
    simpa only [midpoint_self_neg] using hc.interior.midpoint_mem hz hm)
  have hbal := (balanced_iff_neg_mem hc).mpr (fun {x} => hn x)
  have hA := absorbent_nhds_zero (𝕜 := ℝ) hnb
  let p := gaugeSeminorm hbal hc hA
  refine ⟨p, rfl, fun x => gauge_pos hA (hS.isVonNBounded ℝ), ?_⟩
  ext x; rw [Seminorm.mem_closedBall_zero]
  exact (gauge_le_one_iff_mem_closure hc hnb).trans (by rw [hS.isClosed.closure_eq])

private theorem compare {r : ℝ} (hr : 0 < r) (fin : hausdorffEDist S T ≠ ⊤)
    (cT : Convex ℝ T) (bS : ball 0 r ⊆ S) (bT : ball 0 r ⊆ T) (x : E) :
    r * gauge T x ≤ (r + hausdorffDist S T) * gauge S x := by
  have hrd : 0 < r + hausdorffDist S T := add_pos_of_pos_of_nonneg hr hausdorffDist_nonneg
  rw [mul_comm (r + hausdorffDist S T), ← div_le_iff₀ hrd]
  refine le_csInf ((absorbent_ball_zero hr).mono bS).gauge_set_nonempty ?_
  rintro k ⟨hk, y, hy, rfl⟩
  rw [div_le_iff₀ hrd, gauge_smul_of_nonneg hk.le, smul_eq_mul]
  have neT : T.Nonempty := ⟨0, bT (mem_ball_self hr)⟩
  have hnear : r * gauge T y - r ≤ infDist y T := by
    refine (le_infDist neT).mpr ?_
    intro z hz
    let ρ : ℝ≥0 := ⟨r, hr.le⟩
    have hL := (cT.lipschitzWith_gauge (r := ρ) hr bT).dist_le_mul y z
    rw [Real.dist_eq, NNReal.coe_inv, ← div_eq_inv_mul] at hL
    have := (le_div_iff₀ hr).mp ((le_abs_self _).trans hL)
    linarith [mul_le_mul_of_nonneg_left (gauge_le_one_of_mem hz) hr.le]
  have hbound : r * gauge T y ≤ r + hausdorffDist S T := by
    linarith [infDist_le_hausdorffDist_of_mem hy fin]
  nlinarith only [mul_le_mul_of_nonneg_left hbound hk.le]

/-- **Sharp change of gauge under Hausdorff perturbation with a common inball.**
Let $S,T$ be convex sets in a real normed vector space, each containing the open ball of
radius $r>0$ about zero. Assume their Hausdorff distance $d$ is finite and write $p_S,p_T$
for their Minkowski functionals. Then $|p_S(x)-p_T(x)|\le d\lVert x\rVert/[r(r+d)]$ for
every vector $x$.

Source: proved here. -/
theorem hausdorff_bound {r : ℝ} (hr : 0 < r) (fin : hausdorffEDist S T ≠ ⊤)
    (cS : Convex ℝ S) (cT : Convex ℝ T) (bS : ball 0 r ⊆ S) (bT : ball 0 r ⊆ T) (x : E) :
    let d := hausdorffDist S T
    |gauge S x - gauge T x| ≤ d * ‖x‖ / (r * (r + d)) := by
  intro d; have hd : 0 ≤ d := hausdorffDist_nonneg
  have aux {a b : ℝ} (h : r * a ≤ (r + d) * b) (ha : r * a ≤ ‖x‖) :
      a - b ≤ d * ‖x‖ / (r * (r + d)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h' : (a - b) * (r + d) ≤ d * a := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left h' hr.le, mul_le_mul_of_nonneg_left ha hd]
  have h₁ := compare hr fin cT bS bT x
  have fin' : hausdorffEDist T S ≠ ⊤ := by rwa [hausdorffEDist_comm]
  have h₂ := compare hr fin' cS bT bS x
  rw [hausdorffDist_comm (s := T)] at h₂
  exact abs_sub_le_iff.mpr ⟨aux h₂ (mul_gauge_le_norm bS), aux h₁ (mul_gauge_le_norm bT)⟩

/-- **Concentric intervals attain the gauge bound at every Hausdorff distance.**
For $r>0$ and $d\ge0$ let $S=[-r,r]$ and $T=[-(r+d),r+d]$ in the real line. Their
Hausdorff distance is $d$ and $|p_S(1)-p_T(1)|=d/[r(r+d)]$.

Source: proved here. -/
theorem sharp_intervals {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    let S := closedBall (0 : ℝ) r
    let T := closedBall (0 : ℝ) (r + d)
    hausdorffDist S T = d ∧ |gauge S 1 - gauge T 1| = d / (r * (r + d)) := by
  intro S T
  have hrd : 0 < r + d := by positivity
  have memS (x : ℝ) : x ∈ S ↔ -r ≤ x ∧ x ≤ r := by simp [S, Real.closedBall_eq_Icc]
  have memT (x : ℝ) : x ∈ T ↔ -(r+d) ≤ x ∧ x ≤ r+d := by simp [T, Real.closedBall_eq_Icc]
  constructor
  · apply le_antisymm
    · refine hausdorffDist_le_of_mem_dist hd (fun x hx => ⟨x, closedBall_subset_closedBall
        (by linarith : r ≤ r + d) hx, (dist_self x).le.trans hd⟩) ?_
      intro x hx; obtain ⟨hl, hu⟩ := (memT x).mp hx
      rcases lt_or_ge x (-r) with h | h
      · exact ⟨-r, (memS _).mpr ⟨le_rfl, by linarith⟩, by rw [Real.dist_eq, abs_le]; constructor <;>
          linarith⟩
      by_cases hh : x ≤ r
      · exact ⟨x, (memS _).mpr ⟨h, hh⟩, by simpa using hd⟩
      · exact ⟨r, (memS _).mpr ⟨by linarith, le_rfl⟩, by rw [Real.dist_eq, abs_le]; constructor <;>
          linarith⟩
    · have hS : S.Nonempty := ⟨0, mem_closedBall_self hr.le⟩
      have hT : r + d ∈ T := (memT _).mpr ⟨by linarith, le_rfl⟩
      have h := infDist_le_hausdorffDist_of_mem hT (hausdorffEDist_ne_top_of_nonempty_of_bounded
        ⟨_, hT⟩ hS isBounded_closedBall isBounded_closedBall)
      rw [hausdorffDist_comm] at h
      refine le_trans ((le_infDist (x := r + d) hS).mpr ?_) h
      intro y hy
      rw [Real.dist_eq]
      exact le_trans (by linarith [((memS y).mp hy).2]) (le_abs_self (r + d - y))
  · change |gauge (closedBall _ r) 1 - gauge (closedBall _ (r + d)) 1| = _
    rw [gauge_closedBall hr.le, gauge_closedBall hrd.le, norm_one,
      abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hr (by linarith)))]
    field_simp; ring

end ConvexGaugeStability
