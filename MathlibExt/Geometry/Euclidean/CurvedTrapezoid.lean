/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.MetricSpace.DilationEquiv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Curved trapezoids in the Euclidean plane -/

@[expose] public section

namespace MetaMathlibExt.YaoYao

open Metric Set

/-- **Curved trapezoid.** Identify the Euclidean plane with `ℂ`, the origin `o` with `0`, and
`p = (1, 0)` with `1`. For $\pi/4 \le \theta < \pi/3$, the curved trapezoid at `o` is the open
box $0 < x < 1$, $0 < y < \sin\theta$, intersected with the open unit disks centered at `o` and
`p`. The set formula itself is defined for all real angles.

Source: J. Li and W. Zhan, *Almost All Even Yao-Yao Graphs Are Spanners*, ESA 2016, §2,
Definition 5 and Figure 2, pp. 62:5–62:6, <https://doi.org/10.4230/LIPIcs.ESA.2016.62>. -/
noncomputable def curvedTrapezoid (θ : ℝ) : Set ℂ :=
  (Complex.re ⁻¹' Ioo 0 1 ∩ Complex.im ⁻¹' Ioo 0 (Real.sin θ)) ∩
    (ball 0 1 ∩ ball 1 1)

/-- **Critical arc.** The closed arc of the unit circle centered at the origin from `(1, 0)`
to `(cos θ, sin θ)` is parametrized by `(cos t, sin t)` for `0 ≤ t ≤ θ`. For the curved
trapezoid angles it is on the boundary, not in the open trapezoid.

Source: J. Li and W. Zhan, *Almost All Even Yao-Yao Graphs Are Spanners*, ESA 2016, §2,
Definition 5 and Figure 2, pp. 62:5–62:6, <https://doi.org/10.4230/LIPIcs.ESA.2016.62>. -/
noncomputable def criticalArc (θ : ℝ) : Set ℂ :=
  (fun t : ℝ => (Circle.exp t : ℂ)) '' Icc 0 θ

/-- **Critical arc of a similar copy.** For a Euclidean similarity `e` (including a rotation,
reflection, translation or positive dilation), use the image of the original critical arc.

Source: J. Li and W. Zhan, *Almost All Even Yao-Yao Graphs Are Spanners*, ESA 2016, §2,
pp. 62:4–62:6, and Definition 9, <https://doi.org/10.4230/LIPIcs.ESA.2016.62>. -/
noncomputable def criticalArcImage (θ : ℝ) (e : DilationEquiv ℂ ℂ) : Set ℂ :=
  e '' criticalArc θ

/-- The curved trapezoid is open (derived here from its defining inequalities). -/
theorem isOpen_curvedTrapezoid (θ : ℝ) : IsOpen (curvedTrapezoid θ) :=
  ((isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)).inter (isOpen_ball.inter isOpen_ball)

/-- The parametrized critical arc is closed (derived here from compactness of the parameter
interval). -/
theorem isClosed_criticalArc (θ : ℝ) : IsClosed (criticalArc θ) := by
  have h : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  exact (isCompact_Icc.image (h.comp Circle.exp.continuous)).isClosed

private theorem openSegment_subset_ball_of_mem_closedBall {a z c : ℂ}
    (ha : a ∈ ball c 1) (hz : z ∈ closedBall c 1) : openSegment ℝ a z ⊆ ball c 1 := by
  have ha' : a ∈ interior (ball c 1) := by rwa [isOpen_ball.interior_eq]
  have hz' : z ∈ closure (ball c 1) := by rwa [closure_ball c one_ne_zero]
  simpa only [isOpen_ball.interior_eq] using
    (convex_ball c 1).openSegment_interior_closure_subset_interior ha' hz'

private theorem openSegment_subset_curvedTrapezoid {θ : ℝ} {a z : ℂ}
    (ha : a ∈ curvedTrapezoid θ) (hx : z.re ∈ Icc 0 1)
    (hy : z.im ∈ Icc 0 (Real.sin θ)) (h₀ : z ∈ closedBall 0 1) (h₁ : z ∈ closedBall 1 1) :
    openSegment ℝ a z ⊆ curvedTrapezoid θ := by
  have hd₀ := openSegment_subset_ball_of_mem_closedBall ha.2.1 h₀
  have hd₁ := openSegment_subset_ball_of_mem_closedBall ha.2.2 h₁
  intro w hw
  refine ⟨?_, hd₀ hw, hd₁ hw⟩
  rcases hw with ⟨u, v, hu, hv, huv, rfl⟩
  have hax : a.re ∈ Ioo 0 1 := ha.1.1
  have hay : a.im ∈ Ioo 0 (Real.sin θ) := ha.1.2
  change (u • a + v • z).re ∈ Ioo 0 1 ∧ (u • a + v • z).im ∈ Ioo 0 (Real.sin θ)
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  exact ⟨⟨add_pos_of_pos_of_nonneg (mul_pos hu hax.1) (mul_nonneg hv.le hx.1), by
      linarith [mul_lt_mul_of_pos_left hax.2 hu, mul_le_mul_of_nonneg_left hx.2 hv.le]⟩,
    ⟨add_pos_of_pos_of_nonneg (mul_pos hu hay.1) (mul_nonneg hv.le hy.1), by
      linarith [mul_lt_mul_of_pos_left hay.2 hu, mul_le_mul_of_nonneg_left hy.2 hv.le,
        congrArg (· * Real.sin θ) huv]⟩⟩

private theorem center_mem_curvedTrapezoid {θ : ℝ} (h : 0 < Real.sin θ) :
    (⟨1 / 2, Real.sin θ / 2⟩ : ℂ) ∈ curvedTrapezoid θ := by
  have hs := (sq_le_sq₀ h.le zero_le_one).2 (Real.sin_le_one θ)
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩ <;>
    rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm] <;>
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero] <;>
    nlinarith

/-- The critical arc, including its endpoints, lies on the boundary of the open trapezoid for
$\pi/4 \le \theta < \pi/3$. The boundary claim is derived here from the inequalities. -/
theorem criticalArc_subset_frontier {θ : ℝ} (hθ₀ : Real.pi / 4 ≤ θ) (hθ₁ : θ < Real.pi / 3) :
    criticalArc θ ⊆ frontier (curvedTrapezoid θ) := by
  rintro _ ⟨t, ht, rfl⟩
  let z : ℂ := Circle.exp t
  have htre : z.re = Real.cos t := by simp [z, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have htim : z.im = Real.sin t := by simp [z, Complex.exp_im, Complex.mul_re, Complex.mul_im]
  have hnorm : ‖z‖ = 1 := Circle.norm_coe _
  have hπ := Real.pi_pos
  have hcos : 1 / 2 < Real.cos t := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨ht.1, by linarith [ht.2]⟩ ⟨by linarith, by linarith⟩
      (ht.2.trans_lt hθ₁)
  have hx : z.re ∈ Icc 0 1 := htre ▸ ⟨by linarith, Real.cos_le_one t⟩
  have hy : z.im ∈ Icc 0 (Real.sin θ) := htim ▸
    ⟨Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2]),
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ⟨by linarith, by linarith⟩ ht.2⟩
  have hz₀ : z ∈ closedBall 0 1 := by simp [mem_closedBall, dist_zero_right, hnorm]
  have hz₁ : z ∈ closedBall 1 1 := by
    apply mem_closedBall.mpr
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero, htre, htim]
    nlinarith [Real.sin_sq_add_cos_sq t]
  let a : ℂ := ⟨1 / 2, Real.sin θ / 2⟩
  have ha : a ∈ curvedTrapezoid θ :=
    center_mem_curvedTrapezoid (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  change z ∈ frontier (curvedTrapezoid θ)
  rw [frontier, (isOpen_curvedTrapezoid θ).interior_eq]
  refine ⟨closure_mono (openSegment_subset_curvedTrapezoid ha hx hy hz₀ hz₁)
    (segment_subset_closure_openSegment (right_mem_segment ℝ a z)), fun hz => ?_⟩
  exact (mem_ball.mp hz.2.1).ne (by simpa only [dist_zero_right] using hnorm)

/-- A Euclidean similarity carries the critical arc into the boundary of the corresponding
copy of the open trapezoid (derived here by transporting the boundary through a homeomorphism). -/
theorem criticalArcImage_subset_frontier {θ : ℝ} (hθ₀ : Real.pi / 4 ≤ θ)
    (hθ₁ : θ < Real.pi / 3) (e : DilationEquiv ℂ ℂ) :
    criticalArcImage θ e ⊆ frontier (e '' curvedTrapezoid θ) := by
  change e.toHomeomorph '' criticalArc θ ⊆ frontier (e.toHomeomorph '' curvedTrapezoid θ)
  rw [← e.toHomeomorph.image_frontier]
  exact image_mono (criticalArc_subset_frontier hθ₀ hθ₁)

end MetaMathlibExt.YaoYao
