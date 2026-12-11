/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Curvature on the first rightward arc of a Liénard equation

Write `s = v + f(u)` for the horizontal speed in `u' = s`, `v' = -u`.
On a rightward arc `v = q(u)`, the second derivative has numerator
`-s² + u f'(u) s - u²`. A large initial height can keep a graph above the entire
inflection locus, rather than forcing it to cross that locus.
-/

@[expose] public section

namespace LienardFirstArc

open Set Filter Topology

/-- A first rightward graph arc for `u' = v + f(u), v' = -u` starts at height `q 0`
with positive horizontal speed, keeps this speed positive for `0 ≤ u < U`, and has zero
horizontal speed at `U > 0`. The graph is continuous up to `U` and satisfies
`q'(u) = -u / (q(u) + f(u))` up to, but not at, `U` (a right derivative at zero).
Sources: S. Sadhu, arXiv:2105.09411v1, §3.3.1, (14)–(17). -/
structure IsFirstArc (f q : ℝ → ℝ) (U : ℝ) : Prop where
  /-- A first rightward arc has positive turning abscissa `U`.
Sources: S. Sadhu, arXiv:2105.09411v1, §3.3.1, before (14). -/
  turn_pos : 0 < U
  /-- A first-arc graph is continuous on `[0,U]`, including the turning point.
Sources: S. Sadhu, arXiv:2105.09411v1, §3.3.1, before (14). -/
  continuousOn : ContinuousOn q (Icc 0 U)
  /-- Before the first turn, `q(u) + f(u) > 0` for every `0 ≤ u < U`.
Sources: S. Sadhu, arXiv:2105.09411v1, §3.3.1, (14), (16). -/
  speed_pos : ∀ u ∈ Ico 0 U, 0 < q u + f u
  /-- The horizontal speed `q(U) + f(U)` at the first turn is zero.
Sources: S. Sadhu, arXiv:2105.09411v1, §3.3.1, before (14). -/
  speed_turn : q U + f U = 0
  /-- For `0 ≤ u < U`, the graph derivative is `-u/(q(u)+f(u))`, from the right at zero.
Sources: S. Sadhu, arXiv:2105.09411v1, §3.3.1, (14), (17). -/
  slope : ∀ u ∈ Ico 0 U, HasDerivWithinAt q (-u / (q u + f u)) (Ici 0) u

/-- At an interior point `0 < x < U` of a first rightward arc, suppose the drift `f` is
differentiable at `x`. Writing `s = q(x) + f(x)`, the graph has second derivative
`q''(x) = (-s² + x f'(x) s - x²) / s³`.
Sources: derived here by differentiating (17) in S. Sadhu, arXiv:2105.09411v1, §3.3.1. -/
theorem IsFirstArc.secondDeriv {f q : ℝ → ℝ} {U x : ℝ}
    (h : IsFirstArc f q U) (hf : DifferentiableAt ℝ f x) (hx : x ∈ Ioo 0 U) :
    deriv (deriv q) x = (-(q x + f x) ^ 2 + x * deriv f x * (q x + f x) - x ^ 2) /
      (q x + f x) ^ 3 := by
  have slope {z : ℝ} (hz : z ∈ Ioo 0 U) :=
    (h.slope z ⟨hz.1.le, hz.2⟩).hasDerivAt (Ici_mem_nhds hz.1)
  have hs := (h.speed_pos x ⟨hx.1.le, hx.2⟩).ne'
  have hd := (hasDerivAt_id x).neg.fun_div ((slope hx).add hf.hasDerivAt) hs
  have he : deriv q =ᶠ[𝓝 x] fun z => -z / (q z + f z) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz using (slope hz).deriv
  rw [(hd.congr_of_eventuallyEq he).deriv]
  simp only [Pi.neg_apply, Pi.add_apply, id_eq]
  field_simp [hs]
  ring

/-- If `f` is differentiable, `f'` is continuous, with `f'(u) < 2` beyond some real `R`,
there is a height above which **every** first rightward arc has strictly negative second
derivative throughout its interior. This does not presume existence of a first turn.
Sources: derived here from S. Sadhu, arXiv:2105.09411v1, §3.3.1, (14), (17)–(19). -/
theorem eventually_concave_firstArc {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hc : Continuous (deriv f)) {R : ℝ}
    (htail : ∀ x > R, deriv f x < 2) :
    ∃ H : ℝ, ∀ {q : ℝ → ℝ} {U : ℝ}, IsFirstArc f q U → H < q 0 →
      ∀ x ∈ Ioo 0 U, deriv (deriv q) x < 0 := by
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := 0) (b := R)).bddBelow_image hf.continuous.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := R)).bddAbove_image
    (continuous_id.mul hc).continuousOn
  let B := max R M
  refine ⟨B + R - m, fun {q U} arc hH x hx => ?_⟩
  have hS := arc.speed_pos x ⟨hx.1.le, hx.2⟩
  rw [arc.secondDeriv (hf x) hx]
  apply div_neg_of_neg_of_pos _ (pow_pos hS 3)
  by_cases hnear : x ≤ R
  · have low {z : ℝ} (hz : z ∈ Icc 0 x) : m ≤ f z :=
      hm (mem_image_of_mem f ⟨hz.1, hz.2.trans hnear⟩)
    have fence : ∀ ⦃z⦄, z ∈ Icc 0 x → -q z ≤ z - q 0 := by
      apply image_le_of_deriv_right_lt_deriv_boundary (f := fun z => -q z)
        (B := fun z => z - q 0) (a := 0) (b := x)
        (f' := fun z => -(-z / (q z + f z))) (B' := fun _ => 1)
      · exact (arc.continuousOn.mono (Icc_subset_Icc_right hx.2.le)).neg
      · intro z hz
        exact ((arc.slope z ⟨hz.1, hz.2.trans hx.2⟩).neg).mono
          (Ici_subset_Ici.mpr hz.1)
      · simp
      · exact fun z => (hasDerivAt_id z).sub_const _
      · intro z hz he
        have hmz := low ⟨hz.1, hz.2.le⟩
        have hzR := hz.2.le.trans hnear
        have hzS : z < q z + f z := by
          dsimp [B] at hH
          linarith [le_max_left R M]
        rw [neg_div, neg_neg, div_lt_one (hz.1.trans_lt hzS)]
        exact hzS
    have hxq := fence ⟨hx.1.le, le_rfl⟩
    have hmx := low ⟨hx.1.le, le_rfl⟩
    have hxM : x * deriv f x ≤ M := hM (mem_image_of_mem _ ⟨hx.1.le, hnear⟩)
    have hdiff : 0 < q x + f x - x * deriv f x := by
      dsimp [B] at hH
      linarith [le_max_right R M]
    nlinarith [mul_pos hS hdiff, sq_nonneg x]
  · have hd := htail x (lt_of_not_ge hnear)
    nlinarith [mul_pos (mul_pos hx.1 hS) (sub_pos.mpr hd), sq_nonneg (q x + f x - x)]

end LienardFirstArc
