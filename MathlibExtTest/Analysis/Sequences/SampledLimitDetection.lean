/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Sequences.SampledLimitDetection
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Monotone limits, invisible excursions and sampling on square indices -/

open Filter Topology Set Metric Real

namespace SampledLimitDetectionTest

-- Jiří Lebl, Basic Analysis I, v6.3, §2.1, Exercise 2.1.23, p. 60, https://www.jirka.org/ra/.
-- The subsequence bounds every term from above by L, and ultimately crosses any lower threshold.
example (x : ℕ → ℝ) (hx : Monotone x) (f : ℕ → ℕ) (hf : StrictMono f) {L : ℝ}
    (hs : Tendsto (x ∘ f) atTop (𝓝 L)) : Tendsto x atTop (𝓝 L) := by
  apply tendsto_order.mpr; constructor
  · intro a ha; obtain ⟨k,hk⟩ := (hs.eventually_const_lt ha).exists
    exact (eventually_ge_atTop (f k)).mono (fun n hn ↦ hk.trans_le (hx hn))
  · intro b hb; apply Eventually.of_forall; intro n
    exact ((hx (hf.id_le n)).trans ((hx.comp hf.monotone).ge_of_tendsto hs n)).trans_lt hb

private def ticks (n : ℕ) : ℝ := n
private def everyFour (k : ℕ) := 4*k
private lemma mono_ticks : Monotone ticks := by intro i j h; unfold ticks; exact_mod_cast h
private lemma mono_four : StrictMono everyFour := by intro i j h; dsimp [everyFour]; omega

private lemma midpoint (k : ℕ) : checkpointRadius ticks everyFour (4*k+2) = 2 := by
  rw [checkpointRadius_between ticks mono_ticks everyFour mono_four.monotone (k := k)
    (by dsimp [everyFour]; omega) (by dsimp [everyFour]; omega)]
  norm_num [ticks,everyFour,Nat.cast_add,Nat.cast_mul]; ring_nf; norm_num

-- One admissible signal, zero on all samples, reaches two units at every missing midpoint.
-- Conversely no admissible zero-sampled signal can exceed this at any of the midpoints.
example : (∃ x : ℕ → ℝ, (∀ k, x (4*k) = 0) ∧ (∀ n, |x (n+1) - x n| ≤ 1) ∧
    ∀ k, |x (4*k+2)| = 2) ∧ ∀ x : ℕ → ℝ, (∀ k, x (4*k) = 0) →
    (∀ n, |x (n+1) - x n| ≤ 1) → ∀ k, |x (4*k+2)| ≤ 2 := by
  obtain ⟨⟨x,hx,hs,he⟩,H⟩ := isGreatest_checkpoint_excursion ticks mono_ticks everyFour
  constructor
  · refine ⟨x,hx,fun n ↦ ?_,fun k ↦ ?_⟩
    · simpa [ticks] using hs n
    · exact (congrFun he (4*k+2)).symm.trans (midpoint k)
  · intro y hy hb k; rw [← midpoint k]
    exact H (show (fun n ↦ |y n|) ∈ _ from ⟨y,hy,by simpa [ticks] using hb,rfl⟩) (4*k+2)

-- Sampling every fourth index on the unit clock therefore does not detect limits.
example : ¬ ∀ (x : ℕ → ℝ) z, (∀ n, |x (n+1) - x n| ≤ ticks (n+1) - ticks n) →
    Tendsto (x ∘ everyFour) atTop (𝓝 z) → Tendsto x atTop (𝓝 z) := by
  intro h; have H := (sampled_limit_detection_iff ticks mono_ticks everyFour mono_four).mp h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (H.eventually_lt_const zero_lt_one)
  have hh := hN (4*N+2) (by omega); rw [midpoint] at hh; norm_num at hh

private def stairs (n : ℕ) : ℝ := (n/2 : ℕ)
private def evens (k : ℕ) := 2*k
private lemma mst : Monotone stairs := by
  intro i j h; unfold stairs; exact_mod_cast Nat.div_le_div_right (c := 2) h
private lemma mev : StrictMono evens := by intro i j h; dsimp [evens]; omega
private lemma stair_radius (n : ℕ) : checkpointRadius stairs evens n = 0 := by
  apply infDist_zero_of_mem; refine ⟨n/2,?_⟩; simp [Function.comp_apply,stairs,evens]

-- Every odd time repeats the clock value of the preceding even sample. The radius is
-- identically zero despite unit gaps in sampled clock values: mesh convergence is not necessary
-- unless the individual step budgets vanish.
example : (∀ (x : ℕ → ℝ) z, (∀ n, |x (n+1)-x n| ≤ stairs (n+1)-stairs n) →
    Tendsto (x ∘ evens) atTop (𝓝 z) → Tendsto x atTop (𝓝 z)) ∧
    ¬ Tendsto (fun k ↦ stairs (evens (k+1)) - stairs (evens k)) atTop (𝓝 0) := by
  constructor
  · apply (sampled_limit_detection_iff stairs mst evens mev).mpr
    rw [show checkpointRadius stairs evens = fun _ ↦ 0 from funext stair_radius]
    exact tendsto_const_nhds
  · intro h; simp [stairs,evens] at h

private def sq (k : ℕ) := k^2
private lemma msq : StrictMono sq := StrictMono.nat_pow (by decide : 2 ≠ 0) strictMono_id
private noncomputable def rt (n : ℕ) : ℝ := √(n:ℝ)
private lemma mrt : Monotone rt := by intro i j h; exact sqrt_le_sqrt (by exact_mod_cast h)
private lemma on_square (k : ℕ) : rt (sq k) = k := by simp [rt,sq,Real.sqrt_sq]

private lemma root_steps : Tendsto (fun n ↦ rt (n+1) - rt n) atTop (𝓝 0) := by
  have ht : Tendsto rt atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' (.of_forall fun n ↦ sub_nonneg.mpr (mrt n.le_succ)) _
    (tendsto_inv_atTop_zero.comp ht)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have H : 0 < rt n := sqrt_pos.mpr (by exact_mod_cast hn)
  have he (k : ℕ) : rt k ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg _)
  change rt (n+1) - rt n ≤ (rt n)⁻¹
  rw [← one_div, le_div_iff₀ H]
  have hs := he (n+1); rw [Nat.cast_add_one] at hs
  nlinarith only [he n, hs,
    mul_nonneg (sub_nonneg.mpr (mrt n.le_succ)) (show 0 ≤ rt (n+1) from sqrt_nonneg _)]

-- For the square-root clock every individual step tends to zero, but square-index samples
-- miss unit-width clock gaps. The radius profile itself is a nonconvergent zero-sampled witness
-- (it cannot converge to any nonzero limit because all its square-index samples vanish).
example : ¬ Tendsto (checkpointRadius rt sq) atTop (𝓝 0) := by
  intro h; have H := (checkpointRadius_tendsto_zero_iff_gap rt mrt sq msq root_steps).mp h
  simp [on_square] at H

-- On the same square schedule a slower but still unbounded clock n ↦ √√n does detect
-- all limits. Square-index clock gaps are now increments of √k rather than constants.
example {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) {z : X}
    (hx : ∀ n, dist (x n) (x (n+1)) ≤ √(rt (n+1)) - √(rt n))
    (hz : Tendsto (x ∘ sq) atTop (𝓝 z)) : Tendsto x atTop (𝓝 z) := by
  let s (n : ℕ) := √(rt n)
  have hm : Monotone s := fun _ _ h ↦ sqrt_le_sqrt (mrt h)
  have hs : Tendsto (fun n ↦ s (n+1) - s n) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun n ↦ sub_nonneg.mpr (hm n.le_succ)) _ root_steps
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h₁ : 1 ≤ s n := by simpa [s,rt] using hm hn
    have h₂ : 0 ≤ s (n+1) := sqrt_nonneg _
    have h₃ (k : ℕ) : s k ^ 2 = rt k := Real.sq_sqrt (sqrt_nonneg _)
    nlinarith only [h₃ n,h₃ (n+1),mul_nonneg (sub_nonneg.mpr (hm n.le_succ))
      (show 0 ≤ s (n+1) + s n - 1 by linarith)]
  have he (k : ℕ) : s (sq k) = rt k := by dsimp [s]; rw [on_square]; rfl
  have hg : Tendsto (fun k ↦ s (sq (k+1))-s (sq k)) atTop (𝓝 0) := by
    simpa only [he] using root_steps
  exact tendsto_of_sampled_clock s hm sq msq
    ((checkpointRadius_tendsto_zero_iff_gap s hm sq msq hs).mpr hg) x hx hz

-- The finite excursion formula also allows sampling the same time repeatedly and
-- makes no assumption that the first checkpoint is zero.
example (n : ℕ) : checkpointRadius ticks (fun _ ↦ 7) n = |(n:ℝ) - 7| := by
  simp [checkpointRadius,ticks,Function.comp_def,Real.dist_eq]

end SampledLimitDetectionTest
