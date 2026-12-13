/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.ShrinkingBox
import Mathlib.Analysis.PSeries

/-! # Supremum-norm boxes: non-square-summable endpoints and separated coordinates -/

open Set Filter Topology ShrinkingBox
noncomputable section
namespace ShrinkingBoxTest

private def slow (n : ℕ) : ℝ := Real.sqrt (1 / ((n : ℝ) + 1))
private lemma slow_pos (n : ℕ) : 0 < slow n := by unfold slow; positivity
private lemma slow_null : Tendsto slow atTop (𝓝 0) := by
  change Tendsto (Real.sqrt ∘ fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop _
  simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto (0 : ℝ)).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

-- This compact box has an endpoint which does not even belong to ℓ² on the same coordinates.
example : IsCompact (box slow) ∧ ∃ x : endpoints slow, (∀ n, x.val n = slow n) ∧
    ¬ Memℓp (fun n => x.val n) 2 := by
  let c := cantorSetHomeomorphNatToBool.symm (fun _ => true)
  let x := cantorHomeomorph slow slow_null slow_pos c
  have ex (i : ℕ) : x.val i = slow i := by simp [x, c]
  refine ⟨(compact_iff _ (fun n => (slow_pos n).le)).mpr slow_null, x, ex, ?_⟩
  intro h
  have hs := h.summable (by norm_num)
  have eq (n : ℕ) : ‖x.val n‖ ^ (2 : ENNReal).toReal = 1 / ((n : ℝ) + 1) := by
    rw [ex, Real.norm_eq_abs, abs_of_pos (slow_pos n)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, slow]
    exact Real.sq_sqrt (by positivity)
  have bad : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := hs.congr eq
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using bad))

-- Change one ternary digit, leaving all the others fixed. The two endpoints differ in
-- exactly that coordinate and their supremum distance is the diameter of its interval.
example (i : ℕ) :
    let f := cantorHomeomorph slow slow_null slow_pos
    let c := cantorSetHomeomorphNatToBool.symm (fun n => decide (n = i))
    let d := cantorSetHomeomorphNatToBool.symm (fun _ => false)
    dist (f c).val (f d).val = 2 * slow i := by
  intro f c d
  have eq : (f c).val - (f d).val = lp.single ⊤ i (2 * slow i) := by
    apply lp.ext; funext n
    change (f c).val n - (f d).val n = (lp.single (E := fun _ : ℕ => ℝ) ⊤ i (2 * slow i)) n
    by_cases hn : n = i
    · subst n; simp [f, c, d, two_mul]
    · simp [f, c, d, hn]
  rw [dist_eq_norm, eq, lp.norm_single ENNReal.zero_lt_top, Real.norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num) (slow_pos i))]

-- Constant radii contain unit spikes separated by at least one, although the product topology
-- makes the box compact.
example : (¬ IsCompact (box (fun _ => 1))) ∧
    ∀ i j : ℕ, i ≠ j → 1 ≤ dist (lp.single (E := fun _ : ℕ => ℝ) ⊤ i 1) (lp.single ⊤ j 1) := by
  constructor
  · intro h
    have hz := (compact_iff (fun _ => 1) (fun _ => zero_le_one)).mp h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hz)
  · intro i j hij
    have h := lp.norm_apply_le_norm ENNReal.top_ne_zero
      (lp.single (E := fun _ : ℕ => ℝ) ⊤ i 1 - lp.single ⊤ j 1) i
    simpa [dist_eq_norm, lp.coeFn_sub, lp.single_apply, Pi.single_eq_of_ne hij] using h

example (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (i : ℕ) (hi : r i = 0)
    (a : ∀ n, Icc (-(r n)) (r n)) : (productHomeomorph r hr a).val i = 0 := by
  rw [productHomeomorph_apply]
  have h := (a i).property
  exact abs_eq_zero.mp (le_antisymm (hi ▸ abs_le.mpr h) (abs_nonneg _))

end ShrinkingBoxTest
