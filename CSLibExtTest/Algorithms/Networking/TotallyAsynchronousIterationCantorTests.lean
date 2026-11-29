/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Networking.TotallyAsynchronousIteration
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# A continuous no-op-write regression for totally asynchronous iteration

The Cantor staircase takes different values at 0 and 1. It is constant across every removed
middle third, so computations on those intervals are all no-ops for the identity update. Unit
intervals after 1 supply unbounded computations, also with no change. The trace is continuous
and holds its value on every interval with no scheduled completion, but it is not a run: no
write changes the buffer at all.
-/

namespace Cslib.Algorithms.Networking.AsynchronousIteration.Tests

open Filter Set
open scoped NNReal Topology

-- A continuous no-op-write counterexample for the old hold rule. The approximants
-- split the unit interval into two scaled copies separated by a flat middle third.
private noncomputable def approx : ℕ → ℝ → ℝ
  | 0, x => min 1 (max 0 x)
  | n + 1, x => (approx n (3 * x) + approx n (3 * x - 2)) / 2

private theorem approx_bounds (n : ℕ) (x : ℝ) : 0 ≤ approx n x ∧ approx n x ≤ 1 := by
  induction n generalizing x with
  | zero => simp [approx]
  | succ n ih =>
    have := ih (3 * x)
    have := ih (3 * x - 2)
    simp only [approx]
    constructor <;> linarith [this.1, this.2, (ih (3 * x)).1, (ih (3 * x)).2]

private theorem approx_zero (n : ℕ) {x : ℝ} (hx : x ≤ 0) : approx n x = 0 := by
  induction n generalizing x with
  | zero => simp [approx, max_eq_left hx]
  | succ n ih => simp [approx, ih (x := 3 * x) (by linarith), ih (x := 3 * x - 2) (by linarith)]

private theorem approx_one (n : ℕ) {x : ℝ} (hx : 1 ≤ x) : approx n x = 1 := by
  induction n generalizing x with
  | zero => simp [approx, max_eq_right (show 0 ≤ x by linarith), min_eq_left hx]
  | succ n ih => simp [approx, ih (x := 3 * x) (by linarith), ih (x := 3 * x - 2) (by linarith)]

private theorem approx_continuous (n : ℕ) : Continuous (approx n) := by
  induction n with
  | zero => exact continuous_const.min (continuous_const.max continuous_id)
  | succ n ih =>
    exact ((ih.comp (continuous_const.mul continuous_id)).add
      (ih.comp ((continuous_const.mul continuous_id).sub continuous_const))).div_const 2

private theorem approx_dist (n m : ℕ) (hnm : n ≤ m) (x : ℝ) :
    |approx m x - approx n x| ≤ (1 / 2 : ℝ) ^ n := by
  induction n generalizing m x with
  | zero =>
    have hm := approx_bounds m x
    have hn := approx_bounds 0 x
    rw [pow_zero, abs_le]
    constructor <;> linarith [hm.1, hm.2, hn.1, hn.2]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hnm' : n ≤ m := by omega
      rw [pow_succ, abs_le]
      by_cases hx : x ≤ 2 / 3
      · simp only [approx, approx_zero _ (x := 3 * x - 2) (by linarith), add_zero]
        have hb := abs_le.mp (ih m hnm' (3 * x))
        constructor <;> linarith [hb.1, hb.2]
      · have h₁ : 1 ≤ 3 * x := by linarith [lt_of_not_ge hx]
        simp only [approx, approx_one _ h₁]
        have hb := abs_le.mp (ih m hnm' (3 * x - 2))
        constructor <;> linarith [hb.1, hb.2]

private theorem approx_bound_tendsto : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem exists_approx_limit (x : ℝ) : ∃ l, Tendsto (fun n ↦ approx n x) atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.2
  intro ε hε
  obtain ⟨N, hN⟩ := (eventually_atTop.mp (approx_bound_tendsto (gt_mem_nhds hε)))
  exact ⟨N, fun n hn ↦ (by
    rw [Real.dist_eq]
    exact (approx_dist N n hn x).trans_lt (hN N le_rfl))⟩

private noncomputable def staircase (x : ℝ) : ℝ := Classical.choose (exists_approx_limit x)

private theorem approx_tendsto (x : ℝ) : Tendsto (fun n ↦ approx n x) atTop (𝓝 (staircase x)) :=
  Classical.choose_spec (exists_approx_limit x)

private theorem staircase_error (n : ℕ) (x : ℝ) :
    |staircase x - approx n x| ≤ (1 / 2 : ℝ) ^ n :=
  le_of_tendsto ((approx_tendsto x).sub_const _).abs
    (eventually_atTop.2 ⟨n, fun m hm ↦ approx_dist n m hm x⟩)

private theorem staircase_continuous : Continuous staircase := by
  have hu : TendstoUniformly approx staircase atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [approx_bound_tendsto (gt_mem_nhds hε)] with n hn x
    simpa [Real.dist_eq, abs_sub_comm] using (staircase_error n x).trans_lt hn
  exact hu.continuous (Eventually.of_forall approx_continuous).frequently

private theorem staircase_zero {x : ℝ} (hx : x ≤ 0) : staircase x = 0 := by
  exact tendsto_nhds_unique (approx_tendsto x)
    (by simpa only [approx_zero _ hx] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0)))

private theorem staircase_one {x : ℝ} (hx : 1 ≤ x) : staircase x = 1 := by
  exact tendsto_nhds_unique (approx_tendsto x)
    (by simpa only [approx_one _ hx] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)))

private theorem staircase_eq (x : ℝ) :
    staircase x = (staircase (3 * x) + staircase (3 * x - 2)) / 2 := by
  have h : Tendsto (fun n : ℕ ↦ approx (n + 1) x) atTop (𝓝 (staircase x)) :=
    (approx_tendsto x).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h (((approx_tendsto (3 * x)).add
    (approx_tendsto (3 * x - 2))).div_const 2)

-- The recursively removed middle thirds, represented by their closed endpoints.
private inductive MiddleThird : ℝ → ℝ → Prop
  | middle : MiddleThird (1 / 3) (2 / 3)
  | left {a b} : MiddleThird a b → MiddleThird (a / 3) (b / 3)
  | right {a b} : MiddleThird a b → MiddleThird ((a + 2) / 3) ((b + 2) / 3)

private theorem MiddleThird.bounds {a b : ℝ} (h : MiddleThird a b) : 0 < a ∧ a < b ∧ b < 1 := by
  induction h with
  | middle => norm_num
  | left _ ih => exact ⟨by linarith [ih.1], by linarith [ih.2.1], by linarith [ih.2.2]⟩
  | right _ ih => exact ⟨by linarith [ih.1], by linarith [ih.2.1], by linarith [ih.2.2]⟩

private theorem MiddleThird.separated {a b c d : ℝ} (h : MiddleThird a b) (g : MiddleThird c d)
    (hne : (a, b) ≠ (c, d)) : b ≤ c ∨ d ≤ a := by
  induction h generalizing c d with
  | middle =>
    cases g with
    | middle => exact (hne rfl).elim
    | left g => exact Or.inr (by linarith [g.bounds.2.2])
    | right g => exact Or.inl (by linarith [g.bounds.1])
  | @left a b h ih =>
    cases g with
    | middle => exact Or.inl (by linarith [h.bounds.2.2])
    | @left c d g =>
      have hne' : (a, b) ≠ (c, d) := fun he ↦
        hne (congrArg (fun p : ℝ × ℝ ↦ (p.1 / 3, p.2 / 3)) he)
      rcases ih g hne' with hg | hg
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    | right g => exact Or.inl (by linarith [h.bounds.2.2, g.bounds.1])
  | @right a b h ih =>
    cases g with
    | middle => exact Or.inr (by linarith [h.bounds.1])
    | left g => exact Or.inr (by linarith [g.bounds.2.2, h.bounds.1])
    | @right c d g =>
      have hne' : (a, b) ≠ (c, d) := fun he ↦
        hne (congrArg (fun p : ℝ × ℝ ↦ ((p.1 + 2) / 3, (p.2 + 2) / 3)) he)
      rcases ih g hne' with hg | hg
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)

private theorem MiddleThird.noop {a b : ℝ} (h : MiddleThird a b) : staircase a = staircase b := by
  induction h with
  | middle =>
    rw [staircase_eq (1 / 3), staircase_eq (2 / 3)]
    rw [staircase_one (by norm_num : 1 ≤ 3 * (1 / 3 : ℝ)),
      staircase_one (by norm_num : 1 ≤ 3 * (2 / 3 : ℝ)),
      staircase_zero (by norm_num : 3 * (1 / 3 : ℝ) - 2 ≤ 0),
      staircase_zero (by norm_num : 3 * (2 / 3 : ℝ) - 2 ≤ 0)]
  | @left a b h ih =>
    rw [staircase_eq (a / 3), staircase_eq (b / 3)]
    rw [staircase_zero (by linarith [h.bounds.1, h.bounds.2.1, h.bounds.2.2] : 3 * (a / 3) - 2 ≤ 0),
      staircase_zero (by linarith [h.bounds.2.2] : 3 * (b / 3) - 2 ≤ 0)]
    have ha : 3 * (a / 3) = a := by linarith
    have hb : 3 * (b / 3) = b := by linarith
    rw [ha, hb, ih]
  | @right a b h ih =>
    rw [staircase_eq ((a + 2) / 3), staircase_eq ((b + 2) / 3)]
    rw [staircase_one (by linarith [h.bounds.1] : 1 ≤ 3 * ((a + 2) / 3)),
      staircase_one (by linarith [h.bounds.1, h.bounds.2.1] : 1 ≤ 3 * ((b + 2) / 3))]
    have ha : 3 * ((a + 2) / 3) - 2 = a := by linarith
    have hb : 3 * ((b + 2) / 3) - 2 = b := by linarith
    rw [ha, hb, ih]

-- In the absence of a removed interval's right endpoint, the difference is at
-- most 2⁻ⁿ at every level n: the two times can be rescaled into the same branch.
private theorem approx_eq_bound {s t : ℝ} (hst : s ≤ t)
    (h : ∀ a b, MiddleThird a b → ¬ (s < b ∧ b ≤ t)) (n : ℕ) :
    |approx n t - approx n s| ≤ (1 / 2 : ℝ) ^ n := by
  induction n generalizing s t with
  | zero =>
    have hs := approx_bounds 0 s
    have ht := approx_bounds 0 t
    rw [pow_zero, abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  | succ n ih =>
    rw [pow_succ, abs_le]
    by_cases ht : t < 2 / 3
    · have hr : ∀ a b, MiddleThird a b → ¬ (3 * s < b ∧ b ≤ 3 * t) := by
        intro a b hab hb
        exact h _ _ hab.left ⟨by linarith [hb.1], by linarith [hb.2]⟩
      have hl := abs_le.mp (ih (by linarith) hr)
      simp only [approx, approx_zero _ (x := 3 * s - 2) (by linarith),
        approx_zero _ (x := 3 * t - 2) (by linarith), add_zero]
      constructor <;> linarith [hl.1, hl.2]
    · have hs : 2 / 3 ≤ s := le_of_not_gt fun hs ↦
        h _ _ MiddleThird.middle ⟨hs, le_of_not_gt ht⟩
      have hr : ∀ a b, MiddleThird a b → ¬ (3 * s - 2 < b ∧ b ≤ 3 * t - 2) := by
        intro a b hab hb
        exact h _ _ hab.right ⟨by linarith [hb.1], by linarith [hb.2]⟩
      have hl := abs_le.mp (ih (by linarith) hr)
      simp only [approx, approx_one _ (x := 3 * s) (by linarith),
        approx_one _ (x := 3 * t) (by linarith)]
      constructor <;> linarith [hl.1, hl.2]

private theorem staircase_eq_of_no_gap_end {s t : ℝ} (hst : s ≤ t)
    (h : ∀ a b, MiddleThird a b → ¬ (s < b ∧ b ≤ t)) : staircase t = staircase s := by
  have hb := le_of_tendsto_of_tendsto ((approx_tendsto t).sub (approx_tendsto s)).abs
    approx_bound_tendsto (.of_forall (approx_eq_bound hst h))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hb)

private def cantorWrites (_ _ : Fin 1) : Set (ℝ≥0 × ℝ≥0) :=
  {p | MiddleThird p.1 p.2 ∨ ∃ k : ℕ, p = (↑(k + 1 : ℕ), ↑(k + 2 : ℕ))}

private noncomputable def cantorTrace (t : ℝ≥0) (_ _ : Fin 1) : EReal := (staircase t : ℝ)

private theorem cantorWrites_noop (p : ℝ≥0 × ℝ≥0) (hp : p ∈ cantorWrites 0 0) :
    cantorTrace p.1 0 0 = cantorTrace p.2 0 0 := by
  rcases hp with h | ⟨k, rfl⟩
  · exact congrArg (fun x : ℝ ↦ (x : EReal)) h.noop
  · have ha : (1 : ℝ) ≤ ↑(k + 1 : ℕ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
    have hb : (1 : ℝ) ≤ ↑(k + 2 : ℕ) := by exact_mod_cast (show 1 ≤ k + 2 by omega)
    simp only [cantorTrace, NNReal.coe_natCast, staircase_one ha, staircase_one hb]

-- Independent checks of both parts of the old hold rule: continuity and equality
-- across every interval with no scheduled finish, even though the trace is not constant.
example : Continuous (fun t ↦ cantorTrace t 0 0) :=
  continuous_coe_real_ereal.comp (staircase_continuous.comp NNReal.continuous_coe)

example (s t : ℝ≥0) (hst : s ≤ t)
    (hgap : Disjoint (Ioc s t) (Prod.snd '' cantorWrites 0 0)) :
    cantorTrace t 0 0 = cantorTrace s 0 0 := by
  apply congrArg (fun x : ℝ ↦ (x : EReal))
  apply staircase_eq_of_no_gap_end (NNReal.coe_le_coe.mpr hst)
  intro a b hab hbetween
  let a' : ℝ≥0 := ⟨a, hab.bounds.1.le⟩
  let b' : ℝ≥0 := ⟨b, (hab.bounds.1.trans hab.bounds.2.1).le⟩
  exact Set.disjoint_left.mp hgap
    (show b' ∈ Ioc s t from ⟨NNReal.coe_lt_coe.mp hbetween.1, NNReal.coe_le_coe.mp hbetween.2⟩)
    (mem_image_of_mem Prod.snd (show (a', b') ∈ cantorWrites 0 0 from Or.inl hab))

-- The schedule has positive, nonoverlapping intervals and never drops out.
example :
    (∀ p ∈ cantorWrites 0 0, p.1 < p.2) ∧
    (cantorWrites 0 0).Pairwise (fun p q ↦ p.2 ≤ q.1 ∨ q.2 ≤ p.1) ∧
    (∀ t : ℝ≥0, ∃ b > t, ∃ p ∈ cantorWrites 0 0, t ≤ p.1 ∧ p.2 ≤ b) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro p (hp | ⟨k, rfl⟩)
    · exact NNReal.coe_lt_coe.mp hp.bounds.2.1
    · change (↑(k + 1 : ℕ) : ℝ≥0) < ↑(k + 2 : ℕ)
      exact_mod_cast (show k + 1 < k + 2 by omega)
  · intro p hp q hq hpq
    rcases hp with hp | ⟨k, rfl⟩ <;> rcases hq with hq | ⟨l, rfl⟩
    · have hne : ((p.1 : ℝ), (p.2 : ℝ)) ≠ ((q.1 : ℝ), (q.2 : ℝ)) := fun he ↦
        hpq (Prod.ext (NNReal.coe_injective (congrArg Prod.fst he))
          (NNReal.coe_injective (congrArg Prod.snd he)))
      exact (hp.separated hq hne).imp NNReal.coe_le_coe.mp NNReal.coe_le_coe.mp
    · left
      change p.2 ≤ (↑(l + 1 : ℕ) : ℝ≥0)
      have hb : p.2 < 1 := NNReal.coe_lt_coe.mp (by simpa using hp.bounds.2.2)
      exact hb.le.trans (by exact_mod_cast (show 1 ≤ l + 1 by omega))
    · right
      change q.2 ≤ (↑(k + 1 : ℕ) : ℝ≥0)
      have hb : q.2 < 1 := NNReal.coe_lt_coe.mp (by simpa using hq.bounds.2.2)
      exact hb.le.trans (by exact_mod_cast (show 1 ≤ k + 1 by omega))
    · rcases lt_trichotomy k l with hkl | rfl | hlk
      · left
        change (↑(k + 2 : ℕ) : ℝ≥0) ≤ ↑(l + 1 : ℕ)
        exact_mod_cast (show k + 2 ≤ l + 1 by omega)
      · exact (hpq rfl).elim
      · right
        change (↑(l + 2 : ℕ) : ℝ≥0) ≤ ↑(k + 1 : ℕ)
        exact_mod_cast (show l + 2 ≤ k + 1 by omega)
  · intro t
    obtain ⟨k, hk⟩ := exists_nat_gt t
    have hs : (k : ℝ≥0) ≤ ↑(k + 1 : ℕ) := by exact_mod_cast (show k ≤ k + 1 by omega)
    have ht : (k : ℝ≥0) ≤ ↑(k + 2 : ℕ) := by exact_mod_cast (show k ≤ k + 2 by omega)
    exact ⟨_, hk.trans_le ht, _, Or.inr ⟨k, rfl⟩, hk.le.trans hs, le_rfl⟩

example : ¬ IsTotallyAsynchronousRun id univ id cantorTrace cantorWrites := by
  intro h
  obtain ⟨_, _, _, _, _, hhold, _⟩ := isTotallyAsynchronousRun_iff.mp h
  have hgap : Disjoint (Ioc (0 : ℝ≥0) 1)
      (Prod.snd '' {p ∈ cantorWrites 0 0 | cantorTrace p.1 0 0 ≠ cantorTrace p.2 0 0}) := by
    rw [Set.disjoint_left]
    rintro _ _ ⟨p, ⟨hp, hne⟩, _⟩
    exact hne (cantorWrites_noop p hp)
  have heq := (hhold 0 0).2.1 0 1 (by norm_num) hgap
  norm_num [cantorTrace, staircase_zero le_rfl, staircase_one le_rfl] at heq

end Cslib.Algorithms.Networking.AsynchronousIteration.Tests
