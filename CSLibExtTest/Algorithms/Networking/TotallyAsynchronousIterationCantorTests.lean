/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Networking.TotallyAsynchronousIteration
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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

example : ¬ IsAbsolutelySummableAsynchronousRun id univ id cantorTrace cantorWrites := by
  intro h
  obtain ⟨_, _, _, _, _, hhold, _⟩ := isAbsolutelySummableAsynchronousRun_iff.mp h
  have hgap : Disjoint (Ioc (0 : ℝ≥0) 1)
      (Prod.snd '' {p ∈ cantorWrites 0 0 | cantorTrace p.1 0 0 ≠ cantorTrace p.2 0 0}) := by
    rw [Set.disjoint_left]
    rintro _ _ ⟨p, ⟨hp, hne⟩, _⟩
    exact hne (cantorWrites_noop p hp)
  have heq := (hhold 0 0).1 0 1 (by norm_num) hgap
  norm_num [cantorTrace, staircase_zero le_rfl, staircase_one le_rfl] at heq

open MeasureTheory

private abbrev Gap := {p : ℝ × ℝ // MiddleThird p.1 p.2}

private def gapLength (p : Gap) : ℝ := p.val.2 - p.val.1

private theorem gapLength_nonneg (p : Gap) : 0 ≤ gapLength p := sub_nonneg.mpr p.prop.bounds.2.1.le

private theorem sum_gapLength_le_one (F : Finset Gap) : ∑ p ∈ F, gapLength p ≤ 1 := by
  let inside (p : Gap) := Ioo p.val.1 p.val.2
  have hdis : (↑F : Set Gap).PairwiseDisjoint inside := by
    intro p _ q _ hpq
    change Disjoint (inside p) (inside q)
    rw [Set.disjoint_left]
    intro z hz hz'
    rcases p.prop.separated q.prop (fun h ↦ hpq (Subtype.ext h)) with h | h
    · exact (hz.2.trans_le h).not_ge hz'.1.le
    · exact (hz'.2.trans_le h).not_ge hz.1.le
  have hsub : (⋃ p ∈ F, inside p) ⊆ Icc (0 : ℝ) 1 := by
    intro z hz
    simp only [mem_iUnion] at hz
    obtain ⟨p, _, hz⟩ := hz
    exact ⟨(p.prop.bounds.1.trans hz.1).le, (hz.2.trans p.prop.bounds.2.2).le⟩
  have hcast : ENNReal.ofReal (∑ p ∈ F, gapLength p) = ∑ p ∈ F, ENNReal.ofReal (gapLength p) := by
    classical
    clear hsub hdis
    induction F using Finset.induction_on with
    | empty => simp
    | insert p F hp ih =>
      simp only [Finset.sum_insert hp, ENNReal.ofReal_add (gapLength_nonneg p)
        (Finset.sum_nonneg (fun q _ ↦ gapLength_nonneg q)), ih]
  have hvol : (∑ p ∈ F, volume (inside p)) = ∑ p ∈ F, ENNReal.ofReal (gapLength p) := by
    simp only [inside, Real.volume_Ioo, gapLength]
  have hle : ENNReal.ofReal (∑ p ∈ F, gapLength p) ≤ 1 := by
    rw [hcast, ← hvol, ← measure_biUnion_finset hdis (fun _ _ ↦ measurableSet_Ioo)]
    exact (measure_mono hsub).trans_eq (by simp [Real.volume_Icc])
  have h := ENNReal.toReal_mono ENNReal.one_ne_top hle
  simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun p _ ↦ gapLength_nonneg p))] using h

private theorem gapLength_summable : Summable gapLength :=
  summable_of_sum_le gapLength_nonneg sum_gapLength_le_one

private noncomputable def completed (t : ℝ) : ℝ :=
  ∑' p : Gap, if p.val.2 ≤ t then gapLength p else 0

private theorem completed_summable (t : ℝ) :
    Summable (fun p : Gap ↦ if p.val.2 ≤ t then gapLength p else 0) := by
  apply Summable.of_nonneg_of_le _ _ gapLength_summable
  · intro p
    split_ifs <;> simp [gapLength_nonneg p]
  · intro p
    split_ifs <;> simp [gapLength_nonneg p]

private theorem completed_nonneg (t : ℝ) : 0 ≤ completed t := by
  apply tsum_nonneg
  intro p
  split_ifs <;> simp [gapLength_nonneg p]

private theorem completed_le_one (t : ℝ) : completed t ≤ 1 := by
  refine ((completed_summable t).tsum_le_tsum ?_ gapLength_summable).trans
    (gapLength_summable.tsum_le_of_sum_le sum_gapLength_le_one)
  intro p
  split_ifs <;> simp [gapLength_nonneg p]

private theorem completed_zero : completed 0 = 0 := by
  simp [completed, fun (p : Gap) ↦ (p.prop.bounds.1.trans p.prop.bounds.2.1).not_ge]

private theorem completed_of_one_le {t : ℝ} (ht : 1 ≤ t) : completed t = ∑' p : Gap, gapLength p := by
  simp [completed, fun (p : Gap) ↦ p.prop.bounds.2.2.le.trans ht]

private theorem completed_jump (p : Gap) : completed p.val.2 - completed p.val.1 = gapLength p := by
  let d (q : Gap) := (if q.val.2 ≤ p.val.2 then gapLength q else 0) -
    if q.val.2 ≤ p.val.1 then gapLength q else 0
  have h : HasSum d (completed p.val.2 - completed p.val.1) :=
    (completed_summable _).hasSum.sub (completed_summable _).hasSum
  have hsingle : HasSum d (d p) := by
    apply hasSum_single
    intro q hne
    rcases q.prop.separated p.prop (fun h ↦ hne (Subtype.ext h)) with hqp | hpq
    · simp [d, hqp, hqp.trans p.prop.bounds.2.1.le]
    · have h' := hpq.trans_lt q.prop.bounds.2.1
      simp [d, h'.not_ge, (p.prop.bounds.2.1.trans h').not_ge]
  simpa [d, p.prop.bounds.2.1.not_ge] using h.unique hsingle

private noncomputable def mixed (t : ℝ) : ℝ := staircase t + completed t

private theorem mixed_jump (p : Gap) : mixed p.val.2 - mixed p.val.1 = gapLength p := by
  simp only [mixed, p.prop.noop]
  linarith [completed_jump p]

private theorem mixed_bounds (t : ℝ) : 0 ≤ mixed t ∧ mixed t ≤ 2 := by
  have hl : 0 ≤ staircase t := ge_of_tendsto (approx_tendsto t) (.of_forall fun n ↦ (approx_bounds n t).1)
  have hu : staircase t ≤ 1 := le_of_tendsto (approx_tendsto t) (.of_forall fun n ↦ (approx_bounds n t).2)
  exact ⟨add_nonneg hl (completed_nonneg t), by
    change staircase t + completed t ≤ 2
    linarith [completed_le_one t]⟩

private noncomputable def mixedTrace (t : ℝ≥0) (_ _ : Fin 1) : EReal := (mixed t : ℝ)

private theorem clip_mixed (t : ℝ≥0) :
    (max ((0 : ℝ) : EReal) (min ((2 : ℝ) : EReal) (mixedTrace t 0 0))).toReal = mixed t := by
  have hl : ((0 : ℝ) : EReal) ≤ ↑(mixed (t : ℝ)) := EReal.coe_le_coe_iff.mpr (mixed_bounds t).1
  have hu : (↑(mixed (t : ℝ)) : EReal) ≤ ((2 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (mixed_bounds t).2
  rw [mixedTrace, min_eq_right hu, max_eq_right hl, EReal.toReal_coe]

private abbrev FirstWindow := {p // p ∈ cantorWrites 0 (id 0) ∧ p.2 ∈ Ioc (0 : ℝ≥0) 1}

private def gapInterval (p : Gap) : FirstWindow :=
  ⟨(⟨p.val.1, p.prop.bounds.1.le⟩, ⟨p.val.2, (p.prop.bounds.1.trans p.prop.bounds.2.1).le⟩),
    Or.inl p.prop, (p.prop.bounds.1.trans p.prop.bounds.2.1), p.prop.bounds.2.2.le⟩

private theorem gapInterval_injective : Function.Injective gapInterval := by
  intro p q hpq
  apply Subtype.ext
  exact Prod.ext (congrArg (fun r : FirstWindow ↦ (r.val.1 : ℝ)) hpq)
    (congrArg (fun r : FirstWindow ↦ (r.val.2 : ℝ)) hpq)

private theorem gapInterval_surjective : Function.Surjective gapInterval := by
  rintro ⟨p, hp, hm⟩
  rcases hp with hp | ⟨k, rfl⟩
  · refine ⟨⟨((p.1 : ℝ), (p.2 : ℝ)), hp⟩, ?_⟩
    exact Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
  · have hlt : (1 : ℝ≥0) < ↑(k + 2 : ℕ) := by exact_mod_cast (show 1 < k + 2 by omega)
    exact (hlt.not_ge hm.2).elim

-- Genuine jumps do not make the previous interval guard sufficient: every gap
-- finish is a changing write, and the mixed trace is constant if none is crossed.
example (s t : ℝ≥0) (hst : s ≤ t)
    (hgap : Disjoint (Ioc s t)
      (Prod.snd '' {p ∈ cantorWrites 0 0 | mixedTrace p.1 0 0 ≠ mixedTrace p.2 0 0})) :
    mixedTrace t 0 0 = mixedTrace s 0 0 := by
  have hcross (p : Gap) : ¬ ((s : ℝ) < p.val.2 ∧ p.val.2 ≤ (t : ℝ)) := by
    intro hp
    have hne : mixedTrace (gapInterval p).val.1 0 0 ≠ mixedTrace (gapInterval p).val.2 0 0 := by
      intro he
      have he' : mixed p.val.1 = mixed p.val.2 := EReal.coe_injective he
      have hlen : 0 < gapLength p := sub_pos.mpr p.prop.bounds.2.1
      linarith [mixed_jump p]
    exact Set.disjoint_left.mp hgap
      (show (gapInterval p).val.2 ∈ Ioc s t from ⟨NNReal.coe_lt_coe.mp hp.1, NNReal.coe_le_coe.mp hp.2⟩)
      ⟨(gapInterval p).val, ⟨(gapInterval p).prop.1, hne⟩, rfl⟩
  have hstair := staircase_eq_of_no_gap_end (NNReal.coe_le_coe.mpr hst)
    (fun a b hp ↦ hcross ⟨(a, b), hp⟩)
  have hcompleted : completed t = completed s := by
    have hread (p : Gap) : p.val.2 ≤ (t : ℝ) ↔ p.val.2 ≤ (s : ℝ) :=
      ⟨fun ht ↦ le_of_not_gt fun hs ↦ hcross p ⟨hs, ht⟩, fun hs ↦ hs.trans (NNReal.coe_le_coe.mpr hst)⟩
    unfold completed
    congr 1
    funext p
    simp only [hread]
  simp only [mixedTrace, mixed, hstair, hcompleted]

-- Regardless of the chosen self-map, the mixed trace fails the pure-jump law:
-- its genuine jumps sum to the completed gap mass, but the staircase adds another unit.
example (f : ↑(univ : Set (Fin 1 → EReal)) → ↑(univ : Set (Fin 1 → EReal))) :
    ¬ IsAbsolutelySummableAsynchronousRun id univ f mixedTrace cantorWrites := by
  intro h
  obtain ⟨_, _, _, _, _, hh, _⟩ := isAbsolutelySummableAsynchronousRun_iff.mp h
  have hs := (hh 0 0).2.2.2 0 2 (by norm_num) 0 1 (by norm_num)
  have hsum : HasSum (fun p : FirstWindow ↦ mixed p.val.2 - mixed p.val.1)
      (mixed (1 : ℝ) - mixed (0 : ℝ)) := by
    simpa only [clip_mixed, NNReal.coe_zero, NNReal.coe_one] using hs
  have hsum' := (gapInterval_injective.hasSum_iff (fun p hp ↦ (hp (gapInterval_surjective p)).elim)).2 hsum
  have hsum'' : HasSum gapLength (mixed (1 : ℝ) - mixed (0 : ℝ)) := by
    convert hsum' using 1
    funext p
    exact (mixed_jump p).symm
  have heq := hsum''.unique gapLength_summable.hasSum
  simp [mixed, staircase_one le_rfl, staircase_zero le_rfl, completed_zero, completed_of_one_le le_rfl] at heq

end Cslib.Algorithms.Networking.AsynchronousIteration.Tests
