/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.BlockReadings
import MathlibExt.Analysis.FunctionalAnalysis.BanachLimit
import MathlibExt.Topology.JointIteratedLimits
import Mathlib.Data.Nat.Sqrt

open Filter Function Set Finset BoundedContinuousFunction MathlibExt.BlockReadings
open scoped Topology BoundedContinuousFunction

namespace BlockReadingsTest

noncomputable section

private noncomputable def stripes : ℕ →ᵇ ℝ := ofNormedAddCommGroupDiscrete
  (fun k : ℕ ↦ (k.sqrt % 2 : ℕ)) 1 fun k ↦ by
    rw [Real.norm_of_nonneg (by positivity)]; exact_mod_cast (show k.sqrt % 2 ≤ 1 by omega)

private abbrev A (n k : ℕ) := birkhoffAverage ℝ Nat.succ stripes (n+1) k
private lemma calcA (n k : ℕ) : A n k = ((n+1 : ℕ) : ℝ)⁻¹ *
    ∑ i ∈ range (n+1), stripes (k+i) := by
  have hs : Nat.succ = fun i ↦ i + 1 := rfl
  simp [A, birkhoffAverage, birkhoffSum, hs, add_right_iterate]

private lemma stripe_range : readings stripes = Set.Icc 0 1 := by
  have unit k : stripes k ∈ Set.Icc 0 1 := by
    change (0 : ℝ) ≤ ((k.sqrt % 2 : ℕ) : ℝ) ∧ ((k.sqrt % 2 : ℕ) : ℝ) ≤ 1
    exact ⟨by positivity, by exact_mod_cast (show k.sqrt % 2 ≤ 1 by omega)⟩
  have bounds n k : A n k ∈ Set.Icc 0 1 := by
    rw [calcA]; refine ⟨mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ (unit _).1), ?_⟩
    calc _ ≤ ((n+1 : ℕ) : ℝ)⁻¹ * ∑ _ ∈ range (n+1), (1 : ℝ) := by
           gcongr with i _; exact (unit _).2
         _ = 1 := by simp; field_simp
  have below n : BddBelow (Set.range (A n)) := ⟨0, fun _ ⟨k, eq⟩ ↦ eq ▸ (bounds n k).1⟩
  have above n : BddAbove (Set.range (A n)) := ⟨1, fun _ ⟨k, eq⟩ ↦ eq ▸ (bounds n k).2⟩
  have solid n m (h : n ≤ m+m) : A n (m^2) = (m % 2 : ℕ) := by
    have eq i (hi : i ∈ range (n+1)) : stripes (m^2+i) = (m % 2 : ℕ) := by
      change (((m^2+i).sqrt % 2 : ℕ) : ℝ) = _
      rw [Nat.sqrt_add_eq' m (by have := mem_range.mp hi; omega)]
    rw [calcA, sum_congr rfl eq]; simp [nsmul_eq_mul]; field_simp
  rw [readings_eq_intervals]; ext c; rw [mem_iInter]; constructor
  · intro h; exact ⟨(le_ciInf fun k ↦ (bounds 0 k).1).trans (h 0).1,
      (h 0).2.trans (ciSup_le fun k ↦ (bounds 0 k).2)⟩
  · intro hc n
    have lo := ciInf_le (below n) ((2*n)^2)
    have hi := le_ciSup (above n) ((2*n+1)^2)
    rw [solid n (2*n) (by omega)] at lo; rw [solid n (2*n+1) (by omega)] at hi
    norm_num at lo hi; exact ⟨lo.trans hc.1, hc.2.trans hi⟩

-- The alternating square annuli contain pure blocks of each symbol at every length.
example : readings stripes = Set.Icc 0 1 := stripe_range

-- An interior value is reached by individual blocks, even with quadratic lengths and
-- exponentially late starting cutoffs. No averaging of two different blocks is allowed.
example : ∃ s : ℕ → ℕ, (∀ n, 2^n ≤ s n) ∧
    Tendsto (fun n ↦ A (n^2) (s n)) atTop (𝓝 (3/7)) := by
  apply (late_blocks_iff stripes (3/7) (fun n ↦ n^2) (fun n ↦ 2^n)
    (tendsto_atTop_mono (fun n ↦ by change n ≤ n^2; nlinarith [Nat.le_mul_self n]) tendsto_id)).mp
  rw [stripe_range]; constructor <;> norm_num

-- Uniformity over starts really fails, for every proposed limiting value.
example (c : ℝ) : ¬ TendstoUniformly (fun n k ↦ A n k) (fun _ ↦ c) atTop := by
  intro h; have eq := (singleton_iff_uniform stripes c).mpr h; rw [stripe_range] at eq
  have z : (0 : ℝ) ∈ ({c} : Set ℝ) := eq ▸ (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  have o : (1 : ℝ) ∈ ({c} : Set ℝ) := eq ▸ (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  exact zero_ne_one ((mem_singleton_iff.mp z).trans (mem_singleton_iff.mp o).symm)

open MathlibExt.Analysis.FunctionalAnalysis.BanachLimit in
private lemma inhabited_readings (x : ℕ →ᵇ ℝ) : (readings x).Nonempty := by
  obtain ⟨L, hp, _, hi, hr⟩ := banach_limit
  exact ⟨L x, L, rfl, hp, hi, hr⟩

private lemma alternating_tail {x : ℕ →ᵇ ℝ} (h : ∀ᶠ n in atTop, x (n+1) = -x n) :
    readings x = {0} := by
  have only {v : ℝ} (hv : v ∈ readings x) : v = 0 := by
    obtain ⟨L, rfl, _, inv, reg⟩ := hv
    let y := x.compContinuous (⟨Nat.succ, continuous_of_discreteTopology⟩ : C(ℕ, ℕ))
    have hy := inv x y (fun _ ↦ rfl)
    have lim : Tendsto (fun n ↦ (x + y) n) atTop (𝓝 0) := EventuallyEq.tendsto (by
      filter_upwards [h] with n hn; change x n + x (n+1) = 0; rw [hn, add_neg_cancel])
    have hz := reg (x+y) 0 lim; rw [map_add, ← hy] at hz; linarith
  ext v; constructor
  · exact only
  · rintro rfl; obtain ⟨c, hc⟩ := inhabited_readings x; exact only hc ▸ hc

-- A tail that flips sign at every step has a uniform block mean of zero regardless of the prefix.
example (x : ℕ →ᵇ ℝ) (h : ∀ᶠ n in atTop, x (n+1) = -x n) :
    TendstoUniformly (fun n k : ℕ ↦ birkhoffAverage ℝ Nat.succ x (n+1) k) (fun _ ↦ 0) atTop :=
  (singleton_iff_uniform x 0).mp (alternating_tail h)

-- A width-one test alone would permit 1 for the alternating sequence. Width two already
-- excludes it: every pair has mean zero, although each individual term is ±1.
example : ∃ x : ℕ →ᵇ ℝ, x 0 = 1 ∧ x 1 = -1 ∧
    (∀ k, birkhoffAverage ℝ Nat.succ x 2 k = 0) ∧ readings x = {0} := by
  let x := ofNormedAddCommGroupDiscrete (fun n : ℕ ↦ (-1 : ℝ)^n) 1
    (fun _ ↦ by simp)
  have flip (n : ℕ) : x (n+1) = -x n := by simp [x, pow_succ]
  refine ⟨x, by simp [x], by simp [x], fun k ↦ ?_, alternating_tail (.of_forall flip)⟩
  simp [birkhoffAverage, birkhoffSum, sum_range_succ, flip]

-- For ordinary convergent input, every permitted length schedule and every starting
-- schedule give the same limit, including averages that start before convergence sets in.
example (x : ℕ →ᵇ ℝ) {c : ℝ} (h : Tendsto (fun n ↦ x n) atTop (𝓝 c))
    (len s : ℕ → ℕ) (hl : Tendsto len atTop atTop) :
    Tendsto (fun n ↦ birkhoffAverage ℝ Nat.succ x (len n+1) (s n)) atTop (𝓝 c) := by
  have allc {d : ℝ} (hd : d ∈ readings x) : d = c := by
    obtain ⟨L, rfl, _, _, reg⟩ := hd; exact reg x c h
  have eq : readings x = {c} := by
    ext d; constructor
    · exact allc
    · rintro rfl; obtain ⟨d, hd⟩ := inhabited_readings x; exact allc hd ▸ hd
  have uni := (singleton_iff_uniform x c).mp eq
  apply Metric.tendsto_nhds.mpr; intro ε he
  filter_upwards [hl.eventually (Metric.tendstoUniformly_iff.mp uni ε he)] with n hn
  rw [dist_comm]; exact hn (s n)

private def entry (i j : ℕ) : ℝ := (-1)^(i+j) / ((min (i+1) (j+1) : ℕ) : ℝ)
private noncomputable def row (i : ℕ) : ℕ →ᵇ ℝ := ofNormedAddCommGroupDiscrete (entry i) 1 (by
  intro j; rw [Real.norm_eq_abs, entry, abs_div, abs_neg_one_pow, abs_of_nonneg (by positivity)]
  have h : (1 : ℝ) ≤ (min (i+1) (j+1) : ℕ) := by
    exact_mod_cast (show 1 ≤ min (i+1) (j+1) by omega)
  simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h)

-- Lebl, Basic Analysis I, v6.3, §6.2, Exercise 6.2.14, p. 244. Main supplies the joint zero
-- limit and the absence of all ordinary row and column limits. Every row still has exactly
-- one Banach-limit value because its tail alternates with fixed magnitude.
example : Tendsto (fun p : ℕ × ℕ ↦ entry p.1 p.2) (atTop ×ˢ atTop) (𝓝 0) ∧
    (∀ i, ¬ ∃ l, Tendsto (entry i) atTop (𝓝 l)) ∧
    (∀ j, ¬ ∃ l, Tendsto (fun i ↦ entry i j) atTop (𝓝 l)) ∧ ∀ i, readings (row i) = {0} := by
  refine ⟨Real.tendsto_prod_alternating, Real.not_tendsto_rows_and_columns_alternating.1,
    Real.not_tendsto_rows_and_columns_alternating.2, fun i ↦ alternating_tail ?_⟩
  filter_upwards [eventually_ge_atTop i] with j hj
  change entry i (j+1) = -entry i j
  simp [entry, min_eq_left (show i+1 ≤ j+1 by omega), min_eq_left (show i+1 ≤ j+1+1 by omega),
    ← add_assoc, pow_succ, neg_div]

end

end BlockReadingsTest
