/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# An unbounded unit response obstructs convergence for vanishing inputs

For nonnegative scalar gains, take the reciprocal of one plus the running peak
of the unit response as a nonincreasing input. When the unit response is unbounded,
this input tends to zero, but at arbitrarily late record times the resulting
zero-initial-state response is at least one half. No monotonicity of the unit
response itself is assumed.
-/

public section

open Filter Topology

private noncomputable def runningPeak (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => r 0
  | n + 1 => max (runningPeak r n) (r (n + 1))

private theorem le_runningPeak (r : ℕ → ℝ) (n : ℕ) : r n ≤ runningPeak r n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

private theorem runningPeak_monotone (r : ℕ → ℝ) : Monotone (runningPeak r) :=
  monotone_nat_of_le_succ (fun _ ↦ le_max_left _ _)

private theorem runningPeak_attained (r : ℕ → ℝ) (n : ℕ) :
    ∃ k ≤ n, runningPeak r n = r k := by
  induction n with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
    rw [runningPeak]
    rcases le_total (runningPeak r n) (r (n + 1)) with h | h
    · exact ⟨n + 1, le_rfl, max_eq_right h⟩
    · obtain ⟨k, hk, heq⟩ := ih
      exact ⟨k, hk.trans (Nat.le_succ n), (max_eq_left h).trans heq⟩

private noncomputable def forcedResponse (q e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => q n * forcedResponse q e n + e n

private theorem response_nonneg {q e x : ℕ → ℝ} (hq : ∀ n, 0 ≤ q n) (he : ∀ n, 0 ≤ e n)
    (hzero : x 0 = 0) (step : ∀ n, x (n + 1) = q n * x n + e n) (n : ℕ) : 0 ≤ x n := by
  induction n with
  | zero => rw [hzero]
  | succ n ih => rw [step]; exact add_nonneg (mul_nonneg (hq n) ih) (he n)

/-- For nonnegative gains and an unbounded zero-initial unit response, some nonnegative
input tending to zero has a zero-initial response at least `1/2` arbitrarily late. -/
theorem exists_vanishing_input_of_unbounded_unit_response (q r : ℕ → ℝ)
    (hq : ∀ n, 0 ≤ q n) (hr0 : r 0 = 0) (hrstep : ∀ n, r (n + 1) = q n * r n + 1)
    (unbounded : ∀ C : ℝ, ∃ n, C < r n) :
    ∃ e x : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      x 0 = 0 ∧ (∀ n, x (n + 1) = q n * x n + e n) ∧ (∀ n, 0 ≤ x n) ∧
        ∀ N, ∃ n ≥ N, (1 / 2 : ℝ) ≤ x n := by
  let M := runningPeak r
  let e (n : ℕ) : ℝ := 1 / (1 + M (n + 1))
  let x := forcedResponse q e
  have r0 (n : ℕ) : 0 ≤ r n := response_nonneg (e := fun _ ↦ 1) hq (fun _ ↦ zero_le_one)
    hr0 hrstep n
  have Mmono : Monotone M := runningPeak_monotone r
  have den (n : ℕ) : 0 < 1 + M n := by
    have h := (r0 n).trans (le_runningPeak r n)
    change 0 < 1 + runningPeak r n
    linarith
  have e0 (n : ℕ) : 0 ≤ e n := div_nonneg zero_le_one (den (n + 1)).le
  have eLimit : Tendsto e atTop (𝓝 0) := by
    have grows : Tendsto (fun n ↦ 1 + M (n + 1)) atTop atTop := by
      apply tendsto_atTop.mpr
      intro C
      obtain ⟨k, hk⟩ := unbounded C
      refine eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩
      have h : C ≤ M (n + 1) := hk.le.trans ((le_runningPeak r k).trans
        (Mmono (hn.trans (Nat.le_succ n))))
      linarith
    have invLimit := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp grows
    change Tendsto (fun n : ℕ ↦ (1 + M (n + 1))⁻¹) atTop (𝓝 (0 : ℝ)) at invLimit
    simpa only [e, one_div] using invLimit
  have x0 : x 0 = 0 := rfl
  have step (n : ℕ) : x (n + 1) = q n * x n + e n := rfl
  have lower (n : ℕ) : r n / (1 + M n) ≤ x n := by
    induction n with
    | zero => rw [hr0, zero_div, x0]
    | succ n ih =>
      have hden : (1 : ℝ) + M n ≤ 1 + M (n + 1) :=
        add_le_add (le_refl 1) (Mmono (Nat.le_succ n))
      have old : r n / (1 + M (n + 1)) ≤ x n :=
        (div_le_div_of_nonneg_left (r0 n) (den n) hden).trans ih
      rw [hrstep n, step n, add_div, mul_div_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left old (hq n)) (le_refl (e n))
  refine ⟨e, x, e0, eLimit, x0, step, response_nonneg hq e0 x0 step, ?_⟩
  intro N
  obtain ⟨j, hj⟩ := unbounded (max 1 (M N))
  obtain ⟨k, hkj, hkval⟩ := runningPeak_attained r j
  have hkbig : max 1 (M N) < r k := hj.trans_le ((le_runningPeak r j).trans_eq hkval)
  have hkN : N ≤ k := le_of_not_gt (fun h ↦
    (not_le_of_gt hkbig) ((le_runningPeak r k).trans ((Mmono h.le).trans (le_max_right _ _))))
  have hkpeak : M k = r k := le_antisymm ((Mmono hkj).trans_eq hkval) (le_runningPeak r k)
  refine ⟨k, hkN, le_trans ?_ (lower k)⟩
  apply (le_div_iff₀ (den k)).mpr
  rw [hkpeak]
  linarith [(le_max_left 1 (M N)).trans_lt hkbig]

/-- If every zero-initial response to a nonnegative vanishing input tends to zero,
the zero-initial response to unit input is bounded above. -/
theorem bounded_unit_response_of_all_vanishing_inputs (q r : ℕ → ℝ)
    (hq : ∀ n, 0 ≤ q n) (hr0 : r 0 = 0) (hrstep : ∀ n, r (n + 1) = q n * r n + 1)
    (stable : ∀ e x : ℕ → ℝ, (∀ n, 0 ≤ e n) → Tendsto e atTop (𝓝 0) →
      x 0 = 0 → (∀ n, x (n + 1) = q n * x n + e n) → (∀ n, 0 ≤ x n) → Tendsto x atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ n, r n ≤ C := by
  apply Classical.byContradiction
  intro fail
  have unbounded (C : ℝ) : ∃ n, C < r n := Classical.byContradiction (fun no ↦
    fail ⟨C, fun n ↦ le_of_not_gt (fun hn ↦ no ⟨n, hn⟩)⟩)
  obtain ⟨e, x, he, heLimit, hzero, hxstep, hx, hlarge⟩ :=
    exists_vanishing_input_of_unbounded_unit_response q r hq hr0 hrstep unbounded
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (stable e x he heLimit hzero hxstep hx) (1 / 2)
    (by linarith)
  obtain ⟨n, hn, hvalue⟩ := hlarge N
  have h := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx n)] at h
  exact (not_lt_of_ge hvalue) h
