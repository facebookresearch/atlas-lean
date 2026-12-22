/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

/-!
# Pointwise decay from damped orbit envelopes

When an update reads one coordinate at a fixed successor along a dependency orbit,
a uniform state bound in space is unnecessary. It suffices that the time-uniform
bound at the far end of an orbit segment tends to zero after multiplication by
the gain of the segment. Pointwise vanishing errors can then be controlled on each
fixed finite segment.
-/

public section

open Filter Topology Function

variable {ι : Type*}

/-- Unrolling a contractive step along a dependency orbit gives a damped initial
value and at most `d` copies of the error ceiling. -/
theorem abs_le_damped_orbit_window (f : ι → ι) (x e : ℕ → ι → ℝ) {q b : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hb : 0 ≤ b)
    (step : ∀ k i, |x (k + 1) i| ≤ q * |x k (f i)| + |e k i|)
    (N d : ℕ) (i : ι)
    (small : ∀ j < d, ∀ k ≥ N, |e k ((f^[j]) i)| ≤ b) :
    |x (N + d) i| ≤ q ^ d * |x N ((f^[d]) i)| + (d : ℝ) * b := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    have old := ih (f i) fun j hj k hk ↦ by
      simpa only [Function.iterate_succ_apply] using small (j + 1) (Nat.succ_lt_succ hj) k hk
    have last : |e (N + d) i| ≤ b := by
      simpa using small 0 (Nat.zero_lt_succ d) (N + d) (Nat.le_add_right N d)
    have advance := step (N + d) i
    have errorBudget : q * ((d : ℝ) * b) ≤ (d : ℝ) * b :=
      mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg d) hb) hq1
    have scaled := mul_le_mul_of_nonneg_left old hq
    rw [Nat.add_succ, Nat.cast_succ, Function.iterate_succ_apply, pow_succ]
    rw [mul_add] at scaled
    linarith only [advance, scaled, last, errorBudget]

private theorem exists_orbit_error_cutoff (f : ι → ι) (e : ℕ → ι → ℝ)
    (vanish : ∀ i, Tendsto (fun k ↦ e k i) atTop (𝓝 0)) {b : ℝ} (hb : 0 < b)
    (d : ℕ) (i : ι) : ∃ N : ℕ, ∀ j < d, ∀ k ≥ N, |e k ((f^[j]) i)| ≤ b := by
  induction d generalizing i with
  | zero => exact ⟨0, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  | succ d ih =>
    obtain ⟨N, hN⟩ := ih (f i)
    obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp (vanish i) b hb
    refine ⟨max N L, fun j hj k hk ↦ ?_⟩
    cases j with
    | zero =>
      have h := (hL k ((le_max_right N L).trans hk)).le
      simpa [Real.dist_eq] using h
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact hN j (Nat.lt_of_succ_lt_succ hj) k ((le_max_left N L).trans hk)

/-- Pointwise vanishing errors give pointwise decay if the damped bounds on the
initial state at the far end of a dependency segment vanish with its length.
The state envelope can be unbounded across coordinates. -/
theorem tendsto_zero_of_damped_orbit_envelope (f : ι → ι) (B : ι → ℝ)
    (x e : ℕ → ι → ℝ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (bounded : ∀ k i, |x k i| ≤ B i)
    (step : ∀ k i, |x (k + 1) i| ≤ q * |x k (f i)| + |e k i|)
    (vanish : ∀ i, Tendsto (fun k ↦ e k i) atTop (𝓝 0)) (i : ι)
    (envelope : Tendsto (fun d ↦ q ^ d * B ((f^[d]) i)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ x k i) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨d, hd⟩ := Metric.tendsto_atTop.mp envelope (ε / 2) (half_pos hε)
  have near := hd d le_rfl
  rw [Real.dist_eq, sub_zero] at near
  have first := (le_abs_self _).trans_lt near
  have den : 0 < (d : ℝ) + 1 := by positivity
  let b := ε / 2 / ((d : ℝ) + 1)
  have hb : 0 < b := div_pos (half_pos hε) den
  have budget : (d : ℝ) * b ≤ ε / 2 := calc
    (d : ℝ) * b ≤ ((d : ℝ) + 1) * b :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb.le
    _ = ε / 2 := by rw [mul_comm]; exact div_mul_cancel₀ _ den.ne'
  obtain ⟨N, hN⟩ := exists_orbit_error_cutoff f e vanish hb d i
  refine ⟨N + d, fun k hk ↦ ?_⟩
  have hNd : N ≤ k - d := by omega
  have h := abs_le_damped_orbit_window f x e hq hq1 hb.le step (k - d) d i
    (fun j hj l hl ↦ hN j hj l (hNd.trans hl))
  have transient := mul_le_mul_of_nonneg_left (bounded (k - d) ((f^[d]) i)) (pow_nonneg hq d)
  rw [Nat.sub_add_cancel (by omega : d ≤ k)] at h
  rw [Real.dist_eq, sub_zero]
  linarith only [h, transient, first, budget]

/-- An orbit envelope that grows by at most `c` at each dependency step has
vanishing damped bounds when the effective factor `q * c` is less than one. -/
theorem tendsto_zero_damped_orbit_envelope_of_growth (f : ι → ι) (B : ι → ℝ)
    {q c : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c) (hqc : q * c < 1)
    (nonnegative : ∀ i, 0 ≤ B i) (growth : ∀ i, B (f i) ≤ c * B i) (i : ι) :
    Tendsto (fun d ↦ q ^ d * B ((f^[d]) i)) atTop (𝓝 0) := by
  have along (d : ℕ) : B ((f^[d]) i) ≤ c ^ d * B i := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      calc
        B (f ((f^[d]) i)) ≤ c * B ((f^[d]) i) := growth _
        _ ≤ c * (c ^ d * B i) := mul_le_mul_of_nonneg_left ih hc
        _ = c ^ d * c * B i := by ring
  have comparison (d : ℕ) : q ^ d * B ((f^[d]) i) ≤ (q * c) ^ d * B i := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (along d) (pow_nonneg hq d)
  have limit : Tendsto (fun d ↦ (q * c) ^ d * B i) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hq hc) hqc).mul_const (B i)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp limit ε hε
  refine ⟨N, fun d hd ↦ ?_⟩
  have near := hN d hd
  rw [Real.dist_eq, sub_zero] at near ⊢
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg hq d) (nonnegative _))]
  exact (comparison d).trans_lt ((le_abs_self _).trans_lt near)
