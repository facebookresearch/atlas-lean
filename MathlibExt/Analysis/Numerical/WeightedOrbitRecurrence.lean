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
# Weighted orbit recurrences

For a recurrence that reads one fixed successor coordinate with a nonnegative
coordinate-dependent gain, the gain product transports the initial value and
the accumulated prefix gains transport the local errors. The gains may exceed
one at individual coordinates. A time-uniform state envelope that decays under
the orbit products suffices for pointwise convergence with pointwise vanishing
errors.
-/

public section

open Filter Topology Function

variable {ι : Type*}

/-- The product of the gains on the first `d` steps of the dependency orbit. -/
noncomputable def orbitGainProduct (f : ι → ι) (q : ι → ℝ) : ℕ → ι → ℝ
  | 0, _ => 1
  | d + 1, i => q i * orbitGainProduct f q d (f i)

/-- The sum of the gain products of lengths `0` through `d - 1`, or zero at `d = 0`. -/
noncomputable def orbitErrorResponse (f : ι → ι) (q : ι → ℝ) : ℕ → ι → ℝ
  | 0, _ => 0
  | d + 1, i => 1 + q i * orbitErrorResponse f q d (f i)

@[simp] theorem orbitGainProduct_zero (f : ι → ι) (q : ι → ℝ) (i : ι) :
    orbitGainProduct f q 0 i = 1 := by simp only [orbitGainProduct]

@[simp] theorem orbitGainProduct_succ (f : ι → ι) (q : ι → ℝ) (d : ℕ) (i : ι) :
    orbitGainProduct f q (d + 1) i = q i * orbitGainProduct f q d (f i) := by
  simp only [orbitGainProduct]

@[simp] theorem orbitErrorResponse_zero (f : ι → ι) (q : ι → ℝ) (i : ι) :
    orbitErrorResponse f q 0 i = 0 := by simp only [orbitErrorResponse]

@[simp] theorem orbitErrorResponse_succ (f : ι → ι) (q : ι → ℝ) (d : ℕ) (i : ι) :
    orbitErrorResponse f q (d + 1) i = 1 + q i * orbitErrorResponse f q d (f i) := by
  simp only [orbitErrorResponse]

private theorem orbitGainProduct_nonneg (f : ι → ι) (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (d : ℕ) (i : ι) : 0 ≤ orbitGainProduct f q d i := by
  induction d generalizing i with
  | zero => exact zero_le_one
  | succ d ih => exact mul_nonneg (hq i) (ih (f i))

private theorem orbitErrorResponse_nonneg (f : ι → ι) (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (d : ℕ) (i : ι) : 0 ≤ orbitErrorResponse f q d i := by
  induction d generalizing i with
  | zero => exact le_rfl
  | succ d ih => exact add_nonneg zero_le_one (mul_nonneg (hq i) (ih (f i)))

/-- A finite window propagates the initial value by the orbit gain product and a
common error ceiling by the accumulated response. No individual gain must be at most one. -/
theorem abs_le_weighted_orbit_window (f : ι → ι) (q : ι → ℝ) (x e : ℕ → ι → ℝ)
    (hq : ∀ i, 0 ≤ q i)
    (step : ∀ k i, |x (k + 1) i| ≤ q i * |x k (f i)| + |e k i|)
    {b : ℝ} (N d : ℕ) (i : ι)
    (small : ∀ j < d, ∀ k ≥ N, |e k ((f^[j]) i)| ≤ b) :
    |x (N + d) i| ≤
      orbitGainProduct f q d i * |x N ((f^[d]) i)| + orbitErrorResponse f q d i * b := by
  induction d generalizing i with
  | zero => simp [orbitGainProduct, orbitErrorResponse]
  | succ d ih =>
    have prev := ih (f i) fun j hj k hk ↦ by
      simpa only [Function.iterate_succ_apply] using small (j + 1) (Nat.succ_lt_succ hj) k hk
    have last : |e (N + d) i| ≤ b := by
      simpa using small 0 (Nat.zero_lt_succ d) (N + d) (Nat.le_add_right N d)
    rw [Nat.add_succ, Function.iterate_succ_apply, orbitGainProduct, orbitErrorResponse]
    calc
      _ ≤ q i * |x (N + d) (f i)| + |e (N + d) i| := step _ _
      _ ≤ q i * (orbitGainProduct f q d (f i) * |x N ((f^[d]) (f i))| +
          orbitErrorResponse f q d (f i) * b) + b :=
        add_le_add (mul_le_mul_of_nonneg_left prev (hq i)) last
      _ = _ := by ring

private theorem exists_weighted_orbit_cutoff (f : ι → ι) (e : ℕ → ι → ℝ)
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
      simpa [Real.dist_eq] using (hL k ((le_max_right N L).trans hk)).le
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact hN j (Nat.lt_of_succ_lt_succ hj) k ((le_max_left N L).trans hk)

/-- Pointwise vanishing errors imply pointwise decay at `i` when the damped state
bounds vanish along its dependency orbit. The response only has to be finite at
each chosen depth; it need not be bounded uniformly in the depth. -/
theorem tendsto_zero_of_weighted_orbit_envelope (f : ι → ι) (q B : ι → ℝ)
    (x e : ℕ → ι → ℝ) (hq : ∀ i, 0 ≤ q i) (bounded : ∀ k i, |x k i| ≤ B i)
    (step : ∀ k i, |x (k + 1) i| ≤ q i * |x k (f i)| + |e k i|)
    (vanish : ∀ i, Tendsto (fun k ↦ e k i) atTop (𝓝 0)) (i : ι)
    (envelope : Tendsto (fun d ↦ orbitGainProduct f q d i * B ((f^[d]) i)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ x k i) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨d, hd⟩ := Metric.tendsto_atTop.mp envelope (ε / 2) (half_pos hε)
  have near := hd d le_rfl
  rw [Real.dist_eq, sub_zero] at near
  have first := (le_abs_self _).trans_lt near
  let a := orbitErrorResponse f q d i
  have a0 : 0 ≤ a := orbitErrorResponse_nonneg f q hq d i
  have den : 0 < a + 1 := by linarith
  let b := ε / 2 / (a + 1)
  have hb : 0 < b := div_pos (half_pos hε) den
  have budget : orbitErrorResponse f q d i * b ≤ ε / 2 := calc
    a * b ≤ (a + 1) * b := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb.le
    _ = ε / 2 := by rw [mul_comm]; exact div_mul_cancel₀ _ den.ne'
  obtain ⟨N, hN⟩ := exists_weighted_orbit_cutoff f e vanish hb d i
  refine ⟨N + d, fun k hk ↦ ?_⟩
  have hNd : N ≤ k - d := by omega
  have h := abs_le_weighted_orbit_window f q x e hq step (k - d) d i
    (fun j hj l hl ↦ hN j hj l (hNd.trans hl))
  have transient := mul_le_mul_of_nonneg_left (bounded (k - d) ((f^[d]) i))
    (orbitGainProduct_nonneg f q hq d i)
  rw [Nat.sub_add_cancel (by omega : d ≤ k)] at h
  rw [Real.dist_eq, sub_zero]
  linarith only [h, transient, first, budget]

/-- A one-step comparison of a nonnegative state envelope gives geometric decay
of its damped values. It permits amplification where the successor envelope is smaller. -/
theorem tendsto_zero_weighted_orbit_envelope_of_comparison (f : ι → ι) (q B : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hB : ∀ i, 0 ≤ B i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (comparison : ∀ i, q i * B (f i) ≤ ρ * B i) (i : ι) :
    Tendsto (fun d ↦ orbitGainProduct f q d i * B ((f^[d]) i)) atTop (𝓝 0) := by
  have along (d : ℕ) (j : ι) : orbitGainProduct f q d j * B ((f^[d]) j) ≤ ρ ^ d * B j := by
    induction d generalizing j with
    | zero => simp [orbitGainProduct]
    | succ d ih =>
      rw [orbitGainProduct, Function.iterate_succ_apply, pow_succ]
      calc
        _ = q j * (orbitGainProduct f q d (f j) * B ((f^[d]) (f j))) := mul_assoc _ _ _
        _ ≤ q j * (ρ ^ d * B (f j)) := mul_le_mul_of_nonneg_left (ih (f j)) (hq j)
        _ = ρ ^ d * (q j * B (f j)) := by ring
        _ ≤ ρ ^ d * (ρ * B j) := mul_le_mul_of_nonneg_left (comparison j) (pow_nonneg hρ0 d)
        _ = _ := (mul_assoc _ _ _).symm
  have limit : Tendsto (fun d ↦ ρ ^ d * B i) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (B i)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp limit ε hε
  refine ⟨N, fun d hd ↦ ?_⟩
  have near := hN d hd
  rw [Real.dist_eq, sub_zero] at near ⊢
  rw [abs_of_nonneg (mul_nonneg (orbitGainProduct_nonneg f q hq d i) (hB _))]
  exact (along d i).trans_lt ((le_abs_self _).trans_lt near)
