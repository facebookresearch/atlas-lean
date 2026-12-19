/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import MathlibExt.NumberTheory.Harmonic.EulerMascheroniBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The first-order error of the harmonic staircase -/

public section

open Filter Set
open scoped Topology

namespace Real

private lemma harmonic_floor_profile_bound (x : ℝ) (hx : 1 ≤ x) :
    |x * ((harmonic ⌊x⌋₊ : ℝ) - log x - eulerMascheroniConstant) - (1 / 2 - Int.fract x)| ≤
      4 / (⌊x⌋₊ : ℝ) := by
  let k : ℝ := ⌊x⌋₊
  let u := Int.fract x
  have hn := Nat.floor_pos.mpr hx
  have hk : 1 ≤ k := by
    change 1 ≤ (⌊x⌋₊ : ℝ)
    exact_mod_cast (show 1 ≤ ⌊x⌋₊ by omega)
  have hk₀ : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hx₀ := lt_of_lt_of_le zero_lt_one hx
  have hu : 0 ≤ u := Int.fract_nonneg _
  have hu' : u ≤ 1 := (Int.fract_lt_one _).le
  have hs : x = k + u := by
    have h := (Int.floor_add_fract x).symm
    rw [← Int.natCast_floor_eq_floor hx₀.le, Int.cast_natCast] at h
    exact h
  let D := (harmonic ⌊x⌋₊ : ℝ) - log k - eulerMascheroniConstant - 1 / (2 * k)
  have herr : |D| ≤ 1 / k ^ 2 := abs_harmonic_sub_log_sub_eulerMascheroniConstant_sub_le hn
  have hE : |x * D| ≤ 2 / k := by
    rw [abs_mul, abs_of_pos hx₀]
    calc
      _ ≤ x * (1 / k ^ 2) := mul_le_mul_of_nonneg_left herr hx₀.le
      _ ≤ 2 / k := by field_simp; linarith
  have hmain : 0 ≤ x * (log x - log k) - u := by
    have hlog := one_sub_inv_le_log_of_pos (div_pos hx₀ hk₀)
    rw [log_div hx₀.ne' hk₀.ne', inv_div] at hlog
    have h := mul_le_mul_of_nonneg_left hlog hx₀.le
    have he : x * (1 - k / x) = u := by field_simp; linarith
    linarith
  have hsmall : x * (log x - log k) - u ≤ 1 / k := by
    have hlog := log_le_sub_one_of_pos (div_pos hx₀ hk₀)
    rw [log_div hx₀.ne' hk₀.ne'] at hlog
    have h := mul_le_mul_of_nonneg_left hlog hx₀.le
    have he : x * (x / k - 1) - u = u ^ 2 / k := by rw [hs]; field_simp; ring
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]
    linarith [div_le_div_of_nonneg_right hu2 hk₀.le]
  have hphase : x / (2 * k) - 1 / 2 = u / (2 * k) := by field_simp; linarith
  have huK : u / (2 * k) ≤ 1 / k := by field_simp; linarith
  have hsplit : x * ((harmonic ⌊x⌋₊ : ℝ) - log x - eulerMascheroniConstant) - (1 / 2 - u) =
      x * D + u / (2 * k) - (x * (log x - log k) - u) := by
    dsimp only [D]; linear_combination hphase
  rw [hsplit]; change |x * D + u / (2 * k) - (x * (log x - log k) - u)| ≤ 4 / k
  rw [abs_le]; constructor <;>
    linarith [show 4 / k = 4 * (1 / k) by ring, show 2 / k = 2 * (1 / k) by ring,
      (abs_le.mp hE).1, (abs_le.mp hE).2, div_nonneg hu (by positivity : 0 ≤ 2 * k),
      one_div_pos.mpr hk₀]

/-- **The sawtooth correction to the harmonic staircase.** Let $H_n=\sum_{k=1}^n 1/k$ and let
$\gamma$ be the Euler–Mascheroni constant. As real $x$ tends to $+\infty$,
$x(H_{\lfloor x\rfloor}-\log x-\gamma)-(1/2-\{x\})$ tends to zero, where $\{x\}$ is the
fractional part of $x$.

Source: proved here. -/
theorem tendsto_harmonic_floor_sub_sawtooth : Tendsto (fun x : ℝ =>
    x * ((harmonic ⌊x⌋₊ : ℝ) - log x - eulerMascheroniConstant) - (1 / 2 - Int.fract x))
      atTop (𝓝 0) := by
  apply squeeze_zero_norm' _
    ((tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop).const_div_atTop 4)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact harmonic_floor_profile_bound x hx

/-- **Cluster interval for the scaled harmonic staircase error.** Write $H_n=\sum_{k=1}^n 1/k$
and let $\gamma$ be the Euler–Mascheroni constant. The cluster values of
$x(H_{\lfloor x\rfloor}-\log x-\gamma)$ as real $x$ tends to $+\infty$ are exactly the points of
$[-1/2,1/2]$.

Source: proved here. -/
theorem mapClusterPt_harmonic_floor_iff (y : ℝ) : MapClusterPt y atTop (fun x : ℝ =>
    x * ((harmonic ⌊x⌋₊ : ℝ) - log x - eulerMascheroniConstant)) ↔ y ∈ Icc (-(1 / 2)) (1 / 2) := by
  constructor
  · intro h
    obtain ⟨x, he, hx⟩ := h.exists_seq_tendsto
    have hd := tendsto_harmonic_floor_sub_sawtooth.comp hx
    have hp : Tendsto (fun n => 1 / 2 - Int.fract (x n)) atTop (𝓝 y) := by
      simpa [Function.comp_def] using he.sub hd
    apply isClosed_Icc.mem_of_tendsto hp
    exact Eventually.of_forall fun n => ⟨by linarith [Int.fract_lt_one (x n)],
      by linarith [Int.fract_nonneg (x n)]⟩
  · intro hy
    let v := 1 / 2 - y
    have hv : 0 ≤ v := sub_nonneg.mpr hy.2
    have hv' : v ≤ 1 := by dsimp [v]; linarith [hy.1]
    let u (n : ℕ) := v * (1 - 1 / ((n : ℝ) + 1))
    have hu (n : ℕ) : u n ∈ Ico 0 1 := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
      have h2 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      refine ⟨mul_nonneg hv (by linarith), ?_⟩
      exact (mul_le_mul_of_nonneg_right hv' (by linarith : 0 ≤ 1 - 1 / ((n : ℝ) + 1))).trans_lt
        (by simpa using sub_lt_self 1 h2)
    have hlim : Tendsto u atTop (𝓝 v) := by
      simpa [u] using (tendsto_const_nhds (x := v)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat)
    let x (n : ℕ) := (n : ℝ) + u n
    have hx : Tendsto x atTop atTop := tendsto_natCast_atTop_atTop.atTop_add hlim
    apply MapClusterPt.of_comp hx
    apply Tendsto.mapClusterPt
    have he := (tendsto_harmonic_floor_sub_sawtooth.comp hx).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hlim)
    have hfract (n : ℕ) : Int.fract (x n) = u n :=
      (Int.fract_natCast_add n _).trans (Int.fract_eq_self.mpr (hu n))
    simpa [Function.comp_def, hfract, v] using he

end Real
