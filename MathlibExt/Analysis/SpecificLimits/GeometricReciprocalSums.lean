/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import MathlibExt.NumberTheory.Harmonic.EulerMascheroniDecimal
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Explicit estimates for harmonic numbers and geometrically weighted reciprocal sums

Explicit error bounds behind asymptotic expansions of sums built from terms `q ^ k / k` and
`q ^ k / (M ± k)` with `0 ≤ q < 1`, as they arise in mean absorption times of birth–death chains:

* `Real.abs_harmonic_sub_log_sub_eulerMascheroniConstant_sub_le`: for `n ≥ 1`,
  `|H_n - log n - γ - 1 / (2 n)| ≤ 1 / n²`;
* `Real.abs_sum_Ico_pow_div_add_log_le`: for `n ≥ 1`,
  `|∑_{k=1}^{n-1} q ^ k / k + log (1 - q)| ≤ q ^ n / (1 - q)`;
* `Real.abs_sum_range_pow_div_add_sub_le`: for `M > 0`,
  `|∑_{m<n} q ^ m / (M + m) - 1 / ((1 - q) M)| ≤ q ^ n / ((1 - q) M) + K_q / M²`;
* `Real.abs_sum_range_pow_div_sub_sub_le`: for `n ≤ M`,
  `|∑_{m<n} q ^ m / (M - m) - 1 / ((1 - q) M)| ≤ q ^ n / ((1 - q) M) + 2 K_q / M²`,

where `K_q = ∑_{m ≥ 0} m² q ^ m` (`Real.sqGeomSum`). As `N → ∞`, these give
`N (H_{N-1} - log N - γ + 1 / (2 N)) = O(1 / N)`, `N ∑_{j=1}^{N-1} q ^ j / (N - j) - q / (1 - q) =
O(1 / N)` and `N (∑_{j=1}^{N-1} q ^ j / j + log (1 - q)) = O(1 / N)`
(`Real.isBigO_harmonic_pred_sub_log`, `Real.isBigO_sum_Ico_pow_div_sub_sub`,
`Real.isBigO_sum_Ico_pow_div_add_log`).

## References

* T. M. Apostol, *An elementary view of Euler's summation formula*, Amer. Math. Monthly 106
  (1999), 409–418.
* R. A. Pires and A. G. M. Neves, *Asymptotic behavior of mean fixation times in the Moran process
  with frequency-independent fitnesses*, J. Math. Biol. 88 (2024), 12, Appendix A.
-/

@[expose] public section

open Finset Filter Asymptotics

namespace Real

/-- **Second moment of the geometric weights.** For a real number `q`, the sum
`K_q = ∑_{m ≥ 0} m² q ^ m` (Lean's `tsum`, `0` when the series does not converge; for
`0 ≤ q < 1` it converges). -/
noncomputable def sqGeomSum (q : ℝ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) ^ 2 * q ^ m

-- Every partial sum of `∑ m² q ^ m` is at most `K_q`, for `0 ≤ q < 1`.
theorem sum_range_sq_mul_pow_le_sqGeomSum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ m ∈ range n, (m : ℝ) ^ 2 * q ^ m ≤ sqGeomSum q := by
  have hs : Summable fun m : ℕ => (m : ℝ) ^ 2 * q ^ m :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by rwa [norm_of_nonneg hq0])
  exact hs.sum_le_tsum _ fun m _ => by positivity

-- `K_q ≥ 0` for `0 ≤ q < 1`.
theorem sqGeomSum_nonneg {q : ℝ} (hq0 : 0 ≤ q) : 0 ≤ sqGeomSum q :=
  tsum_nonneg fun m => by positivity

/-- **Harmonic numbers to second order.** For every natural number `n ≥ 1`, with
`H_n = ∑_{k=1}^{n} 1 / k` and `γ` the Euler–Mascheroni constant,
`|H_n - log n - γ - 1 / (2 n)| ≤ 1 / n²`. -/
theorem abs_harmonic_sub_log_sub_eulerMascheroniConstant_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |(harmonic n : ℝ) - log n - eulerMascheroniConstant - 1 / (2 * n)| ≤ 1 / (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := harmonic_sub_log_add_half_sub_eulerMascheroniConstant_mem_Ioo hn
  -- `log (n + 1/2) - log n = log (1 + y)` with `y = 1 / (2 n) ∈ (0, 1/2]`.
  set y : ℝ := 1 / (2 * n) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 / 2 := by
    rw [hy, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlog : log (n + 1 / 2) - log n = log (1 + y) := by
    rw [← log_div (by positivity) hn0.ne']
    congr 1
    rw [hy]
    field_simp
  have hly : |log (1 + y) - y| ≤ 2 * y ^ 2 := by
    have h := abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg, abs_of_pos hy0]; linarith) 1
    simp only [range_one, sum_singleton, zero_add, pow_one, Nat.cast_zero, div_one, sub_neg_eq_add,
      abs_neg, abs_of_pos hy0] at h
    have hden : y ^ 2 / (1 - y) ≤ 2 * y ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg y]
    calc |log (1 + y) - y| = |-y + log (1 + y)| := by ring_nf
      _ ≤ y ^ (1 + 1) / (1 - y) := h
      _ = y ^ 2 / (1 - y) := by norm_num
      _ ≤ 2 * y ^ 2 := hden
  have hy2 : 2 * y ^ 2 = 1 / (2 * (n : ℝ) ^ 2) := by
    rw [hy]; field_simp
  have h7 : 7 / (24 * (2 * (n : ℝ) + 1) * (2 * n + 3)) ≤ 1 / (2 * (n : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsplit : (harmonic n : ℝ) - log n - eulerMascheroniConstant - 1 / (2 * n) =
      ((harmonic n : ℝ) - log (n + 1 / 2) - eulerMascheroniConstant) + (log (1 + y) - y) := by
    rw [← hlog, hy]; ring
  rw [hsplit]
  calc |((harmonic n : ℝ) - log (n + 1 / 2) - eulerMascheroniConstant) + (log (1 + y) - y)|
      ≤ |(harmonic n : ℝ) - log (n + 1 / 2) - eulerMascheroniConstant| + |log (1 + y) - y| :=
        abs_add_le _ _
    _ ≤ 7 / (24 * (2 * (n : ℝ) + 1) * (2 * n + 3)) + 1 / (2 * (n : ℝ) ^ 2) := by
        rw [abs_of_pos h1]
        linarith
    _ ≤ 1 / (2 * (n : ℝ) ^ 2) + 1 / (2 * (n : ℝ) ^ 2) := by linarith
    _ = 1 / (n : ℝ) ^ 2 := by field_simp; ring

/-- **Partial sums of the logarithmic series.** For `0 ≤ q < 1` and every natural number
`n ≥ 1`, `|∑_{k=1}^{n-1} q ^ k / k + log (1 - q)| ≤ q ^ n / (1 - q)`. -/
theorem abs_sum_Ico_pow_div_add_log_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {n : ℕ}
    (hn : 1 ≤ n) : |∑ k ∈ Ico 1 n, q ^ k / k + log (1 - q)| ≤ q ^ n / (1 - q) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := abs_log_sub_add_sum_range_le (x := q) (by rw [abs_of_nonneg hq0]; exact hq1) m
  rw [abs_of_nonneg hq0] at h
  rw [sum_Ico_eq_sum_range]
  convert h using 4
  · simp only [Nat.add_sub_cancel]
  · push_cast; ring_nf

/-- **Geometrically weighted reciprocals of `M + m`.** For `0 ≤ q < 1`, a real number `M > 0`
and every natural number `n`,
`|∑_{m<n} q ^ m / (M + m) - 1 / ((1 - q) M)| ≤ q ^ n / ((1 - q) M) + K_q / M²`, where
`K_q = ∑_{m ≥ 0} m² q ^ m`. -/
theorem abs_sum_range_pow_div_add_sub_le {q M : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hM : 0 < M)
    (n : ℕ) :
    |∑ m ∈ range n, q ^ m / (M + m) - 1 / ((1 - q) * M)| ≤
      q ^ n / ((1 - q) * M) + sqGeomSum q / M ^ 2 := by
  have hq1' : 0 < 1 - q := by linarith
  -- `q ^ m / (M + m) = q ^ m / M - q ^ m m / (M (M + m))`.
  have hterm : ∀ m : ℕ, q ^ m / (M + m) = q ^ m / M - q ^ m * m / (M * (M + m)) := by
    intro m
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    field_simp
    ring
  have hgeom : ∑ m ∈ range n, q ^ m / M = (1 - q ^ n) / ((1 - q) * M) := by
    rw [← sum_div, geom_sum_eq (by linarith) n, div_div, ← neg_div_neg_eq]
    congr 1 <;> ring
  have hE0 : 0 ≤ ∑ m ∈ range n, q ^ m * m / (M * (M + m)) :=
    sum_nonneg fun m _ => by positivity
  have hE1 : ∑ m ∈ range n, q ^ m * m / (M * (M + m)) ≤ sqGeomSum q / M ^ 2 := by
    calc ∑ m ∈ range n, q ^ m * m / (M * (M + m))
        ≤ ∑ m ∈ range n, (m : ℝ) ^ 2 * q ^ m / M ^ 2 := by
          refine sum_le_sum fun m _ => ?_
          have hm : (0 : ℝ) ≤ m := m.cast_nonneg
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hmm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
            rcases Nat.eq_zero_or_pos m with h | h
            · subst h; simp
            · have : (1 : ℝ) ≤ m := by exact_mod_cast h
              nlinarith
          have hqm : 0 ≤ q ^ m := pow_nonneg hq0 m
          have h1 : q ^ m * m * M ^ 2 ≤ q ^ m * (m : ℝ) ^ 2 * M ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmm hqm) (sq_nonneg M)
          have h2 : q ^ m * (m : ℝ) ^ 2 * M ^ 2 ≤ (m : ℝ) ^ 2 * q ^ m * (M * (M + m)) := by
            have h3 : M ^ 2 ≤ M * (M + m) := by nlinarith
            have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hqm (sq_nonneg (m : ℝ)))
            linarith
          linarith
      _ = (∑ m ∈ range n, (m : ℝ) ^ 2 * q ^ m) / M ^ 2 := by rw [sum_div]
      _ ≤ sqGeomSum q / M ^ 2 := by
          gcongr
          exact sum_range_sq_mul_pow_le_sqGeomSum hq0 hq1 n
  simp only [hterm, sum_sub_distrib, hgeom]
  have hqn : 0 ≤ q ^ n / ((1 - q) * M) := by positivity
  have hid : (1 - q ^ n) / ((1 - q) * M) - ∑ m ∈ range n, q ^ m * m / (M * (M + m)) -
      1 / ((1 - q) * M) = -(q ^ n / ((1 - q) * M)) - ∑ m ∈ range n, q ^ m * m / (M * (M + m)) := by
    field_simp; ring
  rw [hid, abs_le]
  constructor <;> linarith

/-- **Geometrically weighted reciprocals of `M - m`.** For `0 ≤ q < 1`, a real number `M > 0` and
a natural number `n ≤ M`, `|∑_{m<n} q ^ m / (M - m) - 1 / ((1 - q) M)| ≤
q ^ n / ((1 - q) M) + 2 K_q / M²`, where `K_q = ∑_{m ≥ 0} m² q ^ m`. -/
theorem abs_sum_range_pow_div_sub_sub_le {q M : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hM : 0 < M)
    {n : ℕ} (hn : (n : ℝ) ≤ M) :
    |∑ m ∈ range n, q ^ m / (M - m) - 1 / ((1 - q) * M)| ≤
      q ^ n / ((1 - q) * M) + 2 * sqGeomSum q / M ^ 2 := by
  have hq1' : 0 < 1 - q := by linarith
  -- For `m < n ≤ M`, `M - m ≥ 1`.
  have hpos : ∀ m ∈ range n, (1 : ℝ) ≤ M - m := by
    intro m hm
    have : m + 1 ≤ n := mem_range.mp hm
    have : (m : ℝ) + 1 ≤ n := by exact_mod_cast this
    linarith
  have hterm : ∀ m ∈ range n, q ^ m / (M - m) = q ^ m / M + q ^ m * m / (M * (M - m)) := by
    intro m hm
    have h1 := hpos m hm
    field_simp
    ring
  have hgeom : ∑ m ∈ range n, q ^ m / M = (1 - q ^ n) / ((1 - q) * M) := by
    rw [← sum_div, geom_sum_eq (by linarith) n, div_div, ← neg_div_neg_eq]
    congr 1 <;> ring
  have hE0 : 0 ≤ ∑ m ∈ range n, q ^ m * m / (M * (M - m)) :=
    sum_nonneg fun m hm => by have := hpos m hm; positivity
  have hE1 : ∑ m ∈ range n, q ^ m * m / (M * (M - m)) ≤ 2 * sqGeomSum q / M ^ 2 := by
    calc ∑ m ∈ range n, q ^ m * m / (M * (M - m))
        ≤ ∑ m ∈ range n, 2 * ((m : ℝ) ^ 2 * q ^ m) / M ^ 2 := by
          refine sum_le_sum fun m hm => ?_
          have h1 := hpos m hm
          have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          -- `m M² ≤ 2 m² M (M - m)`, from `M ≤ 2 m (M - m)` when `m ≥ 1`.
          rcases Nat.eq_zero_or_pos m with h | h
          · subst h; simp
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h
          have hkey : M ≤ 2 * m * (M - m) := by nlinarith
          have hqm : 0 ≤ q ^ m := pow_nonneg hq0 m
          have : q ^ m * m * M ^ 2 ≤ 2 * (m ^ 2 * q ^ m) * (M * (M - m)) := by
            have := mul_le_mul_of_nonneg_left hkey (mul_nonneg (mul_nonneg hqm hm0) hM.le)
            nlinarith
          linarith
      _ = 2 * (∑ m ∈ range n, (m : ℝ) ^ 2 * q ^ m) / M ^ 2 := by
          rw [mul_sum, sum_div]
      _ ≤ 2 * sqGeomSum q / M ^ 2 := by
          gcongr
          exact sum_range_sq_mul_pow_le_sqGeomSum hq0 hq1 n
  rw [sum_congr rfl hterm, sum_add_distrib, hgeom]
  have hqn : 0 ≤ q ^ n / ((1 - q) * M) := by positivity
  have hid : (1 - q ^ n) / ((1 - q) * M) + ∑ m ∈ range n, q ^ m * m / (M * (M - m)) -
      1 / ((1 - q) * M) = -(q ^ n / ((1 - q) * M)) + ∑ m ∈ range n, q ^ m * m / (M * (M - m)) := by
    field_simp; ring
  rw [hid, abs_le]
  constructor <;> linarith

-- **Polynomial times geometric decay.** For `0 ≤ q < 1` and every natural number `k`,
-- `N ^ k q ^ N = O(1 / N)` as `N → ∞`.
theorem isBigO_pow_mul_pow_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    (fun N : ℕ => (N : ℝ) ^ k * q ^ N) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one (k + 1) hq0 hq1).isBigO_one (F := ℝ)
  have h2 := h.mul (isBigO_refl (fun N : ℕ => (N : ℝ)⁻¹) atTop)
  simp only [one_mul] at h2
  refine h2.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ne_atTop 0] with N hN
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  field_simp
  ring

-- **A bound by `A / N + B N ^ k q ^ N` gives `O(1 / N)`.** Let `0 ≤ q < 1`, `k` a natural number,
-- `A, B` real numbers and `f` a real sequence with `|f N| ≤ A / N + B N ^ k q ^ N` for all large
-- `N`. Then `f N = O(1 / N)` as `N → ∞`.
theorem isBigO_inv_of_abs_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) (A B : ℝ)
    {f : ℕ → ℝ} (hf : ∀ᶠ N : ℕ in atTop, |f N| ≤ A * (N : ℝ)⁻¹ + B * ((N : ℝ) ^ k * q ^ N)) :
    f =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) := by
  have hg : (fun N : ℕ => A * (N : ℝ)⁻¹ + B * ((N : ℝ) ^ k * q ^ N)) =O[atTop]
      (fun N : ℕ => (N : ℝ)⁻¹) :=
    ((isBigO_refl _ _).const_mul_left A).add ((isBigO_pow_mul_pow_inv hq0 hq1 k).const_mul_left B)
  refine (IsBigO.of_bound 1 ?_).trans hg
  filter_upwards [hf] with N hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
  exact hN.trans (le_abs_self _)

/-- **Harmonic numbers to second order, as a big-O statement.** As `N → ∞`,
`N (H_{N-1} - log N - γ + 1 / (2 N)) = O(1 / N)`, where `H_n = ∑_{k=1}^{n} 1 / k` and `γ` is the
Euler–Mascheroni constant. -/
theorem isBigO_harmonic_pred_sub_log :
    (fun N : ℕ => (N : ℝ) * ((harmonic (N - 1) : ℝ) - log N - eulerMascheroniConstant +
      1 / (2 * N))) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) := by
  refine isBigO_inv_of_abs_le (q := 0) le_rfl zero_lt_one 0 1 0 ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hH : (harmonic (N - 1) : ℝ) = harmonic N - 1 / N := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    simp [harmonic_succ]
  have h := abs_harmonic_sub_log_sub_eulerMascheroniConstant_sub_le hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hid : (N : ℝ) * ((harmonic N : ℝ) - 1 / N - log N - eulerMascheroniConstant +
      1 / (2 * N)) = N * ((harmonic N : ℝ) - log N - eulerMascheroniConstant - 1 / (2 * N)) := by
    field_simp; ring
  rw [hH, hid, abs_mul, abs_of_pos hN0]
  calc (N : ℝ) * |(harmonic N : ℝ) - log N - eulerMascheroniConstant - 1 / (2 * N)|
      ≤ N * (1 / (N : ℝ) ^ 2) := by gcongr
    _ = 1 * (N : ℝ)⁻¹ + 0 * ((N : ℝ) ^ 0 * 0 ^ N) := by
      rw [zero_mul, add_zero]
      field_simp

/-- **Geometrically weighted reciprocals of `N - j`, asymptotically.** For `0 ≤ q < 1`, as
`N → ∞`, `N ∑_{j=1}^{N-1} q ^ j / (N - j) - q / (1 - q) = O(1 / N)`. -/
theorem isBigO_sum_Ico_pow_div_sub_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (fun N : ℕ => (N : ℝ) * ∑ j ∈ Ico 1 N, q ^ j / ((N : ℝ) - j) - q / (1 - q)) =O[atTop]
      (fun N : ℕ => (N : ℝ)⁻¹) := by
  refine isBigO_inv_of_abs_le hq0 hq1 0 (2 * sqGeomSum q) (1 / (1 - q)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hq1' : 0 < 1 - q := by linarith
  have h := abs_sum_range_pow_div_sub_sub_le hq0 hq1 hN0 (n := N) le_rfl
  rw [sum_range_eq_add_Ico _ hN] at h
  simp only [pow_zero, Nat.cast_zero, sub_zero] at h
  have hid : (N : ℝ) * ∑ j ∈ Ico 1 N, q ^ j / ((N : ℝ) - j) - q / (1 - q) =
      N * (1 / N + ∑ j ∈ Ico 1 N, q ^ j / ((N : ℝ) - j) - 1 / ((1 - q) * N)) := by
    field_simp; ring
  rw [hid, abs_mul, abs_of_pos hN0]
  calc (N : ℝ) * |1 / N + ∑ j ∈ Ico 1 N, q ^ j / ((N : ℝ) - j) - 1 / ((1 - q) * N)|
      ≤ N * (q ^ N / ((1 - q) * N) + 2 * sqGeomSum q / (N : ℝ) ^ 2) := by gcongr
    _ = 2 * sqGeomSum q * (N : ℝ)⁻¹ + 1 / (1 - q) * ((N : ℝ) ^ 0 * q ^ N) := by
      field_simp; ring

/-- **Partial sums of the logarithmic series, asymptotically.** For `0 ≤ q < 1`, as `N → ∞`,
`N (∑_{j=1}^{N-1} q ^ j / j + log (1 - q)) = O(1 / N)`. -/
theorem isBigO_sum_Ico_pow_div_add_log {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (fun N : ℕ => (N : ℝ) * (∑ j ∈ Ico 1 N, q ^ j / j + log (1 - q))) =O[atTop]
      (fun N : ℕ => (N : ℝ)⁻¹) := by
  refine isBigO_inv_of_abs_le hq0 hq1 1 0 (1 / (1 - q)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := abs_sum_Ico_pow_div_add_log_le hq0 hq1 hN
  rw [abs_mul, abs_of_pos hN0]
  calc (N : ℝ) * |∑ j ∈ Ico 1 N, q ^ j / j + log (1 - q)| ≤ N * (q ^ N / (1 - q)) := by gcongr
    _ = 0 * (N : ℝ)⁻¹ + 1 / (1 - q) * ((N : ℝ) ^ 1 * q ^ N) := by ring

/-! ### Auxiliary sums

Reindexing identities and termwise bounds for the finite sums above, and explicit bounds, for
`0 < i < N` and `0 ≤ q < 1`, for the sums `∑_{j=1}^{i} q ^ (i - j) / (N - j)`,
`∑_{j=1}^{i} q ^ (i - j) / j`, `∑_{j=i+1}^{N-1} q ^ (j - i) / (N - j)`,
`∑_{j=i+1}^{N-1} q ^ (j - i) / j`, `∑_{j=i+1}^{N-1} q ^ (N - j) / (N - j)`,
`∑_{j=i+1}^{N-1} q ^ (N - j) / j`, `∑_{j=1}^{i} q ^ j / (N - j)` and `∑_{j=1}^{i} q ^ j / j`. -/

-- `q ^ N = q ^ j * q ^ (N - j)` for `j ≤ N`.
theorem pow_eq_pow_mul_pow_sub (q : ℝ) {N j : ℕ} (hjN : j ≤ N) : q ^ N = q ^ j * q ^ (N - j) := by
  rw [← pow_add, Nat.add_sub_cancel' hjN]

-- Sums over `1 ≤ j < N` bounded termwise by `1` are at most `N`.
theorem sum_Ico_le_of_le_one {N : ℕ} {f : ℕ → ℝ} (hf : ∀ j ∈ Ico 1 N, f j ≤ 1) :
    ∑ j ∈ Ico 1 N, f j ≤ N := by
  calc ∑ j ∈ Ico 1 N, f j ≤ ∑ _j ∈ Ico 1 N, (1 : ℝ) := sum_le_sum hf
    _ = ((N - 1 : ℕ) : ℝ) := by simp
    _ ≤ N := by exact_mod_cast Nat.sub_le N 1

-- `∑_{j=1}^{N-1} 1 / j = H_{N-1}`.
theorem sum_Ico_one_div_eq_harmonic (N : ℕ) : ∑ j ∈ Ico 1 N, 1 / (j : ℝ) = harmonic (N - 1) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  have : Ico 1 N = Icc 1 (N - 1) := by ext; simp; omega
  rw [this]
  simp

-- `∑_{j=1}^{N-1} f (N - j) = ∑_{j=1}^{N-1} f j`.
theorem sum_Ico_one_reflect (N : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Ico 1 N, f (N - j) = ∑ j ∈ Ico 1 N, f j := by
  have h := Finset.sum_Ico_reflect f 1 (Nat.le_succ N)
  simpa only [show N + 1 - N = 1 by omega, show N + 1 - 1 = N by omega] using h

-- `∑_{j=1}^{N-1} 1 / (N - j) = H_{N-1}`.
theorem sum_Ico_one_div_sub_eq_harmonic (N : ℕ) :
    ∑ j ∈ Ico 1 N, 1 / ((N : ℝ) - j) = harmonic (N - 1) := by
  rw [← sum_Ico_one_div_eq_harmonic, ← sum_Ico_one_reflect N (fun j => 1 / (j : ℝ))]
  refine sum_congr rfl fun j hj => ?_
  have : j ≤ N := by simp at hj; omega
  rw [Nat.cast_sub this]

-- `∑_{j=1}^{N-1} q ^ (N - j) / (N - j) = ∑_{j=1}^{N-1} q ^ j / j`.
theorem sum_Ico_pow_reflect_div_sub (q : ℝ) (N : ℕ) :
    ∑ j ∈ Ico 1 N, q ^ (N - j) / ((N : ℝ) - j) = ∑ j ∈ Ico 1 N, q ^ j / j := by
  rw [← sum_Ico_one_reflect N (fun j => q ^ j / (j : ℝ))]
  refine sum_congr rfl fun j hj => ?_
  have : j ≤ N := by simp at hj; omega
  rw [Nat.cast_sub this]

-- `∑_{j=1}^{N-1} q ^ (N - j) / j = ∑_{j=1}^{N-1} q ^ j / (N - j)`.
theorem sum_Ico_pow_reflect_div (q : ℝ) (N : ℕ) :
    ∑ j ∈ Ico 1 N, q ^ (N - j) / (j : ℝ) = ∑ j ∈ Ico 1 N, q ^ j / ((N : ℝ) - j) := by
  rw [← sum_Ico_one_reflect N (fun j => q ^ j / ((N : ℝ) - j))]
  refine sum_congr rfl fun j hj => ?_
  have : j ≤ N := by simp at hj; omega
  rw [Nat.cast_sub this, sub_sub_cancel]

-- `0 ≤ H_{N-1} ≤ N`, `0 ≤ B ≤ N` and `0 ≤ C ≤ N` for `0 ≤ q ≤ 1`.
theorem harmonic_pred_le (N : ℕ) : (harmonic (N - 1) : ℝ) ≤ N := by
  rw [← sum_Ico_one_div_eq_harmonic]
  refine sum_Ico_le_of_le_one fun j hj => ?_
  have : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
  rw [div_le_one (by linarith)]; exact this

theorem harmonic_pred_nonneg (N : ℕ) : (0 : ℝ) ≤ harmonic (N - 1) := by
  rw [← sum_Ico_one_div_eq_harmonic]
  exact sum_nonneg fun j _ => by positivity

theorem sum_Ico_pow_div_sub_nonneg {q : ℝ} (hq0 : 0 ≤ q) (N : ℕ) :
    0 ≤ ∑ j ∈ Ico 1 N, q ^ j / ((N : ℝ) - j) := by
  refine sum_nonneg fun j hj => ?_
  have : (j : ℝ) < N := by exact_mod_cast (mem_Ico.mp hj).2
  have : 0 < (N : ℝ) - j := by linarith
  positivity

theorem sum_Ico_pow_div_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N : ℕ) :
    ∑ j ∈ Ico 1 N, q ^ j / ((N : ℝ) - j) ≤ N := by
  refine sum_Ico_le_of_le_one fun j hj => ?_
  have h1 : j + 1 ≤ N := (mem_Ico.mp hj).2
  have h2 : (j : ℝ) + 1 ≤ N := by exact_mod_cast h1
  rw [div_le_one (by linarith)]
  calc q ^ j ≤ 1 := pow_le_one₀ hq0 hq1
    _ ≤ (N : ℝ) - j := by linarith

theorem sum_Ico_pow_div_nonneg {q : ℝ} (hq0 : 0 ≤ q) (N : ℕ) : 0 ≤ ∑ j ∈ Ico 1 N, q ^ j / (j : ℝ) :=
  sum_nonneg fun j _ => by positivity

theorem sum_Ico_pow_div_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N : ℕ) :
    ∑ j ∈ Ico 1 N, q ^ j / (j : ℝ) ≤ N := by
  refine sum_Ico_le_of_le_one fun j hj => ?_
  have : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
  rw [div_le_one (by linarith)]
  calc q ^ j ≤ 1 := pow_le_one₀ hq0 hq1
    _ ≤ j := this

-- `N q ^ N X / (1 - q ^ N) = O(1 / N)` when `|X N| ≤ c N`.
theorem isBigO_mul_mul_pow_div_one_sub_pow {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {X : ℕ → ℝ}
    (hX : ∀ᶠ N : ℕ in atTop, |X N| ≤ c * N) :
    (fun N : ℕ => (N : ℝ) * X N * q ^ N / (1 - q ^ N)) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) := by
  refine Real.isBigO_inv_of_abs_le hq0 hq1 2 0 (c / (1 - q)) ?_
  filter_upwards [hX, eventually_ge_atTop 1] with N hXN hN
  have hq1' : 0 < 1 - q := by linarith
  have hqN : q ^ N ≤ q := by
    calc q ^ N ≤ q ^ 1 := pow_le_pow_of_le_one hq0 hq1.le hN
      _ = q := pow_one q
  have hqN' : 1 - q ≤ 1 - q ^ N := by linarith
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hqN0 : 0 ≤ q ^ N := pow_nonneg hq0 N
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hN0, abs_of_nonneg hqN0,
    abs_of_pos (by linarith : (0 : ℝ) < 1 - q ^ N), zero_mul, zero_add]
  have hc : 0 ≤ c * N := (abs_nonneg _).trans hXN
  calc (N : ℝ) * |X N| * q ^ N / (1 - q ^ N) ≤ N * (c * N) * q ^ N / (1 - q) := by
        gcongr
    _ = c / (1 - q) * ((N : ℝ) ^ 2 * q ^ N) := by ring

-- `N q ^ N H_{N-1} = O(1 / N)`.
theorem isBigO_pow_mul_harmonic {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (fun N : ℕ => (N : ℝ) * q ^ N * harmonic (N - 1)) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) := by
  refine Real.isBigO_inv_of_abs_le hq0 hq1 2 0 1 ?_
  filter_upwards with N
  have hH := harmonic_pred_le N
  have hH0 := harmonic_pred_nonneg N
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hqN0 : 0 ≤ q ^ N := pow_nonneg hq0 N
  rw [abs_of_nonneg (by positivity)]
  calc (N : ℝ) * q ^ N * harmonic (N - 1) ≤ N * q ^ N * N := by gcongr
    _ = 0 * (N : ℝ)⁻¹ + 1 * ((N : ℝ) ^ 2 * q ^ N) := by ring

-- `∑_{j=1}^{i} 1 / (N - j) = H_{N-1} - H_{N-1-i}` for `i < N`.
theorem sum_Ico_succ_one_div_sub_eq {N i : ℕ} (hi : i < N) :
    ∑ j ∈ Ico 1 (i + 1), 1 / ((N : ℝ) - j) = harmonic (N - 1) - harmonic (N - 1 - i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_Ico_succ_top (by omega), ih (by omega)]
    have h1 : N - 1 - i = (N - 1 - (i + 1)) + 1 := by omega
    rw [h1, harmonic_succ]
    push_cast
    have h2 : ((N - 1 - (i + 1) : ℕ) : ℝ) + 1 = (N : ℝ) - (i + 1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [h2]
    ring

-- `∑_{j=1}^{i} g (i - j) = ∑_{k<i} g k`.
theorem sum_Ico_reflect_sub (i : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Ico 1 (i + 1), g (i - j) = ∑ k ∈ range i, g k := by
  have h := Finset.sum_Ico_reflect g 1 (le_refl (i + 1))
  rw [show i + 1 - (i + 1) = 0 by omega, show i + 1 - 1 = i by omega, Nat.Ico_zero_eq_range] at h
  exact h

-- `∑_{j=i+1}^{N-1} g (j - i) = ∑_{k=1}^{N-i-1} g k`.
theorem sum_Ico_shift {i N : ℕ} (hi : i ≤ N) (g : ℕ → ℝ) :
    ∑ j ∈ Ico (i + 1) N, g (j - i) = ∑ k ∈ Ico 1 (N - i), g k := by
  have h := Finset.sum_Ico_add' (fun x => g (x - i)) 1 (N - i) i
  simp only [Nat.add_sub_cancel] at h
  rw [h, show 1 + i = i + 1 by omega, Nat.sub_add_cancel hi]

-- `∑_{j=i+1}^{N-1} g (N - j) = ∑_{k=1}^{N-i-1} g k`.
theorem sum_Ico_reflect_top {i N : ℕ} (hi : i ≤ N) (g : ℕ → ℝ) :
    ∑ j ∈ Ico (i + 1) N, g (N - j) = ∑ k ∈ Ico 1 (N - i), g k := by
  have h := Finset.sum_Ico_reflect g (i + 1) (Nat.le_succ N)
  rw [show N + 1 - N = 1 by omega, show N + 1 - (i + 1) = N - i by omega] at h
  exact h

-- A sum over `s ⊆ [1, N)` of terms at most `c ≥ 0` is at most `c N`.
theorem sum_le_of_subset_Ico {s : Finset ℕ} {N : ℕ} (hs : s ⊆ Ico 1 N) {f : ℕ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hfc : ∀ j ∈ s, f j ≤ c) : ∑ j ∈ s, f j ≤ c * N := by
  calc ∑ j ∈ s, f j ≤ ∑ _j ∈ s, c := sum_le_sum hfc
    _ = s.card * c := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Ico 1 N).card * c := by
        gcongr
    _ ≤ c * N := by
        rw [Nat.card_Ico, mul_comm]
        gcongr
        exact_mod_cast Nat.sub_le N 1

-- `q ^ (m c) ≤ (q ^ c) ^ m`.
theorem pow_mul_eq_pow_pow (q : ℝ) (m c : ℕ) : q ^ (m * c) = (q ^ c) ^ m := by
  rw [← pow_mul, mul_comm]

-- `|x - y| ≤ e` for `x, y ∈ [0, e]`.
theorem abs_sub_le_of_mem {x y e : ℝ} (hx0 : 0 ≤ x) (hxe : x ≤ e) (hy0 : 0 ≤ y) (hye : y ≤ e) :
    |x - y| ≤ e := by
  rw [abs_le]; constructor <;> linarith

-- `|x y| ≤ c d` for `|x| ≤ c`, `|y| ≤ d`.
theorem abs_mul_le_of_le {x y c d : ℝ} (hx : |x| ≤ c) (hy : |y| ≤ d) : |x * y| ≤ c * d := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

-- Bounds on the geometric sums near `i` and near `N`, for `0 < i < N` and `0 ≤ q < 1`
-- (`K = sqGeomSum q`).
theorem abs_sum_low_pow_div_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {N i : ℕ} (hiN : i < N) :
    |∑ j ∈ Ico 1 (i + 1), q ^ (i - j) / ((N : ℝ) - j) - 1 / ((1 - q) * ((N : ℝ) - i))| ≤
      q ^ i / ((1 - q) * ((N : ℝ) - i)) + Real.sqGeomSum q / ((N : ℝ) - i) ^ 2 := by
  have hM : (0 : ℝ) < (N : ℝ) - i := by
    have : (i : ℝ) < N := by exact_mod_cast hiN
    linarith
  have hre : ∑ j ∈ Ico 1 (i + 1), q ^ (i - j) / ((N : ℝ) - j) =
      ∑ k ∈ range i, q ^ k / (((N : ℝ) - i) + k) := by
    rw [← sum_Ico_reflect_sub i (fun k => q ^ k / (((N : ℝ) - i) + k))]
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≤ i := by simp at hj; omega
    simp only [Nat.cast_sub hji]
    ring_nf
  rw [hre]
  exact Real.abs_sum_range_pow_div_add_sub_le hq0 hq1 hM i

theorem abs_sum_low_pow_div_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {i : ℕ} (hi : 0 < i) :
    |∑ j ∈ Ico 1 (i + 1), q ^ (i - j) / (j : ℝ) - 1 / ((1 - q) * (i : ℝ))| ≤
      q ^ i / ((1 - q) * (i : ℝ)) + 2 * Real.sqGeomSum q / (i : ℝ) ^ 2 := by
  have hM : (0 : ℝ) < i := by exact_mod_cast hi
  have hre : ∑ j ∈ Ico 1 (i + 1), q ^ (i - j) / (j : ℝ) =
      ∑ k ∈ range i, q ^ k / ((i : ℝ) - k) := by
    rw [← sum_Ico_reflect_sub i (fun k => q ^ k / ((i : ℝ) - k))]
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≤ i := by simp at hj; omega
    simp only [Nat.cast_sub hji, sub_sub_cancel]
  rw [hre]
  exact Real.abs_sum_range_pow_div_sub_sub_le hq0 hq1 hM le_rfl

theorem abs_sum_high_pow_div_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {N i : ℕ} (hiN : i < N) :
    |∑ j ∈ Ico (i + 1) N, q ^ (j - i) / ((N : ℝ) - j) - q / ((1 - q) * ((N : ℝ) - i))| ≤
      q ^ (N - i) / ((1 - q) * ((N : ℝ) - i)) + 2 * Real.sqGeomSum q / ((N : ℝ) - i) ^ 2 := by
  have hq1' : 0 < 1 - q := by linarith
  have hM : (0 : ℝ) < (N : ℝ) - i := by
    have : (i : ℝ) < N := by exact_mod_cast hiN
    linarith
  have hre : ∑ j ∈ Ico (i + 1) N, q ^ (j - i) / ((N : ℝ) - j) =
      ∑ k ∈ range (N - i), q ^ k / (((N : ℝ) - i) - k) - 1 / ((N : ℝ) - i) := by
    rw [sum_range_eq_add_Ico _ (by omega),
      ← sum_Ico_shift hiN.le (fun k => q ^ k / (((N : ℝ) - i) - k))]
    simp only [pow_zero, Nat.cast_zero, sub_zero, add_sub_cancel_left]
    refine sum_congr rfl fun j hj => ?_
    have hij : i ≤ j := by simp at hj; omega
    simp only [Nat.cast_sub hij]
    ring_nf
  have hNi : (((N - i : ℕ) : ℝ)) = (N : ℝ) - i := Nat.cast_sub hiN.le
  rw [hre]
  have h := Real.abs_sum_range_pow_div_sub_sub_le hq0 hq1 hM (n := N - i) (by rw [hNi])
  have hid : ∑ k ∈ range (N - i), q ^ k / (((N : ℝ) - i) - k) - 1 / ((N : ℝ) - i) -
      q / ((1 - q) * ((N : ℝ) - i)) =
      ∑ k ∈ range (N - i), q ^ k / (((N : ℝ) - i) - k) - 1 / ((1 - q) * ((N : ℝ) - i)) := by
    field_simp; ring
  rw [hid]
  exact h

theorem abs_sum_high_pow_div_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {N i : ℕ} (hi : 0 < i)
    (hiN : i < N) :
    |∑ j ∈ Ico (i + 1) N, q ^ (j - i) / (j : ℝ) - q / ((1 - q) * (i : ℝ))| ≤
      q ^ (N - i) / ((1 - q) * (i : ℝ)) + Real.sqGeomSum q / (i : ℝ) ^ 2 := by
  have hq1' : 0 < 1 - q := by linarith
  have hM : (0 : ℝ) < i := by exact_mod_cast hi
  have hre : ∑ j ∈ Ico (i + 1) N, q ^ (j - i) / (j : ℝ) =
      ∑ k ∈ range (N - i), q ^ k / ((i : ℝ) + k) - 1 / (i : ℝ) := by
    rw [sum_range_eq_add_Ico _ (by omega),
      ← sum_Ico_shift hiN.le (fun k => q ^ k / ((i : ℝ) + k))]
    simp only [pow_zero, Nat.cast_zero, add_zero, add_sub_cancel_left]
    refine sum_congr rfl fun j hj => ?_
    have hij : i ≤ j := by simp at hj; omega
    simp only [Nat.cast_sub hij, add_sub_cancel]
  rw [hre]
  have h := Real.abs_sum_range_pow_div_add_sub_le hq0 hq1 hM (N - i)
  have hid : ∑ k ∈ range (N - i), q ^ k / ((i : ℝ) + k) - 1 / (i : ℝ) -
      q / ((1 - q) * (i : ℝ)) =
      ∑ k ∈ range (N - i), q ^ k / ((i : ℝ) + k) - 1 / ((1 - q) * (i : ℝ)) := by
    field_simp; ring
  rw [hid]
  exact h

theorem abs_sum_high_pow_top_div_sub_add_log_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {N i : ℕ}
    (hiN : i < N) :
    |∑ j ∈ Ico (i + 1) N, q ^ (N - j) / ((N : ℝ) - j) + log (1 - q)| ≤ q ^ (N - i) / (1 - q) := by
  have hre : ∑ j ∈ Ico (i + 1) N, q ^ (N - j) / ((N : ℝ) - j) =
      ∑ k ∈ Ico 1 (N - i), q ^ k / (k : ℝ) := by
    rw [← sum_Ico_reflect_top hiN.le (fun k => q ^ k / (k : ℝ))]
    refine sum_congr rfl fun j hj => ?_
    have hjN : j ≤ N := by simp at hj; omega
    simp only [Nat.cast_sub hjN]
  rw [hre]
  exact Real.abs_sum_Ico_pow_div_add_log_le hq0 hq1 (by omega)

theorem abs_sum_high_pow_top_div_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {N i : ℕ} (hiN : i < N) :
    |∑ j ∈ Ico (i + 1) N, q ^ (N - j) / (j : ℝ) - q / ((1 - q) * (N : ℝ))| ≤
      q ^ (N - i) / ((1 - q) * (N : ℝ)) + 2 * Real.sqGeomSum q / (N : ℝ) ^ 2 := by
  have hq1' : 0 < 1 - q := by linarith
  have hM : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hre : ∑ j ∈ Ico (i + 1) N, q ^ (N - j) / (j : ℝ) =
      ∑ k ∈ range (N - i), q ^ k / ((N : ℝ) - k) - 1 / (N : ℝ) := by
    rw [sum_range_eq_add_Ico _ (by omega),
      ← sum_Ico_reflect_top hiN.le (fun k => q ^ k / ((N : ℝ) - k))]
    simp only [pow_zero, Nat.cast_zero, sub_zero, add_sub_cancel_left]
    refine sum_congr rfl fun j hj => ?_
    have hjN : j ≤ N := by simp at hj; omega
    simp only [Nat.cast_sub hjN, sub_sub_cancel]
  rw [hre]
  have h := Real.abs_sum_range_pow_div_sub_sub_le hq0 hq1 hM (n := N - i)
    (by rw [Nat.cast_sub hiN.le]; linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])
  have hid : ∑ k ∈ range (N - i), q ^ k / ((N : ℝ) - k) - 1 / (N : ℝ) -
      q / ((1 - q) * (N : ℝ)) =
      ∑ k ∈ range (N - i), q ^ k / ((N : ℝ) - k) - 1 / ((1 - q) * (N : ℝ)) := by
    field_simp; ring
  rw [hid]
  exact h

theorem abs_sum_low_pow_self_div_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {N i : ℕ}
    (hiN : i < N) :
    |∑ j ∈ Ico 1 (i + 1), q ^ j / ((N : ℝ) - j) - q / ((1 - q) * (N : ℝ))| ≤
      q ^ (i + 1) / ((1 - q) * (N : ℝ)) + 2 * Real.sqGeomSum q / (N : ℝ) ^ 2 := by
  have hq1' : 0 < 1 - q := by linarith
  have hM : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hre : ∑ j ∈ Ico 1 (i + 1), q ^ j / ((N : ℝ) - j) =
      ∑ k ∈ range (i + 1), q ^ k / ((N : ℝ) - k) - 1 / (N : ℝ) := by
    rw [sum_range_eq_add_Ico _ (by omega)]
    simp
  rw [hre]
  have h := Real.abs_sum_range_pow_div_sub_sub_le hq0 hq1 hM (n := i + 1)
    (by exact_mod_cast hiN)
  have hid : ∑ k ∈ range (i + 1), q ^ k / ((N : ℝ) - k) - 1 / (N : ℝ) -
      q / ((1 - q) * (N : ℝ)) =
      ∑ k ∈ range (i + 1), q ^ k / ((N : ℝ) - k) - 1 / ((1 - q) * (N : ℝ)) := by
    field_simp; ring
  rw [hid]
  exact h

theorem abs_sum_low_pow_self_div_add_log_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (i : ℕ) :
    |∑ j ∈ Ico 1 (i + 1), q ^ j / (j : ℝ) + log (1 - q)| ≤ q ^ (i + 1) / (1 - q) :=
  Real.abs_sum_Ico_pow_div_add_log_le hq0 hq1 (by omega)

end Real
