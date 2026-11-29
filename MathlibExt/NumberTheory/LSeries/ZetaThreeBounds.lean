/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Rational bounds on `ζ(3)`

For every `N`, with `S_N = ∑_{n=1}^N 1/n³`,
`S_N + 1/(2(N + 1)²) < ζ(3) < S_N + 1/(2(N + 1/2)²)` (`riemannZeta_three_re_mem_Ioo`), and hence
`1.2020 < ζ(3) < 1.2021` (`riemannZeta_three_re_mem_Ioo_decimal`). Here `ζ(3)` is the real number
`(riemannZeta 3).re`; `riemannZeta 3` is real (`riemannZeta_three_eq_ofReal_re`).

## Proof

`1/(2n²) - 1/(2(n + 1)²) < 1/n³ < 1/(2(n - 1/2)²) - 1/(2(n + 1/2)²)` for `n ≥ 1`, so
`S_N + 1/(2(N + 1)²)` increases strictly and `S_N + 1/(2(N + 1/2)²)` decreases strictly; both tend
to `ζ(3) = ∑_{n ≥ 1} 1/n³` (`zeta_nat_eq_tsum_of_gt_one`).
-/

@[expose] public section

open Filter Topology

namespace ZetaThreeBounds

-- `∑_{n ≥ 1} 1/n³` as a series over `ℕ`.
private theorem hasSum : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3) (riemannZeta 3).re ∧
    riemannZeta 3 = ((riemannZeta 3).re : ℂ) := by
  have hz := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
  push_cast at hz
  have hsum : Summable fun n : ℕ => 1 / (n : ℝ) ^ 3 := Real.summable_one_div_nat_pow.2 (by norm_num)
  have hr : riemannZeta 3 = ((∑' n : ℕ, 1 / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
    rw [hz, Complex.ofReal_tsum]
    push_cast
    rfl
  rw [hr, Complex.ofReal_re]
  refine ⟨?_, rfl⟩
  rw [hsum.tsum_eq_zero_add]
  simpa using ((summable_nat_add_iff 1).2 hsum).hasSum

-- `S_N = ∑_{n < N} 1/(n + 1)³`.
private noncomputable def S (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 3

private theorem tendsto_S : Tendsto S atTop (𝓝 (riemannZeta 3).re) := hasSum.1.tendsto_sum_nat

private theorem tendsto_tail (c : ℝ) (hc : 0 < c) :
    Tendsto (fun N : ℕ => 1 / (2 * ((N : ℝ) + c) ^ 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => 2 * ((N : ℝ) + c) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 2 * c by positivity))
    nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  exact h.const_div_atTop 1

end ZetaThreeBounds

open ZetaThreeBounds

/-- `ζ(3)` is real: `riemannZeta 3 = (riemannZeta 3).re`. -/
theorem riemannZeta_three_eq_ofReal_re : riemannZeta 3 = ((riemannZeta 3).re : ℂ) := hasSum.2

/-- **Rational bounds on `ζ(3)`.** For every natural number `N`, with `ζ(3) = ∑_{n ≥ 1} 1/n³`,
$$\sum_{n=1}^N \frac{1}{n^3} + \frac{1}{2(N + 1)^2} < \zeta(3) <
  \sum_{n=1}^N \frac{1}{n^3} + \frac{1}{2(N + \frac12)^2}.$$ -/
theorem riemannZeta_three_re_mem_Ioo (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 3 + 1 / (2 * ((N : ℝ) + 1) ^ 2) <
        (riemannZeta 3).re ∧
      (riemannZeta 3).re <
        ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 3 + 1 / (2 * ((N : ℝ) + 1 / 2) ^ 2) := by
  have hmono : StrictMono fun N : ℕ => S N + 1 / (2 * ((N : ℝ) + 1) ^ 2) :=
    strictMono_nat_of_lt_succ fun N => by
      simp only [S, Finset.sum_range_succ]
      push_cast
      have hN : (0 : ℝ) ≤ N := N.cast_nonneg
      rw [← sub_pos]
      have : 1 / ((N : ℝ) + 1) ^ 3 + 1 / (2 * ((N : ℝ) + 1 + 1) ^ 2) -
          1 / (2 * ((N : ℝ) + 1) ^ 2) =
          (3 * N + 5) / (2 * ((N : ℝ) + 1) ^ 3 * ((N : ℝ) + 2) ^ 2) := by
        field_simp; ring
      linarith [this, (by positivity : (0 : ℝ) < (3 * N + 5) /
        (2 * ((N : ℝ) + 1) ^ 3 * ((N : ℝ) + 2) ^ 2))]
  have hanti : StrictAnti fun N : ℕ => S N + 1 / (2 * ((N : ℝ) + 1 / 2) ^ 2) :=
    strictAnti_nat_of_succ_lt fun N => by
      simp only [S, Finset.sum_range_succ]
      push_cast
      have hN : (0 : ℝ) ≤ N := N.cast_nonneg
      rw [← sub_pos]
      have : 1 / (2 * ((N : ℝ) + 1 / 2) ^ 2) - (1 / ((N : ℝ) + 1) ^ 3 +
          1 / (2 * ((N : ℝ) + 1 + 1 / 2) ^ 2)) =
          (8 * ((N : ℝ) + 1) ^ 2 - 1) /
            (((N : ℝ) + 1) ^ 3 * (2 * N + 1) ^ 2 * (2 * N + 3) ^ 2) := by
        field_simp; ring
      have hpos : (0 : ℝ) < (8 * ((N : ℝ) + 1) ^ 2 - 1) /
          (((N : ℝ) + 1) ^ 3 * (2 * N + 1) ^ 2 * (2 * N + 3) ^ 2) :=
        div_pos (by nlinarith) (by positivity)
      linarith
  have hl := (tendsto_S.add (tendsto_tail 1 one_pos))
  have hu := (tendsto_S.add (tendsto_tail (1 / 2) (by norm_num)))
  rw [add_zero] at hl hu
  refine ⟨?_, ?_⟩
  · exact (hmono (Nat.lt_succ_self N)).trans_le (hmono.monotone.ge_of_tendsto hl (N + 1))
  · exact (hanti.antitone.le_of_tendsto hu (N + 1)).trans_lt (hanti (Nat.lt_succ_self N))

/-- **`ζ(3)` to four decimals.** `1.2020 < ζ(3) < 1.2021`. -/
theorem riemannZeta_three_re_mem_Ioo_decimal :
    1.2020 < (riemannZeta 3).re ∧ (riemannZeta 3).re < 1.2021 := by
  obtain ⟨h1, h2⟩ := riemannZeta_three_re_mem_Ioo 20
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2 ⊢
  exact ⟨by linarith, by linarith⟩
