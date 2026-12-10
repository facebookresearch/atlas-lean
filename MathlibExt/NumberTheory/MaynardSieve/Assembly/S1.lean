/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Assembly.Weights
import MathlibExt.NumberTheory.MaynardSieve.Assembly.Analytic
import MathlibExt.NumberTheory.MaynardSieve.ParametersGrowth
import Mathlib.Tactic

/-!
# The first sieve sum in Maynard's Proposition 4.1

With the weights of `MathlibExt.NumberTheory.MaynardSieve.Assembly.Weights`,
`S₁ = ∑_{N ≤ n < 2N} w_N(n)` satisfies `S₁ / B_N → I_k(F)`: the main term is
`(N / W) Q₁` with `Q₁ / (φ(W) L / W)^k → I_k(F)` (`tendsto_sieveQ₁_div`), and the error
`(∑_d |λ_d|)²` is `O((log N)^a N^{θ - 2δ})`, which is `o(B_N)`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413 (numbering
of arXiv:1311.4600v3), Lemma 5.1 and Lemma 6.2.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology MathlibExt.NumberTheory.GPYMaynard MathlibExt.NumberTheory.MaynardSieve
open MetaMathlibExt.NumberTheory.PrimeCounting

private theorem err_aux {s K ℓ R KB B N : ℝ} {a b : ℕ} (hs0 : 0 ≤ s) (hK0 : 0 ≤ K)
    (hs : s ≤ K * (ℓ ^ a * R)) (hB : 0 < B) (hinv : 1 / B ≤ KB * (ℓ ^ b / N))
    (hR0 : 0 ≤ R) (hℓ : 0 ≤ ℓ) :
    s * s / B ≤ K ^ 2 * KB * (ℓ ^ a * ℓ ^ a * ℓ ^ b * (R * R) / N) := by
  have hKB : 0 ≤ KB * (ℓ ^ b / N) := (one_div_pos.mpr hB).le.trans hinv
  calc s * s / B = s * s * (1 / B) := by ring
    _ ≤ (K * (ℓ ^ a * R)) * (K * (ℓ ^ a * R)) * (KB * (ℓ ^ b / N)) := by
        gcongr
    _ = K ^ 2 * KB * (ℓ ^ a * ℓ ^ a * ℓ ^ b * (R * R) / N) := by ring

/-- **The first sieve sum (Maynard's Proposition 4.1, `S₁`).** Let `F` be a smooth Maynard
profile, `0 < θ/2 - δ < 1/2`, `h : Fin k → ℕ` injective with `hᵢ ≤ h₀`, and `v₀ N` arbitrary.
With `w_N(n) = 1[n ≡ v₀ (W_N)] (∑_{dᵢ ∣ n + hᵢ} λ_d)²` for Maynard's coefficients
`λ = sieveCoeff k F θ δ h₀ N` at level `M_N = sieveLevel θ δ N` and `W_N = (sieveD h₀ N)#`,
`(∑_{N ≤ n < 2N} w_N(n)) / B_N → I_k(F)` with `B_N = sieveNorm k θ δ h₀ N`.

Source: J. Maynard, *Small gaps between primes*, arXiv:1311.4600v3, Proposition 4.1 (first
asymptotic), via Lemmas 5.1 and 6.2. -/
theorem tendsto_sum_sieveWeight_div_sieveNorm {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : IsSmoothMaynardProfile k F) {θ δ : ℝ} (hα : 0 < θ / 2 - δ) (hα1 : θ / 2 - δ < 1 / 2)
    {h : Fin k → ℕ} (hinj : Function.Injective h) {h₀ : ℕ} (hh : ∀ i, h i ≤ h₀)
    (v₀ : ℕ → ℕ) :
    Tendsto (fun N => (∑ n ∈ Ico N (2 * N), sieveWeight (sieveLevel θ δ N)
        (primorial (sieveD h₀ N)) (v₀ N) h (sieveCoeff k F θ δ h₀ N) n) /
          sieveNorm k θ δ h₀ N) atTop (𝓝 (maynardI k F)) := by
  obtain ⟨K, hK0, hK⟩ := exists_sum_abs_sieveCoeff_le hF hα (by linarith) h₀
  obtain ⟨KB, hKB0, hKB⟩ := exists_one_div_sieveNorm_le k hα h₀
  refine tendsto_div_of_abs_sub_le
    (g := fun N => ((N : ℝ) / primorial (sieveD h₀ N)) *
      sieveQ₁ k (sieveLevel θ δ N) (sieveCoeff k F θ δ h₀ N))
    (e := fun N => ∑ d ∈ sieveBox k (sieveLevel θ δ N), ∑ e ∈ sieveBox k (sieveLevel θ δ N),
      |sieveCoeff k F θ δ h₀ N d| * |sieveCoeff k F θ δ h₀ N e|) ?_ ?_ ?_ ?_
  · filter_upwards with N
    exact abs_sum_sieveWeight_sub_le (primorial_pos _).ne' hinj
      (fun i => (hh i).trans (le_sieveD h₀ N)) (fun p hp hpD => hp.dvd_primorial_iff.mpr hpD)
      (isSieveSupported_sieveCoeff k F θ δ h₀ N) N
  · have hE := tendsto_sieve_error_ratio h₀ hα 0
    simp only [pow_zero, mul_one] at hE
    have := tendsto_sieveQ₁_div hF (W := fun N => primorial (sieveD h₀ N)) (D := sieveD h₀)
      (L := sieveL θ δ) (fun N => primorial_pos _)
      (fun N p hp hpD => hp.dvd_primorial_iff.mpr hpD) (tendsto_sieveD h₀) (sieveL_pos hα) hE
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNW : (N : ℝ) / primorial (sieveD h₀ N) ≠ 0 := by
      have : (0 : ℝ) < N := by exact_mod_cast hN
      have : (0 : ℝ) < primorial (sieveD h₀ N) := by exact_mod_cast primorial_pos _
      positivity
    simp only [sieveNorm]
    rw [mul_div_mul_left _ _ hNW]
    rfl
  · refine tendsto_zero_of_abs_le_log_pow_mul_rpow_div (C := K ^ 2 * KB)
      (a := (98 + 2 * k) + (98 + 2 * k) + (2 * k + 2)) (β := θ - 2 * δ) (by linarith) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hB := sieveNorm_pos k hα h₀ hN
    have hs0 : 0 ≤ ∑ d ∈ sieveBox k (sieveLevel θ δ N), |sieveCoeff k F θ δ h₀ N d| :=
      sum_nonneg fun _ _ => abs_nonneg _
    have hX : (0 : ℝ) < N + 3 := by positivity
    have hRR : ((N : ℝ) + 3) ^ (θ / 2 - δ) * ((N : ℝ) + 3) ^ (θ / 2 - δ) =
        ((N : ℝ) + 3) ^ (θ - 2 * δ) := by
      rw [← Real.rpow_add hX]; ring_nf
    have hℓ : 0 ≤ Real.log ((N : ℝ) + 3) := (zero_le_one).trans (one_le_log_add_three N)
    rw [← Finset.sum_mul_sum, pow_add, pow_add, ← hRR]
    have := err_aux hs0 hK0 (hK N) hB (hKB N hN) (by positivity) hℓ
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hs0 hs0) hB.le)]
    exact this
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact sieveNorm_pos k hα h₀ hN

end MathlibExt.NumberTheory.MaynardSieve
