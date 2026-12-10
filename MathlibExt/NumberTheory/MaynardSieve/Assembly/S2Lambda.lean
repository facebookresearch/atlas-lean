/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Assembly.Weights
public import MathlibExt.NumberTheory.PrimeGapBoundsHypothesesDefs
import MathlibExt.NumberTheory.MaynardSieve.Assembly.Analytic
import MathlibExt.NumberTheory.MaynardSieve.AssemblyS2.Assembly
import MathlibExt.NumberTheory.MaynardSieve.LevelError.ErrorTerm
import MathlibExt.NumberTheory.MaynardSieve.ParametersGrowth
import MathlibExt.NumberTheory.MaynardSieve.PrimeSums.DyadicPrimeNumberTheorem
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# The second sieve sum with von Mangoldt weights

With the weights of `MathlibExt.NumberTheory.MaynardSieve.Assembly.Weights`, for each shift
index `m` the sum `∑_{N ≤ n < 2N} w_N(n) Λ(n + h_m)` is asymptotic to
`(θ/2 - δ) J_k^{(m)}(F) B_N log N`, assuming the Elliott–Halberstam estimate at level `θ - δ`.
The main term is `(T_m / φ(W)) Q₂` with `T_m = ∑_{N ≤ n < 2N} Λ(n + h_m) ∼ N` and
`Q₂ / (φ(W) L / W)^{k+1} → J_k^{(m)}(F)` (`tendsto_sieveQ₂_div`); the discrepancy part of the
error is controlled by the level of distribution and the rest by `(∑_d |λ_d|)²`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413 (numbering
of arXiv:1311.4600v3), Lemma 5.2 and Lemma 6.3.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology MathlibExt.NumberTheory.GPYMaynard MathlibExt.NumberTheory.MaynardSieve
open MetaMathlibExt.NumberTheory.PrimeCounting
  WantedExt.NumberTheory.Polymath8b

private theorem sum_sum_mul_add_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (X : ι → ι → ℝ)
    (c : ℝ) :
    ∑ d ∈ s, ∑ e ∈ s, f d * f e * (X d e + c) =
      ∑ d ∈ s, ∑ e ∈ s, f d * f e * X d e + c * (∑ d ∈ s, f d) * (∑ d ∈ s, f d) := by
  rw [mul_assoc c, Finset.sum_mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by ring

private theorem final_aux {E1 B0 S CE N l KB ℓ B KB0 Ks R Kl : ℝ} {a₁ as b : ℕ}
    (hN : 0 < N) (hl : 1 ≤ l) (hB : 0 < B) (hE10 : 0 ≤ E1)
    (hE1 : E1 ≤ (Kl * ℓ ^ a₁) ^ 2 * (CE * N / l ^ (a₁ + a₁ + b)))
    (hB00 : 0 ≤ B0) (hB0 : B0 ≤ KB0 * ℓ ^ 3) (hS0 : 0 ≤ S) (hS : S ≤ Ks * (ℓ ^ as * R))
    (hinv : 1 / B ≤ KB * (ℓ ^ b / N)) :
    (E1 + B0 * S * S) / (B * l) ≤
      Kl ^ 2 * CE * KB * ℓ ^ (a₁ + a₁ + b) / l ^ (a₁ + a₁ + b + 1) +
        KB0 * Ks ^ 2 * KB * (ℓ ^ (3 + as + as + b) * (R * R) / N) := by
  have hl0 : 0 < l := by linarith
  have hiB : 0 ≤ 1 / B := (one_div_pos.mpr hB).le
  have hKB : 0 ≤ KB * (ℓ ^ b / N) := hiB.trans hinv
  have hX : 0 ≤ (Kl * ℓ ^ a₁) ^ 2 * (CE * N / l ^ (a₁ + a₁ + b)) := hE10.trans hE1
  have hsplit : (E1 + B0 * S * S) / (B * l) = (E1 * (1 / B) + B0 * S * S * (1 / B)) / l := by
    field_simp
  rw [hsplit, add_div]
  gcongr ?_ + ?_
  · calc E1 * (1 / B) / l ≤ (Kl * ℓ ^ a₁) ^ 2 * (CE * N / l ^ (a₁ + a₁ + b)) *
          (KB * (ℓ ^ b / N)) / l := by gcongr
      _ = Kl ^ 2 * CE * KB * ℓ ^ (a₁ + a₁ + b) / l ^ (a₁ + a₁ + b + 1) := by
          field_simp
          ring
  · have hSS : 0 ≤ B0 * S * S * (1 / B) := by positivity
    have h1 : 0 ≤ KB0 * ℓ ^ 3 := hB00.trans hB0
    have h2 : 0 ≤ Ks * (ℓ ^ as * R) := hS0.trans hS
    have h3 := mul_nonneg h1 h2
    have h4 := mul_nonneg h3 h2
    calc B0 * S * S * (1 / B) / l ≤ B0 * S * S * (1 / B) := div_le_self hSS hl
      _ ≤ (KB0 * ℓ ^ 3) * (Ks * (ℓ ^ as * R)) * (Ks * (ℓ ^ as * R)) * (KB * (ℓ ^ b / N)) := by
          gcongr
      _ = KB0 * Ks ^ 2 * KB * (ℓ ^ (3 + as + as + b) * (R * R) / N) := by ring

private theorem B0_le {θ δ : ℝ} (hα : 0 < θ / 2 - δ) (hα1 : θ / 2 - δ ≤ 1) (h₀ : ℕ) {N hm : ℕ}
    (hN : 1 ≤ N) (hhm : hm ≤ h₀) :
    ((Nat.log 2 (primorial (sieveD h₀ N) * sieveLevel θ δ N * sieveLevel θ δ N) *
        Nat.log 2 (2 * N + hm) : ℕ) : ℝ) * Real.log ((2 * N + hm : ℕ) : ℝ) ≤
      (2 * (Real.log ((4 : ℝ) ^ max h₀ 2) + 4)) * (2 * (Real.log ((h₀ : ℝ) + 2) + 1)) *
        (Real.log ((h₀ : ℝ) + 2) + 1) * Real.log ((N : ℝ) + 3) ^ 3 := by
  have hℓ := one_le_log_add_three N
  have hc : 0 ≤ Real.log ((h₀ : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg h₀ : (0 : ℝ) ≤ h₀)])
  have hc4 : 0 ≤ Real.log ((4 : ℝ) ^ max h₀ 2) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hW1 : (1 : ℝ) ≤ primorial (sieveD h₀ N) := by exact_mod_cast primorial_pos _
  have hM1 : (1 : ℝ) ≤ sieveLevel θ δ N := by exact_mod_cast one_le_sieveLevel hα N
  have hMle := sieveLevel_le_add_three hα1 N
  have hWle := primorial_sieveD_le h₀ N
  have hx3 := log_two_mul_add_le h₀ hN hhm
  have hx2 := (natLog_two_le_two_mul_log (2 * N + hm)).trans
    (mul_le_mul_of_nonneg_left hx3 (by norm_num))
  have hx1 := natLog_two_le_two_mul_log
    (primorial (sieveD h₀ N) * sieveLevel θ δ N * sieveLevel θ δ N)
  have hlogWMM : Real.log ((primorial (sieveD h₀ N) * sieveLevel θ δ N * sieveLevel θ δ N : ℕ) :
      ℝ) ≤ (Real.log ((4 : ℝ) ^ max h₀ 2) + 4) * Real.log ((N : ℝ) + 3) := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity)]
    have hlogM : Real.log (sieveLevel θ δ N : ℝ) ≤ Real.log ((N : ℝ) + 3) :=
      Real.log_le_log (by linarith) hMle
    have hlogW : Real.log (primorial (sieveD h₀ N) : ℝ) ≤
        Real.log ((4 : ℝ) ^ max h₀ 2) + 2 * Real.log ((N : ℝ) + 3) := by
      calc Real.log (primorial (sieveD h₀ N) : ℝ) ≤
            Real.log ((4 : ℝ) ^ max h₀ 2 * Real.log ((N : ℝ) + 3) ^ 2) :=
            Real.log_le_log (by linarith) hWle
        _ = Real.log ((4 : ℝ) ^ max h₀ 2) + 2 * Real.log (Real.log ((N : ℝ) + 3)) := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_pow (Real.log ((N : ℝ) + 3)) 2]
            push_cast; ring
        _ ≤ _ := by
            have := Real.log_le_sub_one_of_pos (show 0 < Real.log ((N : ℝ) + 3) by linarith)
            linarith
    nlinarith
  have hx1' := hx1.trans (mul_le_mul_of_nonneg_left hlogWMM (by norm_num))
  have h0a : (0 : ℝ) ≤ Nat.log 2 (primorial (sieveD h₀ N) * sieveLevel θ δ N *
      sieveLevel θ δ N) := Nat.cast_nonneg _
  have h0b : (0 : ℝ) ≤ Nat.log 2 (2 * N + hm) := Nat.cast_nonneg _
  have h0c : 0 ≤ Real.log ((2 * N + hm : ℕ) : ℝ) := Real.log_natCast_nonneg _
  rw [Nat.cast_mul]
  generalize Real.log ((N : ℝ) + 3) = ℓ at *
  have p1 : 0 ≤ 2 * ((Real.log ((4 : ℝ) ^ max h₀ 2) + 4) * ℓ) := by positivity
  have p2 : 0 ≤ 2 * ((Real.log ((h₀ : ℝ) + 2) + 1) * ℓ) := by positivity
  calc _ ≤ (2 * ((Real.log ((4 : ℝ) ^ max h₀ 2) + 4) * ℓ)) *
        (2 * ((Real.log ((h₀ : ℝ) + 2) + 1) * ℓ)) * ((Real.log ((h₀ : ℝ) + 2) + 1) * ℓ) := by
        gcongr
    _ = _ := by ring

private theorem E1_le {k : ℕ} {F : (Fin k → ℝ) → ℝ} {θ δ : ℝ} (h : Fin k → ℕ) (h₀ N : ℕ)
    (m : Fin k) {ϑ lamMax CE A : ℝ}
    (hlam : ∀ d, |sieveCoeff k F θ δ h₀ N d| ≤ lamMax)
    (hWMM : primorial (sieveD h₀ N) * sieveLevel θ δ N * sieveLevel θ δ N ≤ ⌊(N : ℝ) ^ ϑ⌋₊)
    (hCE : ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ϑ⌋₊, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
        (q.divisors.card : ℝ) ^ (2 * k) * |shiftDisc N (h m) q (a q)| ≤
          CE * N / Real.log N ^ A) :
    ∑ d ∈ sieveBox k (sieveLevel θ δ N), ∑ e ∈ sieveBox k (sieveLevel θ δ N),
        |sieveCoeff k F θ δ h₀ N d| * |sieveCoeff k F θ δ h₀ N e| *
          (if d m = 1 ∧ e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j) then
            shiftDiscMax N (h m) (primorial (sieveD h₀ N) * ∏ i, Nat.lcm (d i) (e i))
          else 0) ≤
      lamMax ^ 2 * (CE * N / Real.log N ^ A) := by
  have h1 := sum_good_pairs_le (primorial_pos (sieveD h₀ N)).ne' (squarefree_primorial _)
    (isSieveSupported_sieveCoeff k F θ δ h₀ N) lamMax hlam m (shiftDiscMax N (h m))
    (shiftDiscMax_nonneg N (h m))
  obtain ⟨a, ha, hsa⟩ := exists_shiftDiscMax_eq N (h m)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  calc ∑ q ∈ Finset.Icc 1 (primorial (sieveD h₀ N) * sieveLevel θ δ N * sieveLevel θ δ N),
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ (2 * k) *
          shiftDiscMax N (h m) q =
      ∑ q ∈ Finset.Icc 1 (primorial (sieveD h₀ N) * sieveLevel θ δ N * sieveLevel θ δ N),
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ (2 * k) *
          |shiftDisc N (h m) q (a q)| :=
        sum_congr rfl fun q hq => by rw [hsa q (Finset.mem_Icc.mp hq).1]
    _ ≤ ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ϑ⌋₊,
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ (2 * k) *
          |shiftDisc N (h m) q (a q)| :=
        sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hWMM)
          fun _ _ _ => by positivity
    _ ≤ _ := hCE a ha

/-- **The second sieve sum with von Mangoldt weights (Maynard's Lemma 5.2 with Lemma 6.3).**
Let `F` be a smooth Maynard profile, `0 < δ < θ/2`, `θ ≤ 1`, and assume the Elliott–Halberstam
estimate at level `θ - δ`. Let `h : Fin k → ℕ` be injective with `hᵢ ≤ h₀` and let `v₀ N` make
every `v₀ N + hᵢ` coprime to `W_N = (sieveD h₀ N)#`. With the weights `w_N` of
`tendsto_sum_sieveWeight_div_sieveNorm`, for every `m`,
`(∑_{N ≤ n < 2N} w_N(n) Λ(n + h_m)) / (B_N log N) → (θ/2 - δ) J_k^{(m)}(F)`.

Source: J. Maynard, *Small gaps between primes*, arXiv:1311.4600v3, Lemma 5.2, Lemma 6.3 and
the proof of Proposition 4.1. -/
theorem tendsto_sum_sieveWeight_mul_vonMangoldt_div {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : IsSmoothMaynardProfile k F) {θ δ : ℝ} (hδ : 0 < δ) (hδθ : δ < θ / 2) (hθ1 : θ ≤ 1)
    (hEH : ElliottHalberstamAt (θ - δ)) {h : Fin k → ℕ} (hinj : Function.Injective h)
    {h₀ : ℕ} (hh : ∀ i, h i ≤ h₀) {v₀ : ℕ → ℕ}
    (hv₀ : ∀ N i, Nat.Coprime (v₀ N + h i) (primorial (sieveD h₀ N))) (m : Fin k) :
    Tendsto (fun N => (∑ n ∈ Ico N (2 * N), sieveWeight (sieveLevel θ δ N)
        (primorial (sieveD h₀ N)) (v₀ N) h (sieveCoeff k F θ δ h₀ N) n *
          ArithmeticFunction.vonMangoldt (n + h m)) / (sieveNorm k θ δ h₀ N * Real.log N))
      atTop (𝓝 ((θ / 2 - δ) * maynardJ k m F)) := by
  have hα : 0 < θ / 2 - δ := by linarith
  have hα1 : θ / 2 - δ ≤ 1 := by linarith
  obtain ⟨Kl, hKl0, hKl⟩ := exists_abs_sieveCoeff_le hF hα hα1 h₀
  obtain ⟨Ks, hKs0, hKs⟩ := exists_sum_abs_sieveCoeff_le hF hα hα1 h₀
  obtain ⟨KB, hKB0, hKB⟩ := exists_one_div_sieveNorm_le k hα h₀
  obtain ⟨CE, hCE⟩ := sum_moebius_sq_mul_card_divisors_pow_mul_abs_shiftDisc_le
    (ϑ := θ - 3 * δ / 2) (θ' := θ - δ) (by linarith) (by linarith) (by linarith) hEH (h m)
    (2 * k) (A := ((98 + k + (98 + k) + (2 * k + 2) : ℕ) : ℝ)) (by positivity)
  refine tendsto_div_of_abs_sub_le
    (g := fun N => (∑ n ∈ Ico N (2 * N), ArithmeticFunction.vonMangoldt (n + h m)) /
      Nat.totient (primorial (sieveD h₀ N)) *
        sieveQ₂ k (sieveLevel θ δ N) m (sieveCoeff k F θ δ h₀ N))
    (e := fun N => ∑ d ∈ sieveBox k (sieveLevel θ δ N), ∑ e ∈ sieveBox k (sieveLevel θ δ N),
      |sieveCoeff k F θ δ h₀ N d| * |sieveCoeff k F θ δ h₀ N e| *
        ((if d m = 1 ∧ e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j) then
            shiftDiscMax N (h m) (primorial (sieveD h₀ N) * ∏ i, Nat.lcm (d i) (e i)) else 0) +
          (Nat.log 2 (primorial (sieveD h₀ N) * sieveLevel θ δ N * sieveLevel θ δ N) *
            Nat.log 2 (2 * N + h m) : ℕ) * Real.log (2 * N + h m : ℕ))) ?_ ?_ ?_ ?_
  · filter_upwards with N
    exact abs_sum_sieveWeight_mul_vonMangoldt_sub_le (primorial_pos _).ne' hinj
      (fun i => (hh i).trans (le_sieveD h₀ N)) (fun p hp hpD => hp.dvd_primorial_iff.mpr hpD)
      (hv₀ N) (isSieveSupported_sieveCoeff k F θ δ h₀ N) N m
  · have hT := tendsto_sum_Ico_vonMangoldt_add_div (h m)
    have hQ : Tendsto (fun N => sieveQ₂ k (sieveLevel θ δ N) m (sieveCoeff k F θ δ h₀ N) /
        (((primorial (sieveD h₀ N)).totient : ℝ) / primorial (sieveD h₀ N) * sieveL θ δ N) ^
          (k + 1)) atTop (𝓝 (maynardJ k m F)) :=
      tendsto_sieveQ₂_div hF m (W := fun N => primorial (sieveD h₀ N)) (D := sieveD h₀)
        (L := sieveL θ δ) (fun N => primorial_pos _)
        (fun N => (Nat.prime_two.dvd_primorial_iff).mpr (two_le_sieveD h₀ N))
        (fun N p hp hpD => hp.dvd_primorial_iff.mpr hpD) (tendsto_sieveD h₀) (sieveL_pos hα)
        (fun a => tendsto_sieve_error_ratio h₀ hα a)
    have hl : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 3) / Real.log N) atTop (𝓝 1) := by
      refine tendsto_log_div_log_of_le (c := 4) (by norm_num) ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      constructor <;> linarith
    have := (hT.mul hQ).mul (hl.const_mul (θ / 2 - δ))
    rw [show (1 : ℝ) * maynardJ k m F * ((θ / 2 - δ) * 1) = (θ / 2 - δ) * maynardJ k m F by
      ring] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hlN : Real.log N ≠ 0 := (Real.log_pos (by exact_mod_cast hN : (1 : ℝ) < N)).ne'
    have hW0 : (primorial (sieveD h₀ N) : ℝ) ≠ 0 := by
      have := primorial_pos (sieveD h₀ N); positivity
    have hφ0 : ((primorial (sieveD h₀ N)).totient : ℝ) ≠ 0 := by
      have := Nat.totient_pos.mpr (primorial_pos (sieveD h₀ N)); positivity
    have hL0 : Real.log ((N : ℝ) + 3) ≠ 0 :=
      (zero_lt_one.trans_le (one_le_log_add_three N)).ne'
    simp only [sieveNorm]
    generalize sieveQ₂ k (sieveLevel θ δ N) m (sieveCoeff k F θ δ h₀ N) = Q
    generalize ∑ n ∈ Ico N (2 * N), ArithmeticFunction.vonMangoldt (n + h m) = T
    rw [sieveL]
    generalize (primorial (sieveD h₀ N) : ℝ) = W at hW0 ⊢
    generalize ((primorial (sieveD h₀ N)).totient : ℝ) = φ at hφ0 ⊢
    generalize Real.log ((N : ℝ) + 3) = ℓ at hL0 ⊢
    generalize Real.log N = l at hlN ⊢
    generalize (N : ℝ) = n at hN0 ⊢
    have hX0 : (φ / W * ((θ / 2 - δ) * ℓ)) ^ k ≠ 0 := pow_ne_zero _ (by
      have := hα.ne'; positivity)
    rw [pow_succ]
    generalize (φ / W * ((θ / 2 - δ) * ℓ)) ^ k = X at hX0 ⊢
    have := hα.ne'
    have : θ - 2 * δ ≠ 0 := (show (0 : ℝ) < θ - 2 * δ by linarith).ne'
    field_simp
  · have ht1 := tendsto_mul_log_add_three_pow_div_log_pow (Kl ^ 2 * CE * KB)
      (98 + k + (98 + k) + (2 * k + 2))
    have ht2 := (tendsto_log_pow_mul_rpow_div (3 + (98 + 2 * k) + (98 + 2 * k) + (2 * k + 2))
      (β := θ - 2 * δ) (by linarith)).const_mul
      ((2 * (Real.log ((4 : ℝ) ^ max h₀ 2) + 4)) * (2 * (Real.log ((h₀ : ℝ) + 2) + 1)) *
        (Real.log ((h₀ : ℝ) + 2) + 1) * Ks ^ 2 * KB)
    rw [mul_zero] at ht2
    have ht := ht1.add ht2
    rw [add_zero] at ht
    have hWMM := eventually_primorial_mul_sieveLevel_mul_le hδ hδθ h₀
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hB := sieveNorm_pos k hα h₀ (by omega : 1 ≤ N)
      have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
      refine div_nonneg (sum_nonneg fun d _ => sum_nonneg fun e _ => ?_) (by positivity)
      refine mul_nonneg (by positivity) (add_nonneg ?_ (by positivity))
      split_ifs
      · exact shiftDiscMax_nonneg _ _ _
      · exact le_rfl
    · filter_upwards [eventually_ge_atTop 3, hWMM, hCE] with N hN3 hWMMN hCEN
      have hN1 : 1 ≤ N := by omega
      have hB := sieveNorm_pos k hα h₀ hN1
      have hN' : (0 : ℝ) < N := by positivity
      have hlN : 1 ≤ Real.log N := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
        linarith [Real.exp_one_lt_d9]
      have hX : (0 : ℝ) < N + 3 := by positivity
      have hRR : ((N : ℝ) + 3) ^ (θ / 2 - δ) * ((N : ℝ) + 3) ^ (θ / 2 - δ) =
          ((N : ℝ) + 3) ^ (θ - 2 * δ) := by
        rw [← Real.rpow_add hX]; ring_nf
      have hE1 := E1_le h h₀ N m (hKl N) hWMMN hCEN
      rw [Real.rpow_natCast] at hE1
      have hE10 : 0 ≤ ∑ d ∈ sieveBox k (sieveLevel θ δ N), ∑ e ∈ sieveBox k (sieveLevel θ δ N),
          |sieveCoeff k F θ δ h₀ N d| * |sieveCoeff k F θ δ h₀ N e| *
            (if d m = 1 ∧ e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j) then
              shiftDiscMax N (h m) (primorial (sieveD h₀ N) * ∏ i, Nat.lcm (d i) (e i))
            else 0) := by
        refine sum_nonneg fun d _ => sum_nonneg fun e _ => mul_nonneg (by positivity) ?_
        split_ifs
        · exact shiftDiscMax_nonneg _ _ _
        · exact le_rfl
      have hB0 := B0_le hα hα1 h₀ hN1 (hh m)
      have hB00 : (0 : ℝ) ≤ ((Nat.log 2 (primorial (sieveD h₀ N) * sieveLevel θ δ N *
          sieveLevel θ δ N) * Nat.log 2 (2 * N + h m) : ℕ) : ℝ) *
            Real.log ((2 * N + h m : ℕ) : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
      have hS0 : 0 ≤ ∑ d ∈ sieveBox k (sieveLevel θ δ N), |sieveCoeff k F θ δ h₀ N d| :=
        sum_nonneg fun _ _ => abs_nonneg _
      have := final_aux hN' hlN hB hE10 hE1 hB00 hB0 hS0 (hKs N) (hKB N hN1)
      rw [hRR] at this
      rw [sum_sum_mul_add_eq]
      exact this
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hB := sieveNorm_pos k hα h₀ (by omega : 1 ≤ N)
    have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    positivity

end MathlibExt.NumberTheory.MaynardSieve
