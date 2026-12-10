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
import MathlibExt.NumberTheory.MaynardSieve.Assembly.S2Lambda
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.DivisorBound
import Mathlib.Tactic

/-!
# The second sieve sum in Maynard's Proposition 4.1

For each shift index `m`, `∑_{N ≤ n < 2N} 1_ℙ(n + h_m) w_N(n) / B_N → (θ/2 - δ) J_k^{(m)}(F)`,
assuming the Elliott–Halberstam estimate at level `θ - δ`. The von Mangoldt version is
`tendsto_sum_sieveWeight_mul_vonMangoldt_div`; pointwise, `log N · 1_ℙ ≤ Λ ≤ log (2N + h)
(1_ℙ + 1_{proper prime power})`, and proper prime powers contribute `O(N^{3/4 + o(1)})`
because `w_N(n) ≪ N^{1/4 + o(1)}` by the divisor bound.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413 (numbering
of arXiv:1311.4600v3), proof of Proposition 4.1 (Section 5).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology MathlibExt.NumberTheory.GPYMaynard MathlibExt.NumberTheory.MaynardSieve
open MetaMathlibExt.NumberTheory.PrimeCounting
  WantedExt.NumberTheory.Polymath8b

private theorem card_shift_properPrimePow_le (N hm : ℕ) :
    (#{n ∈ Ico N (2 * N) | IsPrimePow (n + hm) ∧ ¬ (n + hm).Prime} : ℝ) ≤
      (Nat.sqrt (2 * N + hm) : ℝ) * (Nat.log 2 (2 * N + hm) : ℝ) := by
  have h1 : #{n ∈ Ico N (2 * N) | IsPrimePow (n + hm) ∧ ¬ (n + hm).Prime} ≤
      #{x ∈ Ico (N + hm) (2 * N + hm) | IsPrimePow x ∧ ¬ x.Prime} := by
    refine Finset.card_le_card_of_injOn (· + hm) (fun n hn => ?_)
      (fun a _ b _ hab => by simpa using hab)
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ico] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  have h2 := card_filter_properPrimePow_le (Ico (N + hm) (2 * N + hm)) (2 * N + hm)
    (fun x hx => (mem_Ico.mp hx).2.le)
  exact_mod_cast h1.trans h2

private theorem pp_aux {PP c w B KB ℓ N sq lg KL lm Cd Y c34 R34 : ℝ} {a b k : ℕ}
    (hPP : PP ≤ c * w) (hc0 : 0 ≤ c) (hc : c ≤ sq * lg) (hw0 : 0 ≤ w)
    (hw : w ≤ (lm * ℓ ^ a) ^ 2 * Cd ^ (2 * k) * Y) (hB : 0 < B)
    (hinv : 1 / B ≤ KB * (ℓ ^ b / N)) (hsq0 : 0 ≤ sq) (hlg : lg ≤ KL * ℓ)
    (hsqY : sq * Y ≤ c34 * R34) (hlg0 : 0 ≤ lg) (hCd : 0 ≤ Cd) :
    PP / B ≤ c34 * KL * lm ^ 2 * Cd ^ (2 * k) * KB * (ℓ ^ (1 + a + a + b) * R34 / N) := by
  have hiB : 0 ≤ 1 / B := (one_div_pos.mpr hB).le
  have hKB : 0 ≤ KB * (ℓ ^ b / N) := hiB.trans hinv
  have hY : 0 ≤ (lm * ℓ ^ a) ^ 2 * Cd ^ (2 * k) * Y := hw0.trans hw
  have hKL : 0 ≤ KL * ℓ := hlg0.trans hlg
  have hA : 0 ≤ (lm * ℓ ^ a) ^ 2 * Cd ^ (2 * k) := mul_nonneg (sq_nonneg _) (pow_nonneg hCd _)
  have hsqlg : 0 ≤ sq * lg := hc0.trans hc
  have hcw : 0 ≤ c * w := mul_nonneg hc0 hw0
  calc PP / B = PP * (1 / B) := by ring
    _ ≤ (c * w) * (1 / B) := mul_le_mul_of_nonneg_right hPP hiB
    _ ≤ ((sq * lg) * ((lm * ℓ ^ a) ^ 2 * Cd ^ (2 * k) * Y)) * (KB * (ℓ ^ b / N)) := by
        gcongr
    _ ≤ ((sq * (KL * ℓ)) * ((lm * ℓ ^ a) ^ 2 * Cd ^ (2 * k) * Y)) * (KB * (ℓ ^ b / N)) := by
        gcongr
    _ = (sq * Y) * (KL * lm ^ 2 * Cd ^ (2 * k) * KB * (ℓ ^ (1 + a + a + b) / N)) := by ring
    _ ≤ (c34 * R34) * (KL * lm ^ 2 * Cd ^ (2 * k) * KB * (ℓ ^ (1 + a + a + b) / N)) := by
        refine mul_le_mul_of_nonneg_right hsqY ?_
        have : 0 ≤ KL * lm ^ 2 * Cd ^ (2 * k) * KB * (ℓ ^ (1 + a + a + b) / N) := by
          have h' : KL * lm ^ 2 * Cd ^ (2 * k) * KB * (ℓ ^ (1 + a + a + b) / N) =
              (KL * ℓ) * ((lm * ℓ ^ a) ^ 2 * Cd ^ (2 * k)) * (KB * (ℓ ^ b / N)) := by ring
          rw [h']
          exact mul_nonneg (mul_nonneg hKL hA) hKB
        exact this
    _ = c34 * KL * lm ^ 2 * Cd ^ (2 * k) * KB * (ℓ ^ (1 + a + a + b) * R34 / N) := by ring

/-- **Proper prime powers are negligible.** Let `F` be a smooth Maynard profile,
`0 < θ/2 - δ ≤ 1`, `hᵢ ≤ h₀` and `v₀ N` arbitrary. For every `m`, the contribution of the `n`
with `n + h_m` a proper prime power is `o(B_N)`:
`(∑_{N ≤ n < 2N} 1[n + h_m proper prime power] w_N(n)) / B_N → 0`.

Source: J. Maynard, *Small gaps between primes*, arXiv:1311.4600v3, proof of Proposition 4.1
(the prime powers in Lemma 5.2 have negligible contribution). -/
theorem tendsto_sum_properPrimePow_mul_sieveWeight_div {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : IsSmoothMaynardProfile k F) {θ δ : ℝ} (hα : 0 < θ / 2 - δ) (hα1 : θ / 2 - δ ≤ 1)
    {h : Fin k → ℕ} {h₀ : ℕ} (hh : ∀ i, h i ≤ h₀) (v₀ : ℕ → ℕ) (m : Fin k) :
    Tendsto (fun N => (∑ n ∈ Ico N (2 * N),
        (if IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime then (1 : ℝ) else 0) *
          sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
            (sieveCoeff k F θ δ h₀ N) n) / sieveNorm k θ δ h₀ N) atTop (𝓝 0) := by
  have hk : 0 < k := m.pos
  obtain ⟨Kl, hKl0, hKl⟩ := exists_abs_sieveCoeff_le hF hα hα1 h₀
  obtain ⟨KB, hKB0, hKB⟩ := exists_one_div_sieveNorm_le k hα h₀
  have hε0 : (0 : ℝ) < 1 / (8 * k) := by positivity
  obtain ⟨Cd, hCd0, hCd⟩ := card_divisors_le_mul_rpow hε0
  have hc1 : (1 : ℝ) ≤ (h₀ : ℝ) + 2 := by linarith [(Nat.cast_nonneg h₀ : (0 : ℝ) ≤ h₀)]
  refine tendsto_zero_of_abs_le_log_pow_mul_rpow_div
    (C := ((h₀ : ℝ) + 2) ^ (3 / 4 : ℝ) * (2 * (Real.log ((h₀ : ℝ) + 2) + 1)) * Kl ^ 2 *
      Cd ^ (2 * k) * KB) (a := 1 + (98 + k) + (98 + k) + (2 * k + 2)) (β := 3 / 4)
    (by norm_num) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hB := sieveNorm_pos k hα h₀ hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set X : ℝ := ((2 * N + h₀ : ℕ) : ℝ) with hX
  have hX1 : (1 : ℝ) ≤ X := by rw [hX]; push_cast; linarith [(Nat.cast_nonneg h₀ : (0 : ℝ) ≤ h₀)]
  set lm : ℝ := Kl * Real.log ((N : ℝ) + 3) ^ (98 + k) with hlm
  have hlm0 : 0 ≤ lm := by
    have := one_le_log_add_three N
    positivity
  set wmax : ℝ := (lm * (Cd * X ^ (1 / (8 * k) : ℝ)) ^ k) ^ 2 with hwmax
  have hw : ∀ n ∈ Ico N (2 * N), sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N)
      h (sieveCoeff k F θ δ h₀ N) n ≤ wmax := by
    intro n hn
    have hn' := mem_Ico.mp hn
    refine (sieveWeight_le h _ lm (hKl N) n (fun i => by omega)).trans ?_
    have hprod : ∏ i, ((n + h i).divisors.card : ℝ) ≤ (Cd * X ^ (1 / (8 * k) : ℝ)) ^ k := by
      calc ∏ i, ((n + h i).divisors.card : ℝ) ≤ ∏ _i : Fin k, Cd * X ^ (1 / (8 * k) : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
            refine (hCd (n + h i) (by omega)).trans ?_
            gcongr
            rw [hX]
            have := hh i
            exact_mod_cast (show n + h i ≤ 2 * N + h₀ by omega)
        _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
    have h0 : 0 ≤ ∏ i, ((n + h i).divisors.card : ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
    exact pow_le_pow_left₀ (mul_nonneg hlm0 h0) (mul_le_mul_of_nonneg_left hprod hlm0) 2
  have hwmax0 : 0 ≤ wmax := sq_nonneg _
  have hPP : ∑ n ∈ Ico N (2 * N),
      (if IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime then (1 : ℝ) else 0) *
        sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
          (sieveCoeff k F θ δ h₀ N) n ≤
      (#{n ∈ Ico N (2 * N) | IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime} : ℝ) * wmax := by
    calc _ ≤ ∑ n ∈ Ico N (2 * N),
          (if IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime then (1 : ℝ) else 0) * wmax :=
          sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hw n hn) (by split_ifs <;> norm_num)
      _ = _ := by rw [← sum_mul, sum_boole]
  have hPP0 : 0 ≤ ∑ n ∈ Ico N (2 * N),
      (if IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime then (1 : ℝ) else 0) *
        sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
          (sieveCoeff k F θ δ h₀ N) n :=
    sum_nonneg fun n _ => mul_nonneg (by split_ifs <;> norm_num) (sieveWeight_nonneg _ _ _ _ _ _)
  have hcard := card_shift_properPrimePow_le N (h m)
  have hX' : ((2 * N + h m : ℕ) : ℝ) ≤ X := by
    rw [hX]; have := hh m; exact_mod_cast (show 2 * N + h m ≤ 2 * N + h₀ by omega)
  have hsq : (Nat.sqrt (2 * N + h m) : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt hX')
  have hlg : (Nat.log 2 (2 * N + h m) : ℝ) ≤
      (2 * (Real.log ((h₀ : ℝ) + 2) + 1)) * Real.log ((N : ℝ) + 3) := by
    have := (natLog_two_le_two_mul_log (2 * N + h m)).trans
      (mul_le_mul_of_nonneg_left (log_two_mul_add_le h₀ hN (hh m)) (by norm_num))
    linarith
  have hwmax' : wmax ≤ (Kl * Real.log ((N : ℝ) + 3) ^ (98 + k)) ^ 2 * Cd ^ (2 * k) *
      X ^ (1 / 4 : ℝ) := by
    have hXε : (X ^ (1 / (8 * k) : ℝ)) ^ (2 * k) = X ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul_natCast (by linarith)]
      congr 1
      push_cast
      field_simp
      ring
    rw [hwmax, hlm, ← hXε]
    ring_nf
    exact le_rfl
  have hsqY : X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ) ≤
      ((h₀ : ℝ) + 2) ^ (3 / 4 : ℝ) * ((N : ℝ) + 3) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add (by linarith), ← Real.mul_rpow (by linarith) (by positivity)]
    norm_num
    refine Real.rpow_le_rpow (by linarith) ?_ (by norm_num)
    rw [hX]; push_cast; nlinarith [(Nat.cast_nonneg h₀ : (0 : ℝ) ≤ h₀)]
  rw [abs_of_nonneg (div_nonneg hPP0 hB.le)]
  have hc0 : (0 : ℝ) ≤ #{n ∈ Ico N (2 * N) | IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime} :=
    Nat.cast_nonneg _
  have hsqY' := (mul_le_mul_of_nonneg_right hsq (by positivity)).trans hsqY
  have := pp_aux hPP hc0 hcard hwmax0 hwmax' hB (hKB N hN) (Nat.cast_nonneg _) hlg hsqY'
    (Nat.cast_nonneg _) hCd0.le
  calc _ ≤ _ := this
    _ = _ := by ring

/-- **The second sieve sum (Maynard's Proposition 4.1, `S₂`), one shift at a time.** Let `F`
be a smooth Maynard profile, `0 < δ < θ/2`, `θ ≤ 1`, and assume the Elliott–Halberstam estimate
at level `θ - δ`. Let `h : Fin k → ℕ` be injective with `hᵢ ≤ h₀` and let `v₀ N` make every
`v₀ N + hᵢ` coprime to `W_N = (sieveD h₀ N)#`. With the weights `w_N` and the normalisation
`B_N` of `tendsto_sum_sieveWeight_div_sieveNorm`, for every `m`,
`(∑_{N ≤ n < 2N} 1_ℙ(n + h_m) w_N(n)) / B_N → (θ/2 - δ) J_k^{(m)}(F)`.

Source: J. Maynard, *Small gaps between primes*, arXiv:1311.4600v3, Proposition 4.1 (second
asymptotic), via Lemmas 5.2 and 6.3. -/
theorem tendsto_sum_indicator_prime_mul_sieveWeight_div {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : IsSmoothMaynardProfile k F) {θ δ : ℝ} (hδ : 0 < δ) (hδθ : δ < θ / 2) (hθ1 : θ ≤ 1)
    (hEH : ElliottHalberstamAt (θ - δ)) {h : Fin k → ℕ} (hinj : Function.Injective h)
    {h₀ : ℕ} (hh : ∀ i, h i ≤ h₀) {v₀ : ℕ → ℕ}
    (hv₀ : ∀ N i, Nat.Coprime (v₀ N + h i) (primorial (sieveD h₀ N))) (m : Fin k) :
    Tendsto (fun N => (∑ n ∈ Ico N (2 * N), (if (n + h m).Prime then (1 : ℝ) else 0) *
        sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
          (sieveCoeff k F θ δ h₀ N) n) / sieveNorm k θ δ h₀ N)
      atTop (𝓝 ((θ / 2 - δ) * maynardJ k m F)) := by
  have hα : 0 < θ / 2 - δ := by linarith
  refine tendsto_div_of_log_squeeze
    (S := fun N => ∑ n ∈ Ico N (2 * N), sieveWeight (sieveLevel θ δ N)
      (primorial (sieveD h₀ N)) (v₀ N) h (sieveCoeff k F θ δ h₀ N) n *
        ArithmeticFunction.vonMangoldt (n + h m))
    (PP := fun N => ∑ n ∈ Ico N (2 * N),
      (if IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime then (1 : ℝ) else 0) *
        sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
          (sieveCoeff k F θ δ h₀ N) n)
    (G := fun N => Real.log ((2 * N + h m : ℕ) : ℝ)) (l := fun N => Real.log N) ?_ ?_
    (tendsto_sum_sieveWeight_mul_vonMangoldt_div hF hδ hδθ hθ1 hEH hinj hh hv₀ m)
    (tendsto_sum_properPrimePow_mul_sieveWeight_div hF hα (by linarith) hh v₀ m) ?_ ?_ ?_
  · filter_upwards with N
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    calc Real.log N * ((if (n + h m).Prime then (1 : ℝ) else 0) *
          sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
            (sieveCoeff k F θ δ h₀ N) n) =
        (Real.log N * (if (n + h m).Prime then (1 : ℝ) else 0)) *
          sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
            (sieveCoeff k F θ δ h₀ N) n := by ring
      _ ≤ ArithmeticFunction.vonMangoldt (n + h m) *
          sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
            (sieveCoeff k F θ δ h₀ N) n :=
        mul_le_mul_of_nonneg_right (log_mul_indicator_prime_le_vonMangoldt (mem_Ico.mp hn).1)
          (sieveWeight_nonneg _ _ _ _ _ _)
      _ = _ := mul_comm _ _
  · filter_upwards with N
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hw := sieveWeight_nonneg (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
      (sieveCoeff k F θ δ h₀ N) n
    calc _ ≤ sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
          (sieveCoeff k F θ δ h₀ N) n * (Real.log ((2 * N + h m : ℕ) : ℝ) *
            ((if (n + h m).Prime then 1 else 0) +
              (if IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime then 1 else 0))) :=
          mul_le_mul_of_nonneg_left (vonMangoldt_le_log_mul_indicator (mem_Ico.mp hn).2) hw
      _ = _ := by ring
  · refine tendsto_log_div_log_of_le (c := 2 + h m) (by linarith [(Nat.cast_nonneg (h m) :
      (0 : ℝ) ≤ h m)]) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : (0 : ℝ) ≤ h m := Nat.cast_nonneg _
    push_cast
    constructor <;> nlinarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact sieveNorm_pos k hα h₀ hN
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact Real.log_pos (by exact_mod_cast hN)

end MathlibExt.NumberTheory.MaynardSieve
