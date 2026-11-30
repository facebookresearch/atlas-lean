/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleLemmeOne
public import MathlibExt.NumberTheory.QuadraticForms.ReducedFormsCoefficients

/-!
# Oesterlé's (3.5.1): the sum of the inverse first coefficients

For a fundamental discriminant `-d` with `d > 4`,
`1 ≤ ∑_{q ∈ Q_d^{réd}} a(q)^{-1} ≤ (1 + h/U)(1 + V^{-1})/(1 - V^{-1}) ∏_{p ∈ P(d)} (1 + 1/p)`
(`MetaMathlibExt.OesterleFundamentalIdentity.sum_inv_reducedForms_first_le`).
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Finset

-- The Kronecker symbol at a prime: `χ_D(p) = 0 ↔ p ∣ D`, and `χ_D(p) ∈ {0, -1, 1}`.
private lemma kroneckerSym_prime_cases {D : ℤ} {p : ℕ} (hp : p.Prime) :
    (kroneckerSym D p = 0 ↔ (p : ℤ) ∣ D) ∧
      (kroneckerSym D p ≠ 0 → kroneckerSym D p ≠ -1 → kroneckerSym D p = 1) := by
  rw [kroneckerSym_prime D p hp]
  by_cases h2 : p = 2
  · subst h2
    rw [kroneckerAtPrime_two]
    unfold kroneckerAtTwo
    have hdvd : ((2 : ℕ) : ℤ) ∣ D ↔ D % 2 = 0 := by
      rw [Int.dvd_iff_emod_eq_zero]; norm_num
    split_ifs with he h8
    · exact ⟨⟨fun _ => hdvd.2 he, fun _ => rfl⟩, fun h => absurd rfl h⟩
    · exact ⟨⟨fun h => absurd h one_ne_zero, fun h => absurd (hdvd.1 h) he⟩, fun _ _ => rfl⟩
    · exact ⟨⟨fun h => absurd h (by norm_num), fun h => absurd (hdvd.1 h) he⟩,
        fun _ h => absurd rfl h⟩
  · have := Fact.mk hp
    have hk : kroneckerAtPrime D p = legendreSym p D := by simp [kroneckerAtPrime, h2, hp]
    rw [hk]
    refine ⟨by rw [legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd], fun h0 hm => ?_⟩
    rcases legendreSym.eq_one_or_neg_one p (a := D)
        (fun h => h0 ((legendreSym.eq_zero_iff p D).2 h)) with h | h
    · exact h
    · exact absurd h hm

-- The local factor `∑_k ν(p^k) p^{-k}` at a prime, by the value of `χ_D(p)`.
private lemma hasSum_nu_div_pow {D : ℤ} (hD : IsFundamentalDiscriminant D) {p : ℕ}
    (hp : p.Prime) :
    (kroneckerSym D p = -1 →
      HasSum (fun k => (AbsMoebiusKronecker.nu D (p ^ k) : ℝ) * ((p ^ k : ℕ) : ℝ)⁻¹) 1) ∧
    (kroneckerSym D p = 0 → HasSum (fun k => (AbsMoebiusKronecker.nu D (p ^ k) : ℝ) *
      ((p ^ k : ℕ) : ℝ)⁻¹) (1 + (p : ℝ)⁻¹)) ∧
    (kroneckerSym D p = 1 → HasSum (fun k => (AbsMoebiusKronecker.nu D (p ^ k) : ℝ) *
      ((p ^ k : ℕ) : ℝ)⁻¹) ((1 + (p : ℝ)⁻¹) / (1 - (p : ℝ)⁻¹))) := by
  obtain ⟨hmul, hpow, -, -⟩ := absMoebius_mul_kroneckerSym_values_hasProd hD
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hx0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hx1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have h0 : (AbsMoebiusKronecker.nu D (p ^ 0) : ℝ) * ((p ^ 0 : ℕ) : ℝ)⁻¹ = 1 := by
    simp [hmul.map_one]
  have hk : ∀ k : ℕ, 1 ≤ k → (AbsMoebiusKronecker.nu D (p ^ k) : ℝ) * ((p ^ k : ℕ) : ℝ)⁻¹ =
      ((kroneckerSym D p : ℝ) ^ (k - 1) * (1 + kroneckerSym D p)) * (p : ℝ)⁻¹ ^ k :=
    fun k hk => by rw [hpow p hp k hk]; push_cast; rw [inv_pow]
  refine ⟨fun hχ => ?_, fun hχ => ?_, fun hχ => ?_⟩
  · have : (fun k => (AbsMoebiusKronecker.nu D (p ^ k) : ℝ) * ((p ^ k : ℕ) : ℝ)⁻¹) =
        fun k => if k = 0 then 1 else 0 := by
      funext k
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simpa using h0
      · rw [hk k hpos, hχ]; simp [hpos.ne']
    rw [this]
    exact hasSum_ite_eq 0 1
  · have hval : ∀ k ∉ range 2,
        (AbsMoebiusKronecker.nu D (p ^ k) : ℝ) * ((p ^ k : ℕ) : ℝ)⁻¹ = 0 := fun k hk2 => by
      rw [mem_range, not_lt] at hk2
      rw [hk k (by omega), hχ]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      simp
    have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hval
    convert this using 1
    rw [sum_range_succ, sum_range_one, h0, hk 1 le_rfl, hχ]
    simp
  · have hfun : (fun k => (AbsMoebiusKronecker.nu D (p ^ k) : ℝ) * ((p ^ k : ℕ) : ℝ)⁻¹) =
        fun k => 2 * (p : ℝ)⁻¹ ^ k - if k = 0 then 1 else 0 := by
      funext k
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [h0]; simp; norm_num
      · rw [hk k hpos, hχ]; simp only [hpos.ne', ↓reduceIte]; push_cast; ring
    rw [hfun]
    have h := ((hasSum_geometric_of_lt_one hx0 hx1).mul_left 2).sub (hasSum_ite_eq 0 (1 : ℝ))
    convert h using 1
    field_simp
    ring


-- `x ↦ (1 + x)/(1 - x)` is monotone on `[0, 1)` and at least `1` there.
private lemma ratio_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    (1 + x) / (1 - x) ≤ (1 + y) / (1 - y) ∧ 1 ≤ (1 + y) / (1 - y) := by
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · rw [le_div_iff₀ (by linarith)]
    linarith

-- `∏_{p ∈ s} (1 + 1/p) ≤ ∏_{p ∈ t} (1 + 1/p)` for `s ⊆ t`.
private lemma prod_one_add_inv_mono {s t : Finset ℕ} (hst : s ⊆ t) :
    ∏ p ∈ s, (1 + 1 / (p : ℝ)) ≤ ∏ p ∈ t, (1 + 1 / (p : ℝ)) := by
  rw [← prod_sdiff hst]
  have h1 : 1 ≤ ∏ p ∈ t \ s, (1 + 1 / (p : ℝ)) := one_le_prod₀ fun p _ => by
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith
  have h0 : 0 ≤ ∏ p ∈ s, (1 + 1 / (p : ℝ)) := prod_nonneg fun p _ => by positivity
  nlinarith

-- The coefficient `b_0` of the reduced-forms series vanishes (public helper, also used by the
-- closing inequalities).
lemma reducedFormsCoeffs_zero (D : ℤ) :
    reducedFormsCoeffs (reducedFormsOfDiscriminant D) 0 = 0 := by
  unfold reducedFormsCoeffs reducedFormsFirstCoeffs
  have h1 : ∀ q ∈ reducedFormsOfDiscriminant D, (if q.1 = ((0 : ℕ) : ℤ) then (1 : ℝ) else 0) = 0 :=
    fun q hq => by
      have := (GaussClassNumberTotient.mem_reducedForms.1 hq).1.1
      have hne : q.1 ≠ ((0 : ℕ) : ℤ) := by push_cast; omega
      simp only [hne, ↓reduceIte]
  have h2 : ∀ q ∈ reducedFormsOfDiscriminant D, (Nat.card {p : ℤ × ℤ //
      0 < p.2 ∧ IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = ((0 : ℕ) : ℤ)} : ℝ) = 0 := by
    intro q hq
    have hr := (GaussClassNumberTotient.mem_reducedForms.1 hq).1
    rw [Nat.cast_eq_zero, Nat.card_eq_zero]
    left
    refine ⟨fun ⟨p, hp, _, hv⟩ => ?_⟩
    have h := hr.le_eval_of_ne_zero (m := p.1) (n := p.2) hp.ne'
    have ha := hr.1
    have hac := hr.2.2.2.1
    unfold binaryFormValue at hv
    push_cast at hv
    omega
  rw [sum_eq_zero h1, sum_eq_zero h2, add_zero]

/-- **The sum of the inverse first coefficients.** Let `-d` be a fundamental discriminant with
`d > 4`, `h = h(-d)` its class number, `Q_d^{réd}` the set of Gauss-reduced forms
`q = (a, b, c)` of discriminant `-d` and `a(q) = a`, `U = (√d/2)^{1/m}` Oesterlé's parameter
(`oesterleU`), `V = (d/4)^{1/h}` and `P(d)` the set of primes dividing `d` other than the largest
one. Then `1 ≤ ∑_{q ∈ Q_d^{réd}} a(q)^{-1} ≤ α₁ ∏_{p ∈ P(d)} (1 + 1/p)` with
`α₁ = (1 + h/U)(1 + V^{-1})/(1 - V^{-1})` (Oesterlé's (3.5.1)).

The principal form has `a = 1`. The forms with `a(q)` having a prime factor `≥ U` number at most
`h` and have `a(q) ≥ U`. The others have `U`-smooth `a(q)`; the number of `q` with `a(q) = n` is at
most the coefficient `b_n` of the reduced-forms series, which is the coefficient `ν_n` of
`ζ_K(s)/ζ(2s)` (Oesterlé's (1.3.2), `reducedFormsCoeffs_eq_nu`), and
`∑_{n U-smooth} ν_n/n = ∏_{p < U} ∑_k ν(p^k) p^{-k}`, whose factors are `1` at
inert primes, `1 + 1/p` at ramified primes (all in `P(d)`, the largest prime divisor of `d` being
`≥ U`), and `(1 + 1/p)/(1 - 1/p) ≤ (1 + V^{-1})/(1 - V^{-1})` at the at most one split prime below
`U`, which is `≥ V` (Oesterlé's Lemme 1).

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, (3.5.1) and `α₁` (p. 318), with §1.3,
(1.3.2) (p. 312); the proof is recomputed. -/
theorem sum_inv_reducedForms_first_le {d : ℕ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-(d : ℤ)))
    (hd : 4 < d) :
    1 ≤ ∑ q ∈ reducedFormsOfDiscriminant (-(d : ℤ)), ((q.1 : ℝ))⁻¹ ∧
      ∑ q ∈ reducedFormsOfDiscriminant (-(d : ℤ)), ((q.1 : ℝ))⁻¹ ≤
        (1 + (gaussClassNumber (-(d : ℤ)) : ℝ) / oesterleU d (gaussClassNumber (-(d : ℤ)))) *
          (1 + (((d : ℝ) / 4) ^ (1 / (gaussClassNumber (-(d : ℤ)) : ℝ)))⁻¹) /
          (1 - (((d : ℝ) / 4) ^ (1 / (gaussClassNumber (-(d : ℤ)) : ℝ)))⁻¹) *
        ∏ p ∈ d.primeFactors.erase (d.primeFactors.sup id), (1 + 1 / (p : ℝ)) := by
  classical
  set D : ℤ := -(d : ℤ) with hDdef
  set R := reducedFormsOfDiscriminant D with hRdef
  set h := gaussClassNumber D with hhdef
  set U := oesterleU d h with hUdef
  set V : ℝ := ((d : ℝ) / 4) ^ (1 / (h : ℝ)) with hVdef
  set Pd := d.primeFactors.erase (d.primeFactors.sup id) with hPddef
  have hfund : IsFundamentalDiscriminant D := hD.2
  obtain ⟨hmul, -, hν0, -⟩ := absMoebius_mul_kroneckerSym_values_hasProd hfund
  have hnat : D.natAbs = d := by simp [hDdef]
  have hB : ∀ n : ℕ, reducedFormsCoeffs (reducedFormsOfDiscriminant D) n =
      (AbsMoebiusKronecker.nu D n : ℝ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [reducedFormsCoeffs_zero]; simp
    · exact reducedFormsCoeffs_eq_nu hfund (by omega) hn
  have hRpos : ∀ q ∈ R, 0 < q.1 := fun q hq =>
    (GaussClassNumberTotient.mem_reducedForms.1 hq).1.1
  -- the principal form
  have hd' : (4 : ℤ) < d := by exact_mod_cast hd
  obtain ⟨q₀, hq₀R, hq₀1⟩ : ∃ q₀ ∈ R, q₀.1 = 1 := by
    rcases hfund with ⟨-, h1⟩ | ⟨m, hm, -, -⟩
    · rw [hDdef] at h1
      refine ⟨(1, 1, ((d : ℤ) + 1) / 4), GaussClassNumberTotient.mem_reducedForms.2
        ⟨⟨by norm_num, ?_, by norm_num, ?_, fun _ => by norm_num⟩, ?_⟩, rfl⟩ <;>
        simp only [discrim, hDdef] <;> omega
    · rw [hDdef] at hm
      refine ⟨(1, 0, (d : ℤ) / 4), GaussClassNumberTotient.mem_reducedForms.2
        ⟨⟨by norm_num, ?_, by norm_num, ?_, fun _ => by norm_num⟩, ?_⟩, rfl⟩ <;>
        simp only [discrim, hDdef] <;> omega
  have hcard : R.card = h := card_reducedFormsOfDiscriminant_of_isFundamental hD
  have hh : 1 ≤ h := hcard ▸ card_pos.2 ⟨q₀, hq₀R⟩
  have hinv0 : ∀ q ∈ R, 0 ≤ ((q.1 : ℝ))⁻¹ := fun q hq =>
    inv_nonneg.2 (by exact_mod_cast (hRpos q hq).le)
  refine ⟨by simpa [hq₀1] using single_le_sum hinv0 hq₀R, ?_⟩
  -- `U > 1`, `V > 1` and Lemme 1
  have hU1 : 1 < U := ((oesterleM_spec hh).2.2.1 d hd).1
  have hU0 : 0 < U := by linarith
  have hV1 : 1 < V := Real.one_lt_rpow (by
    rw [lt_div_iff₀ (by norm_num)]; exact_mod_cast (show 1 * 4 < d by omega))
    (one_div_pos.2 (by exact_mod_cast hh))
  obtain ⟨L1, L2, L3⟩ := oesterle_lemme_one hD (by rw [hnat]; exact hd) fun n _ => hB n
  rw [hnat] at L1 L2 L3
  set W := (1 + V⁻¹) / (1 - V⁻¹) with hWdef
  have hVi0 : 0 ≤ V⁻¹ := by positivity
  have hVi1 : V⁻¹ < 1 := inv_lt_one_of_one_lt₀ hV1
  have hW1 : 1 ≤ W := (ratio_mono hVi0 le_rfl hVi1).2
  set Q₀ := ∏ p ∈ Pd, (1 + 1 / (p : ℝ))
  have hQ1 : 1 ≤ Q₀ := one_le_prod₀ fun p _ => by
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith
  -- the Euler product over the primes below `N = ⌈U⌉₊`
  set N := ⌈U⌉₊ with hNdef
  set ν := AbsMoebiusKronecker.nu D with hνdef
  set f : ℕ → ℝ := fun n => (ν n : ℝ) * (n : ℝ)⁻¹ with hfdef
  have hf0 : ∀ n, 0 ≤ f n := fun n => mul_nonneg (by exact_mod_cast hν0 n) (by positivity)
  have hf1 : f 1 = 1 := by simp [hfdef, hmul.map_one]
  have hfmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := fun {m n} hmn => by
    simp only [hfdef, hmul.map_mul_of_coprime hmn, Int.cast_mul, Nat.cast_mul, mul_inv]
    ring
  have hloc := fun (p : ℕ) (hp : p.Prime) => hasSum_nu_div_pow hfund hp
  have hcases := fun (p : ℕ) (hp : p.Prime) => kroneckerSym_prime_cases (D := D) hp
  have hfsum : ∀ {p : ℕ}, p.Prime → Summable fun n => ‖f (p ^ n)‖ := fun {p} hp => by
    have hs : Summable fun n => f (p ^ n) := by
      by_cases h0 : kroneckerSym D p = 0
      · exact ((hloc p hp).2.1 h0).summable
      · by_cases hm : kroneckerSym D p = -1
        · exact ((hloc p hp).1 hm).summable
        · exact ((hloc p hp).2.2 ((hcases p hp).2 h0 hm)).summable
    simpa only [Real.norm_eq_abs] using summable_abs_iff.2 hs
  obtain ⟨-, hE⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hf1
    hfmul hfsum N
  -- the bound for the Euler product
  have hmemB : ∀ p ∈ N.primesBelow, p.Prime ∧ (p : ℝ) < U := fun p hp => by
    obtain ⟨hpN, hpp⟩ := Nat.mem_primesBelow.1 hp
    exact ⟨hpp, Nat.lt_ceil.1 hpN⟩
  have hEP : ∏ p ∈ N.primesBelow, ∑' n, f (p ^ n) ≤ W * Q₀ := by
    rw [← prod_filter_mul_prod_filter_not N.primesBelow (fun p => kroneckerSym D p = 1)]
    have hsplit : ∏ p ∈ N.primesBelow.filter (fun p => kroneckerSym D p = 1), ∑' n, f (p ^ n) ≤
        W := by
      have hc : (N.primesBelow.filter (fun p => kroneckerSym D p = 1)).card ≤ 1 := by
        rw [card_le_one]
        intro p hp q hq
        obtain ⟨hpB, hp1⟩ := mem_filter.1 hp
        obtain ⟨hqB, hq1⟩ := mem_filter.1 hq
        exact L1 p q (hmemB p hpB).1 (hmemB q hqB).1 (hmemB p hpB).2.le (hmemB q hqB).2.le hp1 hq1
      rcases card_le_one_iff_subset_singleton.1 hc with ⟨p₀, hp₀⟩
      rcases subset_singleton_iff.1 hp₀ with he | he
      · rw [he, prod_empty]; exact hW1
      · have hmem : p₀ ∈ N.primesBelow.filter (fun p => kroneckerSym D p = 1) := by
          rw [he]; exact mem_singleton_self p₀
        obtain ⟨hpB, hp1⟩ := mem_filter.1 hmem
        have hpp := (hmemB p₀ hpB).1
        rw [he, prod_singleton, ((hloc p₀ hpp).2.2 hp1).tsum_eq]
        have hVp : V ≤ p₀ := L2 p₀ hpp hp1
        exact (ratio_mono (by positivity) (inv_anti₀ (by linarith) hVp) hVi1).1
    have hrest : ∏ p ∈ N.primesBelow.filter (fun p => ¬ kroneckerSym D p = 1), ∑' n, f (p ^ n) ≤
        Q₀ := by
      set S := N.primesBelow.filter (fun p => ¬ kroneckerSym D p = 1)
      have hle : ∀ p ∈ S, ∑' n, f (p ^ n) ≤ if p ∈ Pd then 1 + 1 / (p : ℝ) else 1 := by
        intro p hp
        obtain ⟨hpB, hp1⟩ := mem_filter.1 hp
        obtain ⟨hpp, hpU⟩ := hmemB p hpB
        by_cases h0 : kroneckerSym D p = 0
        · have hpd : p ∈ Pd := by
            rw [hPddef, mem_erase, Nat.mem_primeFactors]
            refine ⟨fun he => ?_, hpp, ?_, by omega⟩
            · rw [he] at hpU; linarith
            · have := (hcases p hpp).1.1 h0
              rw [hDdef, Int.dvd_neg] at this
              exact_mod_cast this
          rw [((hloc p hpp).2.1 h0).tsum_eq]; simp only [hpd, ↓reduceIte, one_div]; exact le_rfl
        · have hm : kroneckerSym D p = -1 := by
            by_contra hm; exact hp1 ((hcases p hpp).2 h0 hm)
          rw [((hloc p hpp).1 hm).tsum_eq]
          split_ifs
          · have : 0 ≤ 1 / (p : ℝ) := by positivity
            linarith
          · exact le_rfl
      calc ∏ p ∈ S, ∑' n, f (p ^ n) ≤ ∏ p ∈ S, (if p ∈ Pd then 1 + 1 / (p : ℝ) else 1) :=
            prod_le_prod₀ (fun p _ => tsum_nonneg fun n => hf0 _) hle
        _ = ∏ p ∈ S ∩ Pd, (1 + 1 / (p : ℝ)) := prod_ite_mem S Pd _
        _ ≤ Q₀ := prod_one_add_inv_mono inter_subset_right
    have h0 : 0 ≤ ∏ p ∈ N.primesBelow.filter (fun p => ¬ kroneckerSym D p = 1),
        ∑' n, f (p ^ n) := prod_nonneg fun p _ => tsum_nonneg fun n => hf0 _
    calc _ ≤ W * ∏ p ∈ N.primesBelow.filter (fun p => ¬ kroneckerSym D p = 1),
          ∑' n, f (p ^ n) := mul_le_mul_of_nonneg_right hsplit h0
      _ ≤ W * Q₀ := mul_le_mul_of_nonneg_left hrest (by linarith)
  -- splitting the sum by smoothness of `a(q)`
  rw [← sum_filter_add_sum_filter_not R (fun q => q.1.toNat ∈ N.smoothNumbers)]
  have hS1 : ∑ q ∈ R.filter (fun q => ¬ q.1.toNat ∈ N.smoothNumbers), ((q.1 : ℝ))⁻¹ ≤
      h * U⁻¹ := by
    calc ∑ q ∈ R.filter (fun q => ¬ q.1.toNat ∈ N.smoothNumbers), ((q.1 : ℝ))⁻¹
        ≤ ∑ q ∈ R.filter (fun q => ¬ q.1.toNat ∈ N.smoothNumbers), U⁻¹ := by
          refine sum_le_sum fun q hq => ?_
          obtain ⟨hqR, hns⟩ := mem_filter.1 hq
          have hpos := hRpos q hqR
          have hne : q.1.toNat ≠ 0 := by omega
          rw [Nat.mem_smoothNumbers] at hns
          push Not at hns
          obtain ⟨p, hp, hNp⟩ := hns hne
          have hpn : p ≤ q.1.toNat := Nat.le_of_mem_primeFactorsList hp
          have hUq : U ≤ (q.1 : ℝ) := by
            have h1 : U ≤ (N : ℝ) := Nat.le_ceil U
            have h2 : (N : ℝ) ≤ (q.1.toNat : ℝ) := by exact_mod_cast hNp.trans hpn
            have h3 : ((q.1.toNat : ℕ) : ℝ) = (q.1 : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg hpos.le
            linarith
          exact inv_anti₀ hU0 hUq
      _ = (R.filter (fun q => ¬ q.1.toNat ∈ N.smoothNumbers)).card * U⁻¹ := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ h * U⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← hcard]
          exact_mod_cast card_filter_le _ _
  have hS2 : ∑ q ∈ R.filter (fun q => q.1.toNat ∈ N.smoothNumbers), ((q.1 : ℝ))⁻¹ ≤ W * Q₀ := by
    set R₂ := R.filter (fun q => q.1.toNat ∈ N.smoothNumbers)
    set T := R₂.image (fun q => q.1.toNat)
    rw [← sum_fiberwise_of_maps_to (t := T) (g := fun q => q.1.toNat)
      (fun q hq => mem_image_of_mem _ hq)]
    have hfib : ∀ n ∈ T, ∑ q ∈ R₂.filter (fun q => q.1.toNat = n), ((q.1 : ℝ))⁻¹ ≤ f n := by
      intro n hn
      have hcongr : ∀ q ∈ R₂.filter (fun q => q.1.toNat = n), ((q.1 : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
        intro q hq
        obtain ⟨hq2, hqn⟩ := mem_filter.1 hq
        have hpos := hRpos q (mem_filter.1 hq2).1
        rw [← hqn]
        congr 1
        exact_mod_cast (Int.toNat_of_nonneg hpos.le).symm
      rw [sum_congr rfl hcongr, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hsub : R₂.filter (fun q => q.1.toNat = n) ⊆ R.filter (fun q => q.1 = (n : ℤ)) := by
        intro q hq
        obtain ⟨hq2, hqn⟩ := mem_filter.1 hq
        have hqR := (mem_filter.1 hq2).1
        refine mem_filter.2 ⟨hqR, ?_⟩
        rw [← hqn]
        exact (Int.toNat_of_nonneg (hRpos q hqR).le).symm
      have hfirst : ((R.filter (fun q => q.1 = (n : ℤ))).card : ℝ) ≤ (ν n : ℝ) := by
        rw [hνdef, ← hB n, reducedFormsCoeffs, reducedFormsFirstCoeffs, ← sum_boole]
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      exact (by exact_mod_cast card_le_card hsub : ((R₂.filter (fun q => q.1.toNat = n)).card :
        ℝ) ≤ (R.filter (fun q => q.1 = (n : ℤ))).card).trans hfirst
    have hTs : ∀ n ∈ T, n ∈ N.smoothNumbers := fun n hn => by
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hn
      exact (mem_filter.1 hq).2
    calc ∑ n ∈ T, ∑ q ∈ R₂.filter (fun q => q.1.toNat = n), ((q.1 : ℝ))⁻¹ ≤ ∑ n ∈ T, f n :=
          sum_le_sum hfib
      _ = ∑ m ∈ T.subtype (· ∈ N.smoothNumbers), f m := (sum_subtype_of_mem f hTs).symm
      _ ≤ ∏ p ∈ N.primesBelow, ∑' n, f (p ^ n) := sum_le_hasSum _ (fun m _ => hf0 m) hE
      _ ≤ W * Q₀ := hEP
  -- conclusion
  have hWQ : 1 ≤ W * Q₀ := by nlinarith
  have hhU : 0 ≤ (h : ℝ) / U := by positivity
  calc ∑ q ∈ R.filter (fun q => q.1.toNat ∈ N.smoothNumbers), ((q.1 : ℝ))⁻¹ +
        ∑ q ∈ R.filter (fun q => ¬ q.1.toNat ∈ N.smoothNumbers), ((q.1 : ℝ))⁻¹
      ≤ W * Q₀ + (h : ℝ) / U := by rw [div_eq_mul_inv]; linarith
    _ ≤ W * Q₀ + (h : ℝ) / U * (W * Q₀) := by nlinarith
    _ = _ := by simp only [hWdef]; ring

end OesterleFundamentalIdentity
end MetaMathlibExt
