/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleSmallCoefficientSum
public import MathlibExt.NumberTheory.LSeries.OesterleParameter
public import MathlibExt.NumberTheory.LSeries.QuadraticZetaQuotientCoefficients

/-!
# At most one split prime below Oesterlé's `U`

Part 1 of Oesterlé's Lemme 1: given his (1.3.2) for the small coefficients, there is at most one
prime `p ≤ U` with `χ_D(p) = 1`
(`MetaMathlibExt.OesterleFundamentalIdentity.eq_of_kroneckerSym_eq_one_of_le_oesterleU`).
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Finset

-- The local factor `ν(p^a)` at a split prime: `1` for `a = 0`, `2` for `a ≥ 1`.
private def splitWeight (a : ℕ) : ℕ := if a = 0 then 1 else 2

-- `∑_{b ≤ n} w(b) = 2n + 1`.
private lemma sum_range_splitWeight (n : ℕ) :
    ∑ b ∈ range (n + 1), splitWeight b = 2 * n + 1 := by
  induction n with
  | zero => simp [splitWeight]
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp [splitWeight]
    ring

-- `∑_{a + b = k} w(a) w(b) = 4k` for `k ≥ 1`.
private lemma sum_antidiagonal_splitWeight (n : ℕ) :
    ∑ x ∈ antidiagonal (n + 1), splitWeight x.1 * splitWeight x.2 = 4 * (n + 1) := by
  rw [Finset.Nat.sum_antidiagonal_succ]
  have h1 : ∀ x ∈ antidiagonal n, splitWeight (x.1 + 1) * splitWeight x.2 =
      2 * splitWeight x.2 := fun x _ => by simp [splitWeight]
  have h2 : ∑ x ∈ antidiagonal n, splitWeight x.2 = 2 * n + 1 := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact sum_range_splitWeight n
  rw [sum_congr rfl h1, ← mul_sum, h2]
  simp [splitWeight]
  ring

-- `∑_{a + b ≤ m} w(a) w(b) = 2m² + 2m + 1`.
private lemma sum_splitWeight (m : ℕ) :
    ∑ k ∈ range (m + 1), ∑ x ∈ antidiagonal k, splitWeight x.1 * splitWeight x.2 =
      2 * m ^ 2 + 2 * m + 1 := by
  induction m with
  | zero => simp [splitWeight]
  | succ m ih =>
    rw [sum_range_succ, ih, sum_antidiagonal_splitWeight]
    ring


-- `(p^a q^b).factorization p = a` for distinct primes `p`, `q`.
private lemma factorization_pow_mul_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a b : ℕ) : (p ^ a * q ^ b).factorization p = a := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    Nat.factorization_pow, Nat.factorization_pow, hp.factorization, hq.factorization]
  simp [hpq.symm]

/-- **At most one split prime below `U`.** Let `D` be a fundamental imaginary quadratic
discriminant with `|D| > 4`, let `h = h(D)` be its class number, `U = (√|D|/2)^{1/m}` Oesterlé's
parameter (`oesterleU`), `b_n` the coefficients of the reduced-forms series
`B(s) = ∑_{q ∈ Q^{réd}} (a(q)^{-s} + ∑_{(m, k), k ≥ 1, (m, k) = 1} q(m, k)^{-s})`
(`reducedFormsCoeffs`) and `ν_n` the coefficients of `ζ_K(s)/ζ(2s) = ∑ |μ(n)| n^{-s} · L(χ_D, s)`
(`AbsMoebiusKronecker.nu`). Assume `b_n = ν_n` for `n ≤ √|D|/2` (Oesterlé's (1.3.2)). Then there
is at most one prime `p ≤ U` with `χ_D(p) = 1`.

If `p ≠ q` were two such primes, the numbers `p^a q^b` with `a + b ≤ m' = ⌊m⌋` are distinct, at
most `U^{m'} ≤ √|D|/2`, and `ν_{p^a q^b} = ν_{p^a} ν_{q^b}` with `ν_{p^a} = 2` for `a ≥ 1`; so
`∑_{n ≤ √|D|/2} ν_n ≥ 2m'² + 2m' + 1 > h`, contradicting `∑_{n ≤ √|D|/2} b_n ≤ h`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, Lemme 1, part 1 (p. 318), using §1.4 b)
(p. 312). -/
theorem eq_of_kroneckerSym_eq_one_of_le_oesterleU {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D)
    (hd : 4 < D.natAbs)
    (hB : ∀ n : ℕ, (n : ℝ) ≤ √(D.natAbs : ℝ) / 2 →
      reducedFormsCoeffs (reducedFormsOfDiscriminant D) n = (AbsMoebiusKronecker.nu D n : ℝ))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpU : (p : ℝ) ≤ oesterleU D.natAbs (gaussClassNumber D))
    (hqU : (q : ℝ) ≤ oesterleU D.natAbs (gaussClassNumber D))
    (hχp : kroneckerSym D p = 1) (hχq : kroneckerSym D q = 1) : p = q := by
  by_contra hpq
  set d := D.natAbs
  set h := gaussClassNumber D
  set U := oesterleU d h
  have hd' : (4 : ℝ) < d := by exact_mod_cast hd
  have hs : 1 < √(d : ℝ) / 2 := by
    rw [lt_div_iff₀ (by norm_num), one_mul, Real.lt_sqrt (by norm_num)]
    linarith
  -- `m ≥ 1` and `U > 1`
  have hM1 : 1 ≤ oesterleM h := by
    unfold oesterleM
    split_ifs
    · norm_num
    · unfold oesterleMNat
      exact_mod_cast (Nat.find_spec (⟨h + 1, by omega, by nlinarith⟩ :
        ∃ m : ℕ, 1 ≤ m ∧ h ≤ 2 * (m ^ 2 + m))).1
  have hU1 : 1 < U := Real.one_lt_rpow hs (one_div_pos.2 (by linarith))
  -- the exponent `m'`
  set m' := if h = 0 then 0 else ⌊oesterleM h⌋₊
  have hm' : h < 2 * m' ^ 2 + 2 * m' + 1 ∧ U ^ m' ≤ √(d : ℝ) / 2 := by
    simp only [m']
    split_ifs with h0
    · rw [h0]; exact ⟨by norm_num, by rw [pow_zero]; linarith⟩
    · obtain ⟨-, h2, h3, -⟩ := oesterleM_spec (Nat.pos_of_ne_zero h0)
      exact ⟨h2, (h3 d hd).2⟩
  -- the coefficients `ν`
  have hfund : IsFundamentalDiscriminant D := hD.2
  obtain ⟨hmul, hpow, -, -⟩ := absMoebius_mul_kroneckerSym_values_hasProd hfund
  have hνp : ∀ {r : ℕ}, r.Prime → kroneckerSym D r = 1 → ∀ a : ℕ,
      AbsMoebiusKronecker.nu D (r ^ a) = splitWeight a := fun {r} hr hχ a => by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [splitWeight, hmul.map_one]
    · rw [hpow r hr a ha, hχ]
      simp [splitWeight, ha.ne']
  have hcop : ∀ a b : ℕ, Nat.Coprime (p ^ a) (q ^ b) := fun a b =>
    Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).2 hpq)
  -- the set of pairs `(a, b)` with `a + b ≤ m'`
  set PS := (range (m' + 1)).biUnion fun k => antidiagonal k
  have hdisj : Set.PairwiseDisjoint (↑(range (m' + 1))) fun k : ℕ => antidiagonal k := by
    intro k _ l _ hkl
    rw [Function.onFun, disjoint_left]
    intro x hxk hxl
    rw [mem_antidiagonal] at hxk hxl
    exact hkl (hxk.symm.trans hxl)
  have hPS : ∀ x ∈ PS, x.1 + x.2 ≤ m' := fun x hx => by
    obtain ⟨k, hk, hx⟩ := mem_biUnion.1 hx
    rw [mem_antidiagonal] at hx
    rw [mem_range] at hk
    omega
  set g : ℕ × ℕ → ℕ := fun x => p ^ x.1 * q ^ x.2
  have hinj : Set.InjOn g ↑PS := fun x _ y _ hxy => by
    have h1 := congrArg (fun n => n.factorization p) hxy
    have h2 := congrArg (fun n => n.factorization q) hxy
    simp only [g, factorization_pow_mul_pow hp hq hpq] at h1
    simp only [g] at h2
    rw [mul_comm, mul_comm (p ^ y.1), factorization_pow_mul_pow hq hp (Ne.symm hpq),
      factorization_pow_mul_pow hq hp (Ne.symm hpq)] at h2
    exact Prod.ext h1 h2
  -- every `p^a q^b` is at most `√d/2`
  set N := ⌊√(d : ℝ) / 2⌋₊
  have hgle : ∀ x ∈ PS, ((g x : ℕ) : ℝ) ≤ √(d : ℝ) / 2 := fun x hx => by
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc ((g x : ℕ) : ℝ) = (p : ℝ) ^ x.1 * (q : ℝ) ^ x.2 := by simp [g]
      _ ≤ U ^ x.1 * U ^ x.2 := mul_le_mul (pow_le_pow_left₀ hp0 hpU _)
          (pow_le_pow_left₀ hq0 hqU _) (by positivity) (by positivity)
      _ = U ^ (x.1 + x.2) := (pow_add _ _ _).symm
      _ ≤ U ^ m' := pow_le_pow_right₀ hU1.le (hPS x hx)
      _ ≤ √(d : ℝ) / 2 := hm'.2
  have hsub : PS.image g ⊆ range (N + 1) := fun n hn => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hn
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (hgle x hx)))
  -- the small-coefficient bound
  have habs : √|((D : ℤ) : ℝ)| / 2 = √(d : ℝ) / 2 := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have hosc := sum_reducedFormsCoeffs_le_gaussClassNumber hD (by
      rintro rfl; norm_num [d] at hd) (N := N)
      (by rw [habs]; exact Nat.floor_le (by positivity))
  have hb0 : ∀ n, 0 ≤ reducedFormsCoeffs (reducedFormsOfDiscriminant D) n := fun n => by
    unfold reducedFormsCoeffs reducedFormsFirstCoeffs
    refine add_nonneg (sum_nonneg fun _ _ => ?_) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    split_ifs <;> norm_num
  have hcount : (2 * m' ^ 2 + 2 * m' + 1 : ℝ) ≤
      ∑ n ∈ range (N + 1), reducedFormsCoeffs (reducedFormsOfDiscriminant D) n := by
    calc (2 * m' ^ 2 + 2 * m' + 1 : ℝ)
        = ∑ x ∈ PS, ((splitWeight x.1 * splitWeight x.2 : ℕ) : ℝ) := by
          rw [← Nat.cast_sum, sum_biUnion hdisj, sum_splitWeight]; push_cast; ring
      _ = ∑ x ∈ PS, (AbsMoebiusKronecker.nu D (g x) : ℝ) := by
          refine sum_congr rfl fun x _ => ?_
          simp only [g]
          rw [hmul.map_mul_of_coprime (hcop x.1 x.2), hνp hp hχp, hνp hq hχq]
          push_cast; ring
      _ = ∑ n ∈ PS.image g, (AbsMoebiusKronecker.nu D n : ℝ) := by
          rw [sum_image fun x hx y hy hxy => hinj hx hy hxy]
      _ = ∑ n ∈ PS.image g, reducedFormsCoeffs (reducedFormsOfDiscriminant D) n := by
          refine sum_congr rfl fun n hn => ?_
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hn
          exact (hB _ (hgle x hx)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hb0 n
  have : (h : ℝ) < 2 * m' ^ 2 + 2 * m' + 1 := by exact_mod_cast hm'.1
  linarith

end OesterleFundamentalIdentity
end MetaMathlibExt
