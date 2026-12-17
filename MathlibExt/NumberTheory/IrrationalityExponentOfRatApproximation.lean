/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.EReal.Operations
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
public import Mathlib.Order.LiminfLimsup
import Mathlib.RingTheory.Algebraic.Basic
import MathlibExt.NumberTheory.ThueSiegelRoth

/-!
# Irrationality exponents from good rational approximations

Let `β ≥ 1` and `k ≥ 2` be natural numbers and let `ω` and `q` be sequences of natural numbers
with `ω n > 0` for every `n`. A real number `x` with rational approximations `r` such that
`r.den = q (k * n) ≥ k * n` and `0 < |x - r| ≤ 2^β / (ω n · r.den^(2 + β))` for every `n ≥ 1` is
Liouville with every exponent below `2 + β + L`, where `L` is the extended-real limit superior of
`ln ω n / ln q (k * n)`, and it is transcendental by the Thue–Siegel–Roth theorem. The two-step
and three-step continued fraction patterns of Ayadi, Ben Bechir and Saadaoui have such
approximations, with `k = 2` and `k = 3`.
-/

namespace MetaMathlibExt

open Filter

/-- **Irrationality exponent from good rational approximations.** Let `β ≥ 1` and `k ≥ 2` be
natural numbers, let `ω` and `q` be sequences of natural numbers with `ω n > 0` for every `n`, and
let `x` be real such that for every `n ≥ 1` some rational `r` has `r.den = q (k * n)`,
`k * n ≤ r.den` and `0 < |x - r| ≤ 2^β / (ω n · r.den^(2 + β))`. Let `L` be the extended-real
limit superior of `ln ω n / ln q (k * n)` as `n → ∞`. Then `x` is Liouville with exponent `p` for
every real `p < 2 + β + L`, `2 + β ≤ 2 + β + L`, and `x` is transcendental.

Source: derived here from the argument of Ayadi, Ben Bechir and Saadaoui, *Continued Fractions
with Predictable Patterns and Transcendental Numbers*, Journal of Integer Sequences 28 (2025),
Article 25.1.4, Theorems 3 and 9, and the Thue–Siegel–Roth theorem. -/
public theorem irrationalityExponent_of_exists_rat_approximation (β : ℕ) (hβ : 1 ≤ β) (k : ℕ)
    (hk : 2 ≤ k) (ω q : ℕ → ℕ) (hω : ∀ n, 0 < ω n) (x : ℝ)
    (happrox : ∀ n, 1 ≤ n → ∃ r : ℚ, r.den = q (k * n) ∧ k * n ≤ r.den ∧
      0 < |x - (r : ℝ)| ∧
      |x - (r : ℝ)| ≤ (2 : ℝ) ^ β / ((ω n : ℝ) * (r.den : ℝ) ^ (2 + β))) :
    let L : EReal := Filter.limsup (fun n : ℕ =>
      ((Real.log (ω n) / Real.log (q (k * n)) : ℝ) : EReal)) Filter.atTop
    (∀ p : ℝ, (p : EReal) < 2 + β + L → LiouvilleWith p x) ∧
      (2 + β : EReal) ≤ 2 + β + L ∧ Transcendental ℤ x := by
  intro L
  have hL : 0 ≤ L := by
    refine le_limsup_of_frequently_le
      (((eventually_ge_atTop (1 : ℕ)).mono fun n hn => ?_).frequently)
    obtain ⟨r, hr, -, -⟩ := happrox n hn
    apply EReal.coe_nonneg.mpr
    apply div_nonneg <;> apply Real.log_nonneg
    · exact_mod_cast hω n
    · rw [← hr]
      exact_mod_cast r.pos
  have hbase : (2 + β : EReal) ≤ 2 + β + L := by
    simpa using add_le_add_right hL (2 + β)
  have hrat (p : ℝ) (hp : (p : EReal) < 2 + β + L) (K : ℕ) :
      ∃ r : ℚ, K ≤ r.den ∧ 0 < |x - (r : ℝ)| ∧
        |x - (r : ℝ)| < (2 : ℝ) ^ β / (r.den : ℝ) ^ p := by
    -- Work below the limsup in `EReal`, including when the limsup is infinite.
    have hlt : ((p - (2 + (β : ℝ)) : ℝ) : EReal) < L := by
      rw [EReal.coe_sub]
      apply EReal.sub_lt_of_lt_add
      rwa [add_comm L]
    have hfreq := frequently_lt_of_lt_limsup (u := fun n : ℕ =>
      ((Real.log (ω n) / Real.log (q (k * n)) : ℝ) : EReal)) (f := atTop) (h := hlt)
    obtain ⟨n, hn, hratio⟩ := frequently_atTop.1 hfreq (max K 1)
    have hn₁ : 1 ≤ n := (le_max_right _ _).trans hn
    obtain ⟨r, hr, hgrow, hne, herr⟩ := happrox n hn₁
    have hratioReal := EReal.coe_lt_coe_iff.mp hratio
    rw [← hr] at hratioReal
    have hden : (1 : ℝ) < r.den := by
      exact_mod_cast (show 1 < r.den from
        (lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul hk hn₁) : 1 < k * n).trans_le hgrow)
    have hpos : (0 : ℝ) < r.den := zero_lt_one.trans hden
    have hw : (0 : ℝ) < ω n := by exact_mod_cast hω n
    have hpow : (r.den : ℝ) ^ (p - (2 + (β : ℝ))) < ω n :=
      (Real.rpow_lt_iff_lt_log hpos hw).2 ((lt_div_iff₀ (Real.log_pos hden)).1 hratioReal)
    have hbound : (r.den : ℝ) ^ p < (ω n : ℝ) * (r.den : ℝ) ^ (2 + β) := calc
      _ = (r.den : ℝ) ^ (p - (2 + (β : ℝ))) * (r.den : ℝ) ^ (2 + β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
        push_cast
        ring_nf
      _ < _ := mul_lt_mul_of_pos_right hpow (by positivity)
    have hK : K ≤ r.den :=
      ((le_max_left _ _).trans hn).trans ((Nat.le_mul_of_pos_left n (by omega)).trans hgrow)
    refine ⟨r, hK, hne, herr.trans_lt ?_⟩
    exact div_lt_div_of_pos_left (by positivity) (by positivity) hbound
  have happrox (p : ℝ) (hp : (p : EReal) < 2 + β + L) : LiouvilleWith p x := by
    refine ⟨(2 : ℝ) ^ β, frequently_atTop.2 fun K => ?_⟩
    obtain ⟨r, hr, hne, herr⟩ := hrat p hp K
    have hne' : x ≠ (r : ℝ) := sub_ne_zero.mp (abs_pos.mp hne)
    refine ⟨r.den, hr, r.num, ?_, ?_⟩
    · simpa only [Rat.cast_def] using hne'
    · simpa only [Rat.cast_def] using herr
  refine ⟨happrox, hbase, ?_⟩
  have hp : ((5 / 2 : ℝ) : EReal) < 2 + β + L := by
    apply lt_of_lt_of_le _ hbase
    change ((5 / 2 : ℝ) : EReal) < ((2 + (β : ℝ) : ℝ) : EReal)
    have hβ' : (1 : ℝ) ≤ β := by exact_mod_cast hβ
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hirr : Irrational x := (happrox _ hp).irrational (by norm_num)
  intro halgInt
  have halg : IsAlgebraic ℚ x := halgInt.extendScalars (by
    intro a b hab
    exact_mod_cast hab)
  let e : ℝ := 1 / 4
  let S : Set ℚ := {r | |x - (r : ℝ)| < 1 / (r.den : ℝ) ^ (2 + e)}
  have hS : S.Finite :=
    MathlibExt.NumberTheory.ThueSiegelRothWanted.thue_siegel_roth x halg hirr e (by norm_num [e])
  obtain ⟨N, hN⟩ := (hS.image Rat.den).bddAbove
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [e])).comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hpow.eventually (eventually_ge_atTop ((2 : ℝ) ^ β)))
  obtain ⟨r, hr, -, herr⟩ := hrat _ hp (max (N + 1) K)
  have hrK := hK r.den ((le_max_right _ _).trans hr)
  have hpos : (0 : ℝ) < r.den := by positivity
  have hrS : r ∈ S := by
    apply herr.trans_le
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ (r.den : ℝ) ^ e * (r.den : ℝ) ^ (2 + e) := by gcongr
      _ = (r.den : ℝ) ^ (5 / 2 : ℝ) := by rw [← Real.rpow_add hpos]; norm_num [e]
  have hle := hN (Set.mem_image_of_mem Rat.den hrS)
  exact (lt_of_lt_of_le (Nat.lt_succ_self N) ((le_max_left _ _).trans hr)).not_ge hle

end MetaMathlibExt
