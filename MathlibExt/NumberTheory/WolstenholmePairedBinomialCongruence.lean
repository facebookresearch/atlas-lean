/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Binomial
public import MathlibExt.NumberTheory.HigherOrderHarmonic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Wolstenholme

/-!
# Paired binomial products modulo the seventh power of a prime

The two shifted binomial coefficients pair into quadratic factors. Newton's identities
then express the first coefficients in terms of harmonic numbers. For a prime `p ≥ 11` and
`t : ℕ`, pairing the factors indexed by `j` and `p - j` in `binom(tp, p)` gives the three
harmonic congruences modulo `p⁵`, `p⁶` and `p⁷` (with `t = 0` immediate).

## References

* Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial Coefficients*,
  INTEGERS 26 (2026), Article A32, Theorem 10 and its proof, pp. 23–24, and Theorem 13.
  https://math.colgate.edu/~integers/aa32/aa32.pdf
* Julian Rosen, *Multiple harmonic sums and Wolstenholme's theorem*, International Journal of
  Number Theory 9 (2013), no. 8, pp. 2033–2052. Cited by Kehila for the congruences modulo
  `p⁷` and `p⁵`. The proof here obtains them by pairing factors.
* Walid Kehila, *Some congruences for generalized harmonic numbers and binomial coefficients with
  roots of unity*, Indian Journal of Pure and Applied Mathematics 52 (2021), pp. 467–478.
  Cited for the degree-two harmonic identity and the congruence modulo `p⁵`.
* M. Bayat, *A generalization of Wolstenholme's theorem*, American Mathematical Monthly 104
  (1997), pp. 557–560. Cited for the divisibility of the first harmonic sums; here it follows
  from the paired sums and finite-field power sums.
-/

namespace MetaMathlibExt

open Finset
open MathlibExt.NumberTheory.Wolstenholme (sum_Ico_pair)

private lemma choose_sub_one_eq_prod (z : ℤ) (n : ℕ) :
    ((Ring.choose (z - 1) n : ℤ) : ℚ) =
      (∏ j ∈ Icc 1 n, ((z : ℚ) - j)) / n.factorial := by
  change (Int.castRingHom ℚ) (Ring.choose (z - 1) n) = _
  rw [Ring.map_choose, Ring.choose_eq_smul, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  change (descPochhammer ℤ n).smeval ((↑(z - 1) : ℚ)) / _ = _
  push_cast
  congr 1
  rw [← Polynomial.eval₂_smulOneHom_eq_smeval, Polynomial.eval₂_eq_eval_map,
    descPochhammer_map, descPochhammer_eval_eq_prod_range,
    ← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  exact prod_congr rfl fun j _ => by push_cast; ring

private lemma prod_Icc_reflect {M : Type*} [CommMonoid M] {p : ℕ} (hp : 0 < p)
    (f : ℕ → M) :
    (∏ j ∈ Icc 1 (p - 1), f (p - j)) = ∏ j ∈ Icc 1 (p - 1), f j := by
  simp only [← Ico_add_one_right_eq_Icc, show p - 1 + 1 = p by omega]
  rw [prod_Ico_reflect f 1 (Nat.le_succ p), Nat.add_sub_cancel, show p + 1 - p = 1 by omega]

private lemma prod_Icc_natCast (n : ℕ) : (∏ j ∈ Icc 1 n, (j : ℚ)) = (n.factorial : ℚ) := by
  rw [← Ico_add_one_right_eq_Icc, ← Nat.cast_prod, prod_Ico_id_eq_factorial]

private lemma paired_choose_eq_prod (p : ℕ) (α : ℤ) (hp : p.Prime) (hp11 : 11 ≤ p) :
    ((Ring.choose (α * p - 1) (p - 1) : ℤ) : ℚ) *
      ((Ring.choose ((α + 1) * p - 1) (p - 1) : ℤ) : ℚ) =
        ∏ j ∈ Icc 1 (p - 1), (1 - ((α : ℚ) * p) ^ 2 * ((j : ℚ) ^ 2)⁻¹) := by
  have hpodd := hp.odd_of_ne_two (by omega : p ≠ 2)
  have heven : Even (p - 1) := by obtain ⟨k, hk⟩ := hpodd; exact ⟨k, by omega⟩
  rw [choose_sub_one_eq_prod, choose_sub_one_eq_prod]
  push_cast
  rw [← prod_Icc_reflect hp.pos (fun j => ((α : ℚ) + 1) * p - j), div_mul_div_comm,
    ← prod_mul_distrib, ← prod_Icc_natCast, ← prod_mul_distrib, ← prod_div_distrib]
  calc
    _ = ∏ j ∈ Icc 1 (p - 1), (-1) * (1 - ((α : ℚ) * p) ^ 2 * ((j : ℚ) ^ 2)⁻¹) := by
      apply prod_congr rfl
      intro j hj
      have hj' := mem_Icc.mp hj
      rw [Nat.cast_sub (by omega : j ≤ p)]
      have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      field_simp
      ring
    _ = _ := by
      rw [prod_mul_distrib, prod_const, Nat.card_Icc]
      have hn : p - 1 + 1 - 1 = p - 1 := by omega
      rw [hn, heven.neg_one_pow, one_mul]

private lemma prod_one_add_mul_eq_sum_esymm {ι R : Type*} [Fintype ι] [CommRing R]
    (f : ι → R) (x : R) :
    (∏ i, (1 + x * f i)) =
      ∑ k ∈ range (Fintype.card ι + 1), x ^ k * (univ.val.map f).esymm k := by
  classical
  rw [prod_one_add, powerset_card_biUnion,
    sum_biUnion ((pairwise_disjoint_powersetCard _).set_pairwise _), card_univ]
  refine sum_congr rfl fun k _ => ?_
  rw [esymm_map_val, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp ht).2]

private lemma two_mul_esymm {ι R : Type*} [Fintype ι] [CommRing R] (f : ι → R) :
    2 * (univ.val.map f).esymm 2 = (∑ i, f i) ^ 2 - ∑ i, f i ^ 2 := by
  classical
  have h := congrArg (MvPolynomial.aeval f : MvPolynomial ι R →ₐ[R] R)
    (MvPolynomial.mul_esymm_eq_sum ι R 2)
  have h₂ : ((antidiagonal 2).filter fun a => a.1 < 2) = {(0, 2), (1, 1)} := by decide
  simp only [h₂, sum_pair (by decide : (0, 2) ≠ (1, 1)), map_add, map_mul, map_natCast, map_pow,
    map_neg, map_one, MvPolynomial.esymm_zero, MvPolynomial.esymm_one, MvPolynomial.psum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, map_sum, MvPolynomial.aeval_X,
    pow_one, pow_zero] at h
  linear_combination h

private lemma three_mul_esymm {ι R : Type*} [Fintype ι] [CommRing R] (f : ι → R) :
    3 * (univ.val.map f).esymm 3 =
      (∑ i, f i ^ 3) - (∑ i, f i) * (∑ i, f i ^ 2) +
        (univ.val.map f).esymm 2 * (∑ i, f i) := by
  classical
  have h := congrArg (MvPolynomial.aeval f : MvPolynomial ι R →ₐ[R] R)
    (MvPolynomial.mul_esymm_eq_sum ι R 3)
  have h₃ : ((antidiagonal 3).filter fun a => a.1 < 3) = {(0, 3), (1, 2), (2, 1)} := by decide
  simp only [h₃, sum_insert (by decide : (0, 3) ∉ ({(1, 2), (2, 1)} : Finset (ℕ × ℕ))),
    sum_pair (by decide : (1, 2) ≠ (2, 1)), map_add, map_mul, map_natCast,
    map_pow, map_neg, map_one,
    MvPolynomial.esymm_zero, MvPolynomial.esymm_one, MvPolynomial.psum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, map_sum, MvPolynomial.aeval_X,
    pow_one, pow_zero] at h
  linear_combination h

private lemma natCast_mul_inv {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (hlt : n < p) :
    (n : ℤ_[p]) * (n : ℤ_[p]).inv = 1 :=
  PadicInt.mul_inv (PadicInt.norm_natCast_eq_one_iff.mpr
    (Nat.coprime_of_lt_prime hn.ne' hlt Fact.out))

private lemma coe_inv_natCast {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (hlt : n < p) :
    ((n : ℤ_[p]).inv : ℚ_[p]) = (n : ℚ_[p])⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  exact congrArg (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) (natCast_mul_inv hn hlt)

private lemma p_dvd_of_toZMod_eq_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (h : PadicInt.toZMod x = 0) : (p : ℤ_[p]) ∣ x := by
  rwa [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
    RingHom.mem_ker]

private lemma sum_inv_pow_zmod_eq_zero {p k : ℕ} [hp : Fact p.Prime]
    (hk : k ≠ 0) (hlt : k < p - 1) :
    ∑ j ∈ Icc 1 (p - 1), ((j : ZMod p) ^ k)⁻¹ = 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hi : range p = insert 0 (Icc 1 (p - 1)) := by
    ext j
    simp only [mem_range, mem_insert, mem_Icc]
    have := hp.out.pos
    omega
  have hsum : (∑ j ∈ range p, ((j : ZMod p) ^ k)⁻¹) = ∑ x : ZMod p, (x ^ k)⁻¹ := by
    refine sum_bij' (fun j _ => (j : ZMod p)) (fun x _ => x.val) ?_ ?_ ?_ ?_ ?_
    · simp
    · exact fun x _ => mem_range.mpr (ZMod.val_lt x)
    · exact fun j hj => ZMod.val_natCast_of_lt (mem_range.mp hj)
    · exact fun x _ => by rw [ZMod.natCast_val, ZMod.cast_id]
    · intros; rfl
  rw [hi, sum_insert (by simp), Nat.cast_zero, zero_pow hk, inv_zero, zero_add] at hsum
  rw [hsum]
  calc
    (∑ x : ZMod p, (x ^ k)⁻¹) = ∑ x : ZMod p, x ^ k := by
      simpa only [Equiv.inv_apply, inv_pow, Function.comp_apply] using
        Equiv.sum_comp (Equiv.inv (ZMod p)) (· ^ k)
    _ = 0 := FiniteField.sum_pow_lt_card_sub_one (ZMod p) k (by simpa only [ZMod.card] using hlt)

private abbrev HarmonicIndex (p : ℕ) := ↥(Icc 1 (p - 1))

private noncomputable def invSquare {p : ℕ} [Fact p.Prime] (j : HarmonicIndex p) : ℤ_[p] :=
  (j.val : ℤ_[p]).inv ^ 2

private noncomputable def invSquareSum (p : ℕ) [Fact p.Prime] (r : ℕ) : ℤ_[p] :=
  ∑ j : HarmonicIndex p, invSquare j ^ r

private lemma coe_invSquare {p : ℕ} [Fact p.Prime] (j : HarmonicIndex p) :
    (invSquare j : ℚ_[p]) = ((j.val : ℚ_[p]) ^ 2)⁻¹ := by
  have hj := mem_Icc.mp j.property
  rw [invSquare, PadicInt.coe_pow, coe_inv_natCast (by omega : 0 < j.val) (by omega : j.val < p),
    inv_pow]

private lemma coe_invSquareSum (p : ℕ) [Fact p.Prime] (r : ℕ) :
    (invSquareSum p r : ℚ_[p]) = (higherHarmonic (p - 1) (2 * r) : ℚ_[p]) := by
  rw [invSquareSum, higherHarmonic_eq_sum, PadicInt.coe_sum, Rat.cast_sum]
  simp only [PadicInt.coe_pow, coe_invSquare, ← inv_pow, ← pow_mul, one_div,
    Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast]
  exact sum_coe_sort _ (fun j : ℕ => (j : ℚ_[p])⁻¹ ^ (2 * r))

private lemma toZMod_inv_natCast {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (hlt : n < p) :
    PadicInt.toZMod (n : ℤ_[p]).inv = (n : ZMod p)⁻¹ := by
  have h := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (natCast_mul_inv hn hlt)
  exact eq_inv_of_mul_eq_one_right (by simpa only [map_mul, map_natCast, map_one] using h)

private lemma toZMod_invSquareSum (p : ℕ) [Fact p.Prime] (r : ℕ) (hr : r ≠ 0)
    (hlt : 2 * r < p - 1) : PadicInt.toZMod (invSquareSum p r) = 0 := by
  have hterm (j : HarmonicIndex p) :
      PadicInt.toZMod (j.val : ℤ_[p]).inv = (j.val : ZMod p)⁻¹ := by
    have hj := mem_Icc.mp j.property
    exact toZMod_inv_natCast (by omega : 0 < j.val) (by omega : j.val < p)
  rw [invSquareSum, map_sum]
  simp only [invSquare, map_pow, hterm, ← pow_mul]
  rw [sum_coe_sort _ (fun j : ℕ => (j : ZMod p)⁻¹ ^ (2 * r))]
  simpa only [← inv_pow] using sum_inv_pow_zmod_eq_zero (by omega) hlt

private lemma rat_congr_of_dvd {p : ℕ} [Fact p.Prime] {q : ℚ} {x : ℤ_[p]} {n : ℕ}
    (hcast : (x : ℚ_[p]) = (q : ℚ_[p])) (hdvd : (p : ℤ_[p]) ^ n ∣ x) :
    q = 0 ∨ (n : ℤ) ≤ padicValRat p q := by
  by_cases hq : q = 0
  · exact Or.inl hq
  have hx : x ≠ 0 := by
    intro h
    apply hq
    apply Rat.cast_injective (α := ℚ_[p])
    simpa only [h, PadicInt.coe_zero, Rat.cast_zero] using hcast.symm
  have hv := (PadicInt.mem_span_pow_iff_le_valuation x hx n).mp
    (Ideal.mem_span_singleton.mpr hdvd)
  right
  rw [← Padic.valuation_ratCast, ← hcast, PadicInt.valuation_coe]
  exact_mod_cast hv

private lemma esymm_one_eq_sum {ι R : Type*} [Fintype ι] [CommRing R] (f : ι → R) :
    (univ.val.map f).esymm 1 = ∑ i, f i := by
  have h := congrArg (MvPolynomial.aeval f : MvPolynomial ι R →ₐ[R] R)
    (MvPolynomial.esymm_one ι R)
  simpa only [MvPolynomial.aeval_esymm_eq_multiset_esymm, map_sum, MvPolynomial.aeval_X] using h

private lemma zmod_natCast_ne_zero {p n : ℕ} (hn : 0 < n) (hlt : n < p) :
    (n : ZMod p) ≠ 0 := fun h =>
  Nat.not_dvd_of_pos_of_lt hn hlt ((ZMod.natCast_eq_zero_iff n p).mp h)

private lemma esymm_dvd_of_toZMod_powerSums_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    {ι : Type*} [Fintype ι] (f : ι → ℤ_[p])
    (h₁ : PadicInt.toZMod (∑ i, f i) = 0)
    (h₂ : PadicInt.toZMod (∑ i, f i ^ 2) = 0)
    (h₃ : PadicInt.toZMod (∑ i, f i ^ 3) = 0) :
    (p : ℤ_[p]) ∣ (univ.val.map f).esymm 1 ∧
      (p : ℤ_[p]) ∣ (univ.val.map f).esymm 2 ∧ (p : ℤ_[p]) ∣ (univ.val.map f).esymm 3 := by
  refine ⟨p_dvd_of_toZMod_eq_zero ((congrArg PadicInt.toZMod (esymm_one_eq_sum f)).trans h₁),
    p_dvd_of_toZMod_eq_zero ?_, p_dvd_of_toZMod_eq_zero ?_⟩
  · have h : (2 : ZMod p) * PadicInt.toZMod ((univ.val.map f).esymm 2) = 0 := by
      simpa only [map_mul, map_sub, map_pow, map_ofNat, h₁, h₂, zero_pow (by decide : 2 ≠ 0),
        sub_zero] using congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (two_mul_esymm f)
    exact (mul_eq_zero.mp h).resolve_left
      (zmod_natCast_ne_zero (n := 2) (by decide) (by omega))
  · have h : (3 : ZMod p) * PadicInt.toZMod ((univ.val.map f).esymm 3) = 0 := by
      simpa only [map_mul, map_add, map_sub, map_ofNat, h₁, h₂, h₃, mul_zero, sub_zero,
        add_zero] using congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (three_mul_esymm f)
    exact (mul_eq_zero.mp h).resolve_left (zmod_natCast_ne_zero (n := 3) (by decide) hp3)

-- If `x` is a multiple of `p²`, only the terms through degree two can survive modulo `p⁷`
-- once the third elementary symmetric sum vanishes modulo `p`.
private lemma prod_sub_quadratic_dvd {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (f : ι → ℤ_[p]) (x : ℤ_[p]) (hx : (p : ℤ_[p]) ^ 2 ∣ x)
    (hc : 4 ≤ Fintype.card ι + 1) (h₃ : (p : ℤ_[p]) ∣ (univ.val.map f).esymm 3) :
    (p : ℤ_[p]) ^ 7 ∣ (∏ i, (1 + x * f i)) -
      (1 + x * (univ.val.map f).esymm 1 + x ^ 2 * (univ.val.map f).esymm 2) := by
  classical
  let E (k : ℕ) := (univ.val.map f).esymm k
  rw [prod_one_add_mul_eq_sum_esymm]
  have hs := sum_range_add (fun k => x ^ k * E k) 4 (Fintype.card ι + 1 - 4)
  rw [Nat.add_sub_of_le hc] at hs
  change (p : ℤ_[p]) ^ 7 ∣ (∑ k ∈ range (Fintype.card ι + 1), x ^ k * E k) - _
  rw [hs]
  have hlow : (∑ k ∈ range 4, x ^ k * E k) = 1 + x * E 1 + x ^ 2 * E 2 + x ^ 3 * E 3 := by
    simp [sum_range_succ, E]
  rw [hlow]
  have htail : (p : ℤ_[p]) ^ 7 ∣
      ∑ i ∈ range (Fintype.card ι + 1 - 4), x ^ (4 + i) * E (4 + i) := by
    apply dvd_sum
    intro i _
    apply dvd_mul_of_dvd_left
    exact (pow_dvd_pow _ (by omega : 7 ≤ 2 * (4 + i))).trans (by
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd hx _)
  have hcubic : (p : ℤ_[p]) ^ 7 ∣ x ^ 3 * E 3 := by
    rw [show (7 : ℕ) = 2 * 3 + 1 by decide, pow_succ, pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hx 3) h₃
  convert dvd_add hcubic htail using 1
  change _ + x ^ 3 * E 3 + _ - (1 + x * E 1 + x ^ 2 * E 2) = _
  ring

private lemma paired_prod_expansion (p : ℕ) [Fact p.Prime] (hp11 : 11 ≤ p) (a : ℤ_[p]) :
    (p : ℤ_[p]) ^ 7 ∣
      (∏ j : HarmonicIndex p, (1 - (a * p) ^ 2 * invSquare j)) -
        (1 - (a * p) ^ 2 * invSquareSum p 1 +
          (a * p) ^ 4 * (2 : ℤ_[p]).inv * (invSquareSum p 1 ^ 2 - invSquareSum p 2)) := by
  classical
  let f : HarmonicIndex p → ℤ_[p] := invSquare
  let E (k : ℕ) := (univ.val.map f).esymm k
  let x : ℤ_[p] := -(a * p) ^ 2
  have hx : (p : ℤ_[p]) ^ 2 ∣ x := ⟨-a ^ 2, by dsimp [x]; ring⟩
  have h₁ : E 1 = invSquareSum p 1 := by
    simpa only [invSquareSum, pow_one] using esymm_one_eq_sum f
  have h₂ : E 2 = (2 : ℤ_[p]).inv * (invSquareSum p 1 ^ 2 - invSquareSum p 2) := by
    have he := two_mul_esymm f
    have hh : (2 : ℤ_[p]) * (2 : ℤ_[p]).inv = 1 :=
      natCast_mul_inv (n := 2) (by decide) (by omega)
    change 2 * E 2 = _ at he
    simp only [invSquareSum, pow_one]
    rw [← he, ← mul_assoc, mul_comm (2 : ℤ_[p]).inv, hh, one_mul]
  have hzero (r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
      PadicInt.toZMod (invSquareSum p r) = 0 :=
    toZMod_invSquareSum p r (by omega) (by omega)
  have h₃ := (esymm_dvd_of_toZMod_powerSums_eq_zero (by omega : 3 < p) f
    (by simpa only [invSquareSum, pow_one] using hzero 1 (by decide) (by decide))
    (hzero 2 (by decide) (by decide)) (hzero 3 (by decide) (by decide))).2.2
  have hc : 4 ≤ Fintype.card (HarmonicIndex p) + 1 := by
    rw [Fintype.card_coe, Nat.card_Icc]
    omega
  have h := prod_sub_quadratic_dvd f x hx hc h₃
  change (p : ℤ_[p]) ^ 7 ∣ (∏ i, (1 + x * f i)) - (1 + x * E 1 + x ^ 2 * E 2) at h
  rw [h₁, h₂] at h
  simpa only [x, f, neg_mul, ← sub_eq_add_neg, even_two.neg_pow, ← pow_mul,
    show 2 * 2 = (4 : ℕ) by decide, mul_assoc] using h

private lemma coe_paired_prod (p : ℕ) [hp : Fact p.Prime] (hp11 : 11 ≤ p) (α : ℤ) :
    ((∏ j : HarmonicIndex p, (1 - ((α : ℤ_[p]) * p) ^ 2 * invSquare j) : ℤ_[p]) : ℚ_[p]) =
      (↑(((Ring.choose (α * p - 1) (p - 1) : ℤ) : ℚ) *
        ((Ring.choose ((α + 1) * p - 1) (p - 1) : ℤ) : ℚ)) : ℚ_[p]) := by
  rw [paired_choose_eq_prod p α hp.out hp11, Rat.cast_prod]
  change PadicInt.Coe.ringHom (∏ j : HarmonicIndex p,
    (1 - ((α : ℤ_[p]) * (p : ℤ_[p])) ^ 2 * invSquare j)) = _
  rw [map_prod]
  change (∏ j : HarmonicIndex p,
    ((1 - ((α : ℤ_[p]) * p) ^ 2 * invSquare j : ℤ_[p]) : ℚ_[p])) = _
  simp only [PadicInt.coe_sub, PadicInt.coe_one, PadicInt.coe_pow, PadicInt.coe_mul,
    PadicInt.coe_intCast, PadicInt.coe_natCast, coe_invSquare, Rat.cast_sub, Rat.cast_one,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_inv]
  exact prod_coe_sort _ (fun j : ℕ => (1 - ((α : ℚ_[p]) * p) ^ 2 * ((j : ℚ_[p]) ^ 2)⁻¹))

private lemma inverse_expansion (p : ℕ) [Fact p.Prime] (hp11 : 11 ≤ p) (B : ℤ_[p])
    (hB : (p : ℤ_[p]) ^ 7 ∣ B - (1 - (p : ℤ_[p]) ^ 2 * invSquareSum p 1 +
      (p : ℤ_[p]) ^ 4 * (2 : ℤ_[p]).inv * (invSquareSum p 1 ^ 2 - invSquareSum p 2))) :
    B * B.inv = 1 ∧ (p : ℤ_[p]) ^ 7 ∣ B.inv - (1 + (p : ℤ_[p]) ^ 2 * invSquareSum p 1 +
      (p : ℤ_[p]) ^ 4 * (2 : ℤ_[p]).inv * (invSquareSum p 1 ^ 2 + invSquareSum p 2)) := by
  let P : ℤ_[p] := p
  let H := invSquareSum p 1
  let J := invSquareSum p 2
  let half := (2 : ℤ_[p]).inv
  let U := P ^ 2 * H
  let V := half * (H ^ 2 - J)
  let W := half * (H ^ 2 + J)
  let D := 1 + U + P ^ 4 * W
  have hh : 2 * half = 1 := natCast_mul_inv (n := 2) (by decide) (by omega)
  have hVW : V + W = H ^ 2 := by
    dsimp [V, W]
    linear_combination H ^ 2 * hh
  have hUsq : U ^ 2 = P ^ 4 * (V + W) := by rw [hVW]; dsimp [U]; ring
  obtain ⟨t, ht⟩ : P ∣ H := p_dvd_of_toZMod_eq_zero
    (toZMod_invSquareSum p 1 (by decide) (by omega))
  have hU : U = P ^ 3 * t := by dsimp only [U]; rw [ht]; ring
  obtain ⟨r, hr⟩ := hB
  have hB' : B = P ^ 7 * r + (1 - U + P ^ 4 * V) := by
    dsimp only [P, U, V, H, J, half]
    rw [sub_eq_iff_eq_add] at hr
    simpa only [mul_assoc] using hr
  have hunit : IsUnit B := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, hB']
    simp [P, U]
  have hmul := PadicInt.mul_inv (PadicInt.isUnit_iff.mp hunit)
  have hprod : P ^ 7 ∣ B * D - 1 := by
    -- The quadratic terms cancel. The cross terms have valuations at least 7 and 8.
    refine ⟨r * D + t * (V - W) + P * V * W, ?_⟩
    dsimp only [D]
    rw [hB']
    linear_combination -hUsq + P ^ 4 * (V - W) * hU
  obtain ⟨e, he⟩ := hprod
  have hdvd : P ^ 7 ∣ B.inv - D := by
    refine ⟨-B.inv * e, ?_⟩
    linear_combination -B.inv * he + D * hmul
  exact ⟨hmul, by simpa only [D, U, W, H, J, P, half, mul_assoc] using hdvd⟩

/-- **Congruences modulo $p^7$ for $\binom{\alpha p - 1}{p - 1} \binom{(\alpha + 1)p - 1}{p - 1}$
and $\binom{2p - 1}{p - 1}^{-1}$.** Let $p \ge 11$ be a prime and let $\alpha$ be an integer. For
an integer $x$ and a natural number $r$ write $\binom{x}{r} = x(x-1)\cdots(x-r+1)/r!$, let
$H_{p-1}^{(r)} = \sum_{j=1}^{p-1} 1/j^r$ be the harmonic number of order $r$, and let $v_p$ be the
$p$-adic valuation on $\mathbb{Q}$. Put
$$
X = \binom{\alpha p - 1}{p - 1} \binom{(\alpha + 1)p - 1}{p - 1} - 1 +
(\alpha p)^2 H_{p-1}^{(2)} - \frac{(\alpha p)^4}{2} \Big(\big(H_{p-1}^{(2)}\big)^2 -
H_{p-1}^{(4)}\Big)
$$
and
$$
Y = \binom{2p - 1}{p - 1}^{-1} - 1 - p^2 H_{p-1}^{(2)} -
\frac{p^4}{2} \Big(\big(H_{p-1}^{(2)}\big)^2 + H_{p-1}^{(4)}\Big).
$$
Then either $X = 0$ or $v_p(X) \ge 7$, and either $Y = 0$ or $v_p(Y) \ge 7$.

The paper allows $\alpha \in \mathbb{Z}_p$; only integers $\alpha$ are covered here.

Source: Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial
Coefficients*, INTEGERS 26 (2026), Article A32, Theorem 13
(`integers-2026-A32-thm-13`). -/
public theorem ringChoose_mul_prime_sub_one_mul_congr (p : ℕ) (α : ℤ) (hp : p.Prime)
    (hp11 : 11 ≤ p) :
    let H2 : ℚ := higherHarmonic (p - 1) 2
    let H4 : ℚ := higherHarmonic (p - 1) 4
    let A : ℚ := α * p
    let L : ℚ := ((Ring.choose (α * p - 1) (p - 1) : ℤ) : ℚ) *
      ((Ring.choose ((α + 1) * p - 1) (p - 1) : ℤ) : ℚ)
    let R : ℚ := ((2 * p - 1).choose (p - 1) : ℚ)⁻¹
    (L - (1 - A ^ 2 * H2 + A ^ 4 / 2 * (H2 ^ 2 - H4)) = 0 ∨
        7 ≤ padicValRat p (L - (1 - A ^ 2 * H2 + A ^ 4 / 2 * (H2 ^ 2 - H4)))) ∧
      (R - (1 + (p : ℚ) ^ 2 * H2 + (p : ℚ) ^ 4 / 2 * (H2 ^ 2 + H4)) = 0 ∨
        7 ≤ padicValRat p (R - (1 + (p : ℚ) ^ 2 * H2 + (p : ℚ) ^ 4 / 2 * (H2 ^ 2 + H4)))) := by
  dsimp only
  have : Fact p.Prime := ⟨hp⟩
  have hhalf : ((2 : ℤ_[p]).inv : ℚ_[p]) = (2 : ℚ_[p])⁻¹ :=
    coe_inv_natCast (n := 2) (by decide) (by omega)
  have h₂ : (invSquareSum p 1 : ℚ_[p]) = (higherHarmonic (p - 1) 2 : ℚ_[p]) :=
    coe_invSquareSum p 1
  have h₄ : (invSquareSum p 2 : ℚ_[p]) = (higherHarmonic (p - 1) 4 : ℚ_[p]) :=
    coe_invSquareSum p 2
  constructor
  · refine rat_congr_of_dvd (n := 7) ?_ (paired_prod_expansion p hp11 (α : ℤ_[p]))
    rw [PadicInt.coe_sub, coe_paired_prod p hp11 α]
    simp only [PadicInt.coe_one, PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul,
      PadicInt.coe_pow, PadicInt.coe_intCast, PadicInt.coe_natCast, h₂, h₄, hhalf,
      div_eq_mul_inv, Rat.cast_sub, Rat.cast_add, Rat.cast_one, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_inv, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_natCast]
  · let B : ℤ_[p] := ((2 * p - 1).choose (p - 1) : ℕ)
    have hB : (∏ j : HarmonicIndex p, (1 - (p : ℤ_[p]) ^ 2 * invSquare j)) = B := by
      apply PadicInt.ext
      have h := coe_paired_prod p hp11 1
      have hleft : (1 : ℤ) * p - 1 = ((p - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one, one_mul]
      have hright : ((1 + 1 : ℤ) * p - 1) = ((2 * p - 1 : ℕ) : ℤ) := by
        have hp' : 1 ≤ 2 * p := by omega
        push_cast [Nat.cast_sub hp']
        ring
      rw [hleft, hright] at h
      simpa only [Int.cast_one, one_mul, Ring.choose_natCast, Int.cast_natCast,
        Nat.choose_self, Nat.cast_one, Rat.cast_natCast, Rat.cast_mul, PadicInt.coe_natCast, B]
        using h
    have hBexp := paired_prod_expansion p hp11 1
    simp only [one_mul, hB] at hBexp
    obtain ⟨hBmul, hdvd⟩ := inverse_expansion p hp11 B hBexp
    have hBinv : (B.inv : ℚ_[p]) = (B : ℚ_[p])⁻¹ :=
      eq_inv_of_mul_eq_one_right (congrArg (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) hBmul)
    refine rat_congr_of_dvd (n := 7) ?_ hdvd
    simp only [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_one,
      PadicInt.coe_pow, PadicInt.coe_natCast, h₂, h₄, hhalf, hBinv, div_eq_mul_inv,
      Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_inv, Rat.cast_natCast, B]

-- For odd `p`, reflection across `p / 2` matches the two halves of `[1, p - 1]`.
private lemma prod_Icc_pair_reflect {M : Type*} [CommMonoid M] {p : ℕ} (hp : Odd p)
    (f : ℕ → M) :
    (∏ j ∈ Icc 1 (p - 1), f j) = ∏ j ∈ Icc 1 (p / 2), f j * f (p - j) := by
  obtain ⟨k, hk⟩ := hp
  simp only [← Ico_add_one_right_eq_Icc, show p - 1 + 1 = p by omega]
  have h := prod_Ico_reflect f 1 (show p / 2 + 1 ≤ p + 1 by omega)
  rw [show p + 1 - (p / 2 + 1) = p / 2 + 1 by omega, Nat.add_sub_cancel] at h
  rw [← prod_Ico_consecutive f (show 1 ≤ p / 2 + 1 by omega) (show p / 2 + 1 ≤ p by omega),
    ← h, prod_mul_distrib]

private abbrev HalfIndex (p : ℕ) := ↥(Icc 1 (p / 2))

private noncomputable def invPair {p : ℕ} [Fact p.Prime] (j : ℕ) : ℤ_[p] :=
  (j : ℤ_[p]).inv * ((p - j : ℕ) : ℤ_[p]).inv

private lemma inv_add_reflect {p j : ℕ} [hp : Fact p.Prime] (hj : 0 < j) (hlt : j < p) :
    (j : ℤ_[p]).inv + ((p - j : ℕ) : ℤ_[p]).inv = (p : ℤ_[p]) * invPair j := by
  have h₁ := natCast_mul_inv hj hlt
  have h₂ := natCast_mul_inv (p := p) (n := p - j) (by omega) (by omega)
  have hsum : (j : ℤ_[p]) + ((p - j : ℕ) : ℤ_[p]) = (p : ℤ_[p]) := by
    exact_mod_cast Nat.add_sub_of_le hlt.le
  dsimp only [invPair]
  linear_combination ((j : ℤ_[p]).inv * ((p - j : ℕ) : ℤ_[p]).inv) * hsum -
    ((p - j : ℕ) : ℤ_[p]).inv * h₁ - (j : ℤ_[p]).inv * h₂

private lemma toZMod_invPair {p j : ℕ} [Fact p.Prime] (hj : 0 < j) (hlt : j < p) :
    PadicInt.toZMod (invPair j) = -((j : ZMod p)⁻¹ ^ 2) := by
  rw [invPair, map_mul, toZMod_inv_natCast hj hlt,
    toZMod_inv_natCast (show 0 < p - j by omega) (show p - j < p by omega),
    Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, inv_neg, mul_neg, sq]

private lemma toZMod_invPair_powerSum (p : ℕ) [hp : Fact p.Prime] (hp11 : 11 ≤ p)
    (r : ℕ) (hr : r ≠ 0) (hlt : 2 * r < p - 1) :
    PadicInt.toZMod (∑ j : HalfIndex p, invPair (p := p) j.val ^ r) = 0 := by
  let f (j : ℕ) := (j : ZMod p)⁻¹ ^ (2 * r)
  have hfull : ∑ j ∈ Icc 1 (p - 1), f j = 0 := by
    simpa only [f, ← inv_pow] using sum_inv_pow_zmod_eq_zero (p := p) (k := 2 * r) (by omega) hlt
  have hsym (j : ℕ) (hj : j ∈ Icc 1 (p / 2)) : f (p - j) = f j := by
    have hjb := mem_Icc.mp hj
    simp only [f, Nat.cast_sub (by omega : j ≤ p), ZMod.natCast_self, zero_sub, inv_neg,
      pow_mul _ 2, neg_sq]
  have hIco : Icc 1 (p - 1) = Ico 1 p := by
    rw [← Ico_add_one_right_eq_Icc, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hmid : (p - 1) / 2 = p / 2 := by
    obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two (by omega : p ≠ 2)
    omega
  rw [hIco, sum_Ico_pair p hp.out (by omega) _ f, Ico_add_one_right_eq_Icc, hmid] at hfull
  have htwo : (2 : ZMod p) * (∑ j ∈ Icc 1 (p / 2), f j) = 0 := by
    rw [mul_sum]
    convert hfull using 1
    exact sum_congr rfl fun j hj => by rw [hsym j hj, two_mul]
  have hhalf := (mul_eq_zero.mp htwo).resolve_left
    (zmod_natCast_ne_zero (n := 2) (by decide) (by omega))
  rw [map_sum, sum_coe_sort _ (fun j => PadicInt.toZMod (invPair (p := p) j ^ r))]
  calc
    _ = ∑ j ∈ Icc 1 (p / 2), (-1 : ZMod p) ^ r * f j := by
      apply sum_congr rfl
      intro j hj
      have hjb := mem_Icc.mp hj
      rw [map_pow, toZMod_invPair (show 0 < j by omega) (show j < p by omega), neg_eq_neg_one_mul,
        mul_pow, ← pow_mul]
    _ = 0 := by rw [← mul_sum, hhalf, mul_zero]

private lemma choose_mul_prime_eq_paired_prod (p t : ℕ) [hp : Fact p.Prime] (hp11 : 11 ≤ p)
    (ht : 0 < t) :
    (((t * p).choose p : ℕ) : ℚ_[p]) =
      t * ∏ j : HalfIndex p,
        (1 + (p : ℚ_[p]) ^ 2 * t * (t - 1) * (invPair (p := p) j.val : ℚ_[p])) := by
  have hp0 := hp.out.pos
  have htp : 1 ≤ t * p := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero ht.ne' hp0.ne')
  have hchoose : ((t * p - 1).choose (p - 1) : ℚ) =
      ∏ j ∈ Icc 1 (p - 1), (1 + ((t : ℚ) - 1) * p / j) := by
    have h := choose_sub_one_eq_prod ((t * p : ℕ) : ℤ) (p - 1)
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub htp, Ring.choose_natCast] at h
    simp only [Int.cast_natCast] at h
    rw [← prod_Icc_reflect hp0 (fun j => ((t * p : ℕ) : ℚ) - j),
      ← prod_Icc_natCast, ← prod_div_distrib] at h
    refine h.trans (prod_congr rfl fun j hj => ?_)
    have hjb := mem_Icc.mp hj
    have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    push_cast [Nat.cast_sub (show j ≤ p by omega)]
    field_simp
    ring
  rw [Nat.choose_mul_right hp.out.ne_zero, Nat.cast_mul]
  have hcast := congrArg (fun q : ℚ => (q : ℚ_[p])) hchoose
  push_cast at hcast
  rw [hcast, prod_Icc_pair_reflect (hp.out.odd_of_ne_two (by omega)), ← prod_coe_sort]
  congr 1
  apply prod_congr rfl
  intro j _
  have hj := mem_Icc.mp j.property
  have hj' : 0 < p - j.val := by omega
  have hlt : j.val < p := by omega
  have ha : (j.val : ℚ_[p]) ≠ 0 := by exact_mod_cast (by omega : j.val ≠ 0)
  have hb : ((p - j.val : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hj'.ne'
  rw [invPair, PadicInt.coe_mul, coe_inv_natCast (by omega : 0 < j.val) hlt,
    coe_inv_natCast hj' (by omega : p - j.val < p)]
  push_cast [Nat.cast_sub hlt.le] at hb ⊢
  field_simp
  ring

private lemma two_mul_sum_Icc_sum_Ico {R : Type*} [CommRing R] (f : ℕ → R) (n : ℕ) :
    2 * (∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, f i * f j) =
      (∑ j ∈ Icc 1 n, f j) ^ 2 - ∑ j ∈ Icc 1 n, f j ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)),
      sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)) (f := f),
      sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)) (f := fun j => f j ^ 2),
      Ico_add_one_right_eq_Icc, ← sum_mul]
    linear_combination ih

private noncomputable def harmonicLift (p : ℕ) [Fact p.Prime] (r : ℕ) : ℤ_[p] :=
  ∑ j ∈ Icc 1 (p - 1), (j : ℤ_[p]).inv ^ r

private noncomputable def harmonicDoubleLift (p : ℕ) [Fact p.Prime] : ℤ_[p] :=
  ∑ j ∈ Icc 1 (p - 1), ∑ i ∈ Ico 1 j, (i : ℤ_[p]).inv * (j : ℤ_[p]).inv

private lemma coe_harmonicLift (p : ℕ) [Fact p.Prime] (r : ℕ) :
    (harmonicLift p r : ℚ_[p]) = (higherHarmonic (p - 1) r : ℚ_[p]) := by
  rw [harmonicLift, higherHarmonic_eq_sum, PadicInt.coe_sum, Rat.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjb := mem_Icc.mp hj
  rw [PadicInt.coe_pow, coe_inv_natCast (show 0 < j by omega) (show j < p by omega)]
  simp only [one_div, inv_pow, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast]

private lemma coe_harmonicDoubleLift (p : ℕ) [Fact p.Prime] :
    (harmonicDoubleLift p : ℚ_[p]) =
      (↑(∑ j ∈ Icc 1 (p - 1), ∑ i ∈ Ico 1 j, 1 / ((i : ℚ) * j)) : ℚ_[p]) := by
  rw [harmonicDoubleLift, PadicInt.coe_sum, Rat.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [PadicInt.coe_sum, Rat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have hjb := mem_Icc.mp hj
  have hib := mem_Ico.mp hi
  rw [PadicInt.coe_mul, coe_inv_natCast (show 0 < i by omega) (show i < p by omega),
    coe_inv_natCast (show 0 < j by omega) (show j < p by omega)]
  simp only [one_div, Rat.cast_inv, Rat.cast_mul, Rat.cast_natCast, mul_inv_rev, mul_comm]

private lemma two_mul_harmonicDoubleLift (p : ℕ) [Fact p.Prime] :
    2 * harmonicDoubleLift p = harmonicLift p 1 ^ 2 - harmonicLift p 2 := by
  simpa only [harmonicDoubleLift, harmonicLift, pow_one] using
    two_mul_sum_Icc_sum_Ico (fun j : ℕ => (j : ℤ_[p]).inv) (p - 1)

-- Pairing the first and second powers gives the degree-one and degree-two harmonic terms.
private lemma harmonicLift_pair (p : ℕ) [hp : Fact p.Prime] (hp11 : 11 ≤ p) :
    let f : HalfIndex p → ℤ_[p] := fun j => invPair j.val
    let E (k : ℕ) := (univ.val.map f).esymm k
    harmonicLift p 1 = (p : ℤ_[p]) * E 1 ∧
      harmonicDoubleLift p = E 1 + (p : ℤ_[p]) ^ 2 * E 2 := by
  let f : HalfIndex p → ℤ_[p] := fun j => invPair j.val
  let E (k : ℕ) := (univ.val.map f).esymm k
  have hIco : Icc 1 (p - 1) = Ico 1 p := by
    rw [← Ico_add_one_right_eq_Icc, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hmid : (p - 1) / 2 = p / 2 := by
    obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two (by omega : p ≠ 2)
    omega
  have hE : E 1 = ∑ j, f j := esymm_one_eq_sum f
  have h₁ : harmonicLift p 1 = (p : ℤ_[p]) * E 1 := by
    rw [harmonicLift, hE, mul_sum]
    simp only [pow_one]
    rw [hIco, sum_Ico_pair p hp.out (by omega), Ico_add_one_right_eq_Icc, hmid, ← sum_coe_sort]
    apply sum_congr rfl
    intro j _
    have hjb := mem_Icc.mp j.property
    exact inv_add_reflect (show 0 < j.val by omega) (show j.val < p by omega)
  have h₂ : harmonicLift p 2 = (p : ℤ_[p]) ^ 2 * (∑ j, f j ^ 2) - 2 * E 1 := by
    rw [harmonicLift, hE, mul_sum, mul_sum, ← sum_sub_distrib,
      hIco, sum_Ico_pair p hp.out (by omega), Ico_add_one_right_eq_Icc, hmid, ← sum_coe_sort]
    apply sum_congr rfl
    intro j _
    have hjb := mem_Icc.mp j.property
    have hs := inv_add_reflect (p := p) (j := j.val) (by omega) (by omega)
    change (j.val : ℤ_[p]).inv ^ 2 + ((p - j.val : ℕ) : ℤ_[p]).inv ^ 2 =
      (p : ℤ_[p]) ^ 2 * invPair j.val ^ 2 - 2 * invPair j.val
    rw [← mul_pow, ← hs]
    dsimp only [invPair]
    ring
  change harmonicLift p 1 = (p : ℤ_[p]) * E 1 ∧
    harmonicDoubleLift p = E 1 + (p : ℤ_[p]) ^ 2 * E 2
  refine ⟨h₁, mul_left_cancel₀ (two_ne_zero : (2 : ℤ_[p]) ≠ 0) ?_⟩
  have he := two_mul_esymm f
  rw [← hE] at he
  change 2 * E 2 = E 1 ^ 2 - ∑ i, f i ^ 2 at he
  change 2 * harmonicDoubleLift p = 2 * (E 1 + (p : ℤ_[p]) ^ 2 * E 2)
  rw [two_mul_harmonicDoubleLift, h₁, h₂]
  linear_combination -(p : ℤ_[p]) ^ 2 * he

/-- **Congruences for $\binom{tp}{p}$ modulo $p^5$, $p^6$ and $p^7$.** Let $p \ge 11$ be a prime
and $t$ a natural number. Write $H_{p-1}^{(r)} = \sum_{j=1}^{p-1} 1/j^r$ for the harmonic number of
order $r$ and $H_{p-1}(1, 1) = \sum_{1 \le i < j \le p-1} 1/(ij)$. For rational numbers $x$, $y$
and a natural number $s$, write $x \equiv y \pmod{p^s}$ when $x = y$ or $v_p(x - y) \ge s$, where
$v_p$ is the $p$-adic valuation on $\mathbb{Q}$. Then
$$\binom{tp}{p} \equiv t + (-t^5 + 2t^4 - t^2) \, p \, H_{p-1}^{(1)} +
t^3 (t-1)^2 p^2 H_{p-1}(1, 1) \pmod{p^7},$$
$$\binom{tp}{p} \equiv t + (-t^5 + 2t^4 - t^2) \, p \, H_{p-1}^{(1)} -
\frac{t^3 (t-1)^2}{2} \, p^2 H_{p-1}^{(2)} \pmod{p^6},$$
and
$$\binom{tp}{p} \equiv t + t^2 (t-1) \, p \, H_{p-1}^{(1)} \pmod{p^5}.$$

The double sum $H_{p-1}(1, 1)$ is taken over $i < j$; under this reading the first two
congruences agree modulo $p^6$.

Source: Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial
Coefficients*, INTEGERS 26 (2026), Article A32, Theorem 10
(`integers-2026-A32-thm-10`). -/
public theorem choose_mul_prime_prime_harmonic_congr (p t : ℕ) (hp : p.Prime)
    (hp11 : 11 ≤ p) :
    let H1 : ℚ := higherHarmonic (p - 1) 1
    let H2 : ℚ := higherHarmonic (p - 1) 2
    let H11 : ℚ := ∑ j ∈ Finset.Icc 1 (p - 1), ∑ i ∈ Finset.Ico 1 j, 1 / ((i : ℚ) * j)
    let T : ℚ := t
    let B : ℚ := ((t * p).choose p : ℚ)
    (B - (T + (-T ^ 5 + 2 * T ^ 4 - T ^ 2) * p * H1 + T ^ 3 * (T - 1) ^ 2 * p ^ 2 * H11) = 0 ∨
        7 ≤ padicValRat p
          (B - (T + (-T ^ 5 + 2 * T ^ 4 - T ^ 2) * p * H1 + T ^ 3 * (T - 1) ^ 2 * p ^ 2 * H11))) ∧
      (B - (T + (-T ^ 5 + 2 * T ^ 4 - T ^ 2) * p * H1 - T ^ 3 * (T - 1) ^ 2 / 2 * p ^ 2 * H2) = 0 ∨
        6 ≤ padicValRat p
          (B - (T + (-T ^ 5 + 2 * T ^ 4 - T ^ 2) * p * H1 -
            T ^ 3 * (T - 1) ^ 2 / 2 * p ^ 2 * H2))) ∧
      (B - (T + T ^ 2 * (T - 1) * p * H1) = 0 ∨
        5 ≤ padicValRat p (B - (T + T ^ 2 * (T - 1) * p * H1))) := by
  dsimp only
  by_cases ht : t = 0
  · subst t
    simp [Nat.choose_eq_zero_of_lt hp.pos]
  have : Fact p.Prime := ⟨hp⟩
  let P : ℤ_[p] := p
  let T : ℤ_[p] := t
  let f : HalfIndex p → ℤ_[p] := fun j => invPair j.val
  let E (k : ℕ) := (univ.val.map f).esymm k
  let x := P ^ 2 * T * (T - 1)
  let B : ℤ_[p] := ((t * p).choose p : ℕ)
  let H1 := harmonicLift p 1
  let H2 := harmonicLift p 2
  let H11 := harmonicDoubleLift p
  let A := T ^ 3 * (T - 1) ^ 2
  let L := T + (-T ^ 5 + 2 * T ^ 4 - T ^ 2) * P * H1
  let half := (2 : ℤ_[p]).inv
  let C7 := L + A * P ^ 2 * H11
  let C6 := L - A * half * P ^ 2 * H2
  let C5 := T + T ^ 2 * (T - 1) * P * H1
  have hchoose : B = T * ∏ j, (1 + x * f j) := by
    apply PadicInt.ext
    change (B : ℚ_[p]) = PadicInt.Coe.ringHom (T * ∏ j, (1 + x * f j))
    rw [map_mul, map_prod]
    simp only [B, T, x, P, f, PadicInt.coe_natCast, map_natCast, map_mul, map_add, map_one,
      map_pow, map_sub]
    exact choose_mul_prime_eq_paired_prod p t hp11 (Nat.pos_of_ne_zero ht)
  -- The three power sums vanish modulo `p`, so Newton's identities apply.
  have hzero (r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
      PadicInt.toZMod (∑ j, f j ^ r) = 0 :=
    toZMod_invPair_powerSum p hp11 r (by omega) (by omega)
  obtain ⟨h₁, h₂, h₃⟩ := esymm_dvd_of_toZMod_powerSums_eq_zero (by omega : 3 < p) f
    (by simpa only [pow_one] using hzero 1 (by decide) (by decide))
    (hzero 2 (by decide) (by decide)) (hzero 3 (by decide) (by decide))
  have hcard : 4 ≤ Fintype.card (HalfIndex p) + 1 := by
    rw [Fintype.card_coe, Nat.card_Icc]
    omega
  have hexpand := prod_sub_quadratic_dvd f x ⟨T * (T - 1), by dsimp [x, P]; ring⟩ hcard h₃
  obtain ⟨hH1, hH11⟩ : H1 = P * E 1 ∧ H11 = E 1 + P ^ 2 * E 2 := harmonicLift_pair p hp11
  have hmodel7 : T * (1 + x * E 1 + x ^ 2 * E 2) = C7 := by
    dsimp only [x, C7, L, A]
    rw [hH1, hH11]
    ring
  have hd7 : P ^ 7 ∣ B - C7 := by
    rw [hchoose, ← hmodel7, ← mul_sub]
    exact dvd_mul_of_dvd_right hexpand _
  have hhalf : 2 * half = 1 := natCast_mul_inv (n := 2) (by decide) (by omega)
  have hrel : C7 - C6 = A * half * P ^ 2 * H1 ^ 2 := by
    have hdouble : 2 * H11 = H1 ^ 2 - H2 := two_mul_harmonicDoubleLift p
    dsimp only [C7, C6]
    linear_combination A * half * P ^ 2 * hdouble - A * P ^ 2 * H11 * hhalf
  obtain ⟨u, hu⟩ : P ∣ E 1 := h₁
  obtain ⟨v, hv⟩ : P ∣ E 2 := h₂
  -- The change of model contributes a square of `H1`, divisible by `p⁴`.
  have hd76 : P ^ 6 ∣ C7 - C6 := by
    refine ⟨A * half * u ^ 2, ?_⟩
    rw [hrel, hH1, hu]
    ring
  -- The fifth-power model keeps only the linear term in the paired product.
  have hd75 : P ^ 5 ∣ C7 - C5 := by
    refine ⟨A * v, ?_⟩
    rw [← hmodel7]
    dsimp only [x, C5, A]
    rw [hH1, hv]
    ring
  have hd6 := dvd_add ((pow_dvd_pow P (by decide : 6 ≤ 7)).trans hd7) hd76
  rw [sub_add_sub_cancel] at hd6
  have hd5 := dvd_add ((pow_dvd_pow P (by decide : 5 ≤ 7)).trans hd7) hd75
  rw [sub_add_sub_cancel] at hd5
  have hhalfCast : (half : ℚ_[p]) = (2 : ℚ_[p])⁻¹ :=
    coe_inv_natCast (n := 2) (by decide) (by omega)
  have htwoCast : ((2 : ℤ_[p]) : ℚ_[p]) = 2 := PadicInt.coe_natCast 2
  refine ⟨rat_congr_of_dvd (n := 7) ?_ hd7, rat_congr_of_dvd (n := 6) ?_ hd6,
    rat_congr_of_dvd (n := 5) ?_ hd5⟩ <;>
    simp only [C7, C6, C5, L, A, PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_neg,
      PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_one,
      htwoCast, hhalfCast, B, P, T, H1, H2, H11, coe_harmonicLift, coe_harmonicDoubleLift,
      Rat.cast_sub, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_inv,
      Rat.cast_pow, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, div_eq_mul_inv]

end MetaMathlibExt
