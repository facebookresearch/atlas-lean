/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Homogenized cyclotomic values at prime multiples

The value at index `p * n` satisfies the cyclotomic expansion identities in both
cases of whether the prime `p` divides the positive index `n`, for any integer arguments.
For odd positive integers `a > b` and a positive index `n`, the `2`-adic valuation is
that of `a - b` or `a + b` at indices `1` or `2`, respectively; it is `1` at higher
powers of `2` and `0` otherwise.

## References

* Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, pp. 1–9,
  Lemma 3 (iii) and (v), p. 3. <https://math.colgate.edu/~integers/y62/y62.pdf>
* Yan Sheng Ang, *An Elementary Proof of Zsigmondy’s Theorem*, preprint,
  May 15, 2019, section “LTE on cyclotomic polynomials” and the preceding proposition
  for prime multiples; cited as reference [6] by Avcı.
  <https://angyansheng.github.io/blog/an-elementary-proof-of-zsigmondys-theorem>
-/

namespace MetaMathlibExt

open Polynomial

private theorem homogenizedCyclotomic_eq_eval_scaleRoots (n : ℕ) (a b : ℤ) :
    homogenizedCyclotomic n a b = ((cyclotomic n ℤ).scaleRoots b).eval a := by
  rw [homogenizedCyclotomic, eval_eq_sum_range, natDegree_scaleRoots, natDegree_cyclotomic]
  simp only [coeff_scaleRoots, natDegree_cyclotomic, mul_right_comm]

private theorem scaleRoots_expand {p : ℕ} (hp : 0 < p) (f : ℤ[X]) (b : ℤ) :
    (expand ℤ p f).scaleRoots b = expand ℤ p (f.scaleRoots (b ^ p)) := by
  ext i
  by_cases hi : p ∣ i
  · obtain ⟨j, rfl⟩ := hi
    simp only [coeff_scaleRoots, coeff_expand_mul' hp, natDegree_expand, ← pow_mul,
      mul_comm f.natDegree p, Nat.mul_sub]
  · simp [coeff_scaleRoots, coeff_expand hp, hi]

set_option linter.unusedVariables false in
/-- **Homogenized cyclotomic values at $pn$.** Let $p$ be a prime, $n$ a positive integer and
$a, b$ integers, and write $\Phi_m(a, b)$ for the homogenized cyclotomic value. If $p \mid n$,
then $\Phi_{pn}(a, b) = \Phi_n(a^p, b^p)$. If $p \nmid n$, then
$\Phi_{pn}(a, b) \cdot \Phi_n(a, b) = \Phi_n(a^p, b^p)$.

The paper states the case $p \nmid n$ as a quotient; here it is cleared of its denominator.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 3 (iii)
(quoted from reference [6]). -/
public theorem homogenizedCyclotomic_prime_mul {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (a b : ℤ) :
    (p ∣ n → homogenizedCyclotomic (p * n) a b = homogenizedCyclotomic n (a ^ p) (b ^ p)) ∧
      (¬ p ∣ n → homogenizedCyclotomic (p * n) a b * homogenizedCyclotomic n a b =
        homogenizedCyclotomic n (a ^ p) (b ^ p)) := by
  simp only [homogenizedCyclotomic_eq_eval_scaleRoots, mul_comm p n]
  rw [← expand_eval, ← scaleRoots_expand hp.pos]
  constructor
  · intro h
    rw [cyclotomic_expand_eq_cyclotomic hp h]
  · intro h
    rw [cyclotomic_expand_eq_cyclotomic_mul hp h, mul_scaleRoots_of_noZeroDivisors, eval_mul]

/-- **$2$-adic valuation of homogenized cyclotomic values.** Let $a > b$ be odd positive
integers. Write $v_2$ for the $2$-adic valuation and $\Phi_n(a, b)$ for the homogenized
cyclotomic value. Then for every positive integer $n$: $v_2(\Phi_n(a, b)) = v_2(a - b)$ if
$n = 1$; $v_2(\Phi_n(a, b)) = v_2(a + b)$ if $n = 2$; $v_2(\Phi_n(a, b)) = 1$ if $n = 2^\beta$
for some $\beta \ge 2$; and $v_2(\Phi_n(a, b)) = 0$ if $n$ is not a power of $2$.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 3 (v)
(quoted from reference [6]). -/
public theorem padicValInt_two_homogenizedCyclotomic {a b n : ℕ} (hb : 0 < b) (hba : b < a)
    (ha : Odd a) (hb' : Odd b) (hn : 0 < n) :
    (n = 1 → padicValInt 2 (homogenizedCyclotomic n a b) = padicValInt 2 ((a : ℤ) - b)) ∧
      (n = 2 → padicValInt 2 (homogenizedCyclotomic n a b) = padicValInt 2 ((a : ℤ) + b)) ∧
      ((∃ β, 2 ≤ β ∧ n = 2 ^ β) → padicValInt 2 (homogenizedCyclotomic n a b) = 1) ∧
      ((¬ ∃ β, n = 2 ^ β) → padicValInt 2 (homogenizedCyclotomic n a b) = 0) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    rw [homogenizedCyclotomic_one]
  · rintro rfl
    rw [homogenizedCyclotomic_two]
  · rintro ⟨β, hβ, rfl⟩
    obtain ⟨γ, rfl⟩ : ∃ γ : ℕ, β = γ + 2 := ⟨β - 2, by omega⟩
    have hpoly : cyclotomic (2 ^ (γ + 2)) ℤ = expand ℤ (2 ^ (γ + 1)) (cyclotomic 2 ℤ) := by
      rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two (n := γ + 1), cyclotomic_two]
      simp [Finset.sum_range_succ, add_comm]
    have hval : homogenizedCyclotomic (2 ^ (γ + 2)) a b =
        ((a : ℤ) ^ (2 ^ γ)) ^ 2 + ((b : ℤ) ^ (2 ^ γ)) ^ 2 := by
      rw [homogenizedCyclotomic_eq_eval_scaleRoots, hpoly,
        scaleRoots_expand (pow_pos (by decide : 0 < (2 : ℕ)) _), expand_eval,
        ← homogenizedCyclotomic_eq_eval_scaleRoots, homogenizedCyclotomic_two]
      simp only [pow_succ, pow_mul]
    rw [hval]
    let z : ℤ := ((a : ℤ) ^ (2 ^ γ)) ^ 2 + ((b : ℤ) ^ (2 ^ γ)) ^ 2
    change padicValInt 2 z = 1
    have ha4 := Int.sq_emod_four_eq_one_of_odd
      (show Odd ((a : ℤ) ^ (2 ^ γ)) from ((Int.odd_natCast a).2 ha).pow)
    have hb4 := Int.sq_emod_four_eq_one_of_odd
      (show Odd ((b : ℤ) ^ (2 ^ γ)) from ((Int.odd_natCast b).2 hb').pow)
    have hz4 : z % 4 = 2 := by
      dsimp only [z]
      rw [Int.add_emod, ha4, hb4]
      decide
    have haz : 0 < (a : ℤ) := by exact_mod_cast hb.trans hba
    have hbz : 0 < (b : ℤ) := by exact_mod_cast hb
    have hz : z ≠ 0 := ne_of_gt (add_pos (pow_pos (pow_pos haz _) _) (pow_pos (pow_pos hbz _) _))
    have hdvd : ((2 : ℕ) : ℤ) ^ 1 ∣ z := by
      rw [Nat.cast_ofNat, pow_one, Int.dvd_iff_emod_eq_zero]
      omega
    have hndvd : ¬ ((2 : ℕ) : ℤ) ^ 2 ∣ z := by
      rw [show (((2 : ℕ) : ℤ) ^ 2) = 4 by decide, Int.dvd_iff_emod_eq_zero, hz4]
      decide
    have hlo := ((padicValInt_dvd_iff 1 z).mp hdvd).resolve_left hz
    have hhi : ¬ 2 ≤ padicValInt 2 z := fun h ↦ hndvd ((padicValInt_dvd_iff 2 z).mpr (Or.inr h))
    omega
  · intro hnpow
    obtain ⟨β, k, hk, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    have hk1 : k ≠ 1 := fun h ↦ hnpow ⟨β, by rw [h, mul_one]⟩
    have : NeZero (k : ZMod 2) := ⟨ZMod.natCast_ne_zero_iff_odd.2 hk⟩
    have ha2 : ((a : ℤ) : ZMod 2) = 1 := by simpa only [Int.cast_natCast] using ha.natCast_zmod_two
    have hb2 : ((b : ℤ) : ZMod 2) = 1 := by simpa only [Int.cast_natCast] using hb'.natCast_zmod_two
    apply padicValInt.eq_zero_of_not_dvd
    intro hd
    have hzero := (CharP.intCast_eq_zero_iff (ZMod 2) 2 _).2 hd
    have hroot : (cyclotomic (2 ^ β * k) (ZMod 2)).IsRoot 1 := by
      simpa only [IsRoot.def, homogenizedCyclotomic_cast (K := ZMod 2) _ _ _ (hb2 ▸ one_ne_zero),
        ha2, hb2, one_pow, div_one, one_mul] using hzero
    have hprimitive := isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hroot
    exact hk1 (IsPrimitiveRoot.one_left_iff.mp hprimitive)

end MetaMathlibExt
