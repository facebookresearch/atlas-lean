/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.Recurrences.SquareFibonacciLucas

/-!
# Nonexistence of even Fibonacci pseudoprimes of the first kind

No even composite natural number `n` satisfies `L_n ≡ 1 (mod n)`, where `L_n` is the `n`-th
Lucas number. The Lucas period modulo four rules out multiples of three and four. For the
remaining case `n = 2 * d`, use the least prime factor `p` of `d`. Over an algebraic closure
of `ZMod p`, Binet's formula forces the quotient of the two characteristic roots to have
order dividing `3 * d`, while Frobenius gives an order dividing `p * p - 1`.

## References

* Adina Di Porto, *Nonexistence of Even Fibonacci Pseudoprimes of the 1st Kind*,
  The Fibonacci Quarterly 31 (1993), no. 2, 173–177, Theorem (§1), proved in §3.
  https://www.fq.math.ca/Scanned/31-2/diporto.pdf
  The proof below uses the least prime factor as in §3, Proposition 4, but uses the order
  of the root quotient rather than a comparison with another Lucas sequence.
* The proof uses `lucas_binet_formulas_of_field` in
  `MathlibExt.NumberTheory.Recurrences.LucasBinetFormula` and `lucasNumber_six_mul_add_mod_four`
  in `MathlibExt.NumberTheory.Recurrences.SquareFibonacciLucas`.

UnsolvedMath record UM-00001877 (`GUY-A12c`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.NumberTheory.EvenFibonacciPseudoprimeGuyProblemA12cWanted

open MetaMathlibExt

/- No prime factor of `d` can divide either neighbor of its least prime factor. -/
private theorem coprime_minFac_mul_self_sub_one {d : ℕ} (hodd : Odd d) (hd : d ≠ 1) :
    d.Coprime (d.minFac * d.minFac - 1) := by
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime hd
  have hp2 : 2 ≤ p := hp.two_le
  have hpne : p ≠ 2 := by
    intro he
    have h := Nat.minFac_dvd d
    change p ∣ d at h
    rw [he] at h
    exact hodd.not_two_dvd_nat h
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hpne
  have hnext : p + 1 = 2 * (k + 1) := by omega
  change d.Coprime (p * p - 1)
  have hfactor : p * p - 1 = (p - 1) * (p + 1) := by
    rw [Nat.sub_mul, Nat.mul_add, Nat.one_mul]
    omega
  rw [hfactor, hnext]
  refine Nat.coprime_of_dvd fun q hq hqd hqprod ↦ ?_
  have hmin : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqd
  rcases hq.dvd_mul.mp hqprod with hqprev | hqnext
  · have := Nat.le_of_dvd (by omega : 0 < p - 1) hqprev
    omega
  · rcases hq.dvd_mul.mp hqnext with hqtwo | hqhalf
    · have := Nat.le_of_dvd (by decide : 0 < 2) hqtwo
      omega
    · have := Nat.le_of_dvd (by omega : 0 < k + 1) hqhalf
      omega

/- Two iterations of Frobenius fix each root, even if the roots coincide. -/
private theorem pow_prime_mul_self_eq {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {r s : K} (hsum : r + s = 1) (hprod : r * s = -1) : r ^ (p * p) = r := by
  let F := frobenius K p
  have hsumF : F r + F s = 1 := by simpa only [map_add, map_one] using congrArg F hsum
  have hprodF : F r * F s = -1 := by
    simpa only [map_mul, map_neg, map_one] using congrArg F hprod
  have hroot : (F r - r) * (F r - s) = 0 := by
    linear_combination F r * (hsumF - hsum) - hprodF + hprod
  rw [pow_mul]
  change F (F r) = r
  rcases mul_eq_zero.mp hroot with hr | hr
  · have h := sub_eq_zero.mp hr
    rw [h, h]
  · have h := sub_eq_zero.mp hr
    rw [h] at hsumF ⊢
    linear_combination hsumF - hsum

open Polynomial in
private theorem not_lucasNumber_two_mul_modEq_one {d : ℕ} (hd : 1 < d) (hodd : Odd d)
    (hthree : ¬ 3 ∣ d) (hcongr : lucasNumber (2 * d) ≡ 1 [MOD 2 * d]) : False := by
  let p := d.minFac
  have hpd : p ∣ d := Nat.minFac_dvd d
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp3 : ¬ p ∣ 3 := by
    intro h
    have he := (Nat.dvd_prime_two_le Nat.prime_three hp.two_le).mp h
    exact hthree (he ▸ hpd)
  let _ : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have hcast : (lucasNumber (2 * d) : K) = 1 := by
    have hmod := hcongr.of_dvd (hpd.trans (dvd_mul_left d 2))
    have hz : (lucasNumber (2 * d) : ZMod p) = (1 : ℕ) :=
      (ZMod.natCast_eq_natCast_iff ..).mpr hmod
    simpa only [map_natCast, Nat.cast_one, map_one] using congrArg (algebraMap (ZMod p) K) hz
  -- Work with the roots of `X² - X - 1`, without assuming separability at `p = 5`.
  let f : K[X] := X ^ 2 - X - C 1
  have hf : f.degree ≠ 0 := by
    have hdeg : (X ^ 2 - X : K[X]).degree = 2 := degree_X_pow_sub_X (by decide)
    have hlt : (C (1 : K)).degree < (X ^ 2 - X : K[X]).degree := by
      rw [hdeg]
      exact degree_C_le.trans_lt (by decide)
    dsimp only [f]
    rw [degree_sub_eq_left_of_degree_lt hlt, hdeg]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f hf
  have hr' : r ^ 2 - r - 1 = 0 := by
    simpa only [f, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] using hr
  let s := 1 - r
  have hsum : r + s = 1 := by simp [s]
  have hprod : r * s = -1 := by
    dsimp only [s]
    linear_combination -hr'
  have hroots : r ≠ 0 ∧ s ≠ 0 := by
    apply mul_ne_zero_iff.mp
    rw [hprod]
    exact neg_ne_zero.mpr one_ne_zero
  have hbinet := lucas_binet_formulas_of_field fibonacciLucasParams r s
    (by simpa [fibonacciLucasParams] using hsum)
    (by simpa [fibonacciLucasParams] using hprod)
  have hL : (lucasNumber (2 * d) : K) = r ^ (2 * d) + s ^ (2 * d) := by
    rw [← Int.cast_natCast, ← lucasV_fibonacciLucasParams]
    by_cases hrs : r = s
    · rw [(hbinet.2 hrs.symm (2 * d)).2, ← hrs, two_mul]
    · exact (hbinet.1 hrs (2 * d)).2
  have hsq : (r ^ d) ^ 2 + (s ^ d) ^ 2 = 1 := by
    simpa only [mul_comm 2 d, pow_mul] using hL.symm.trans hcast
  have hprod_d : r ^ d * s ^ d = -1 := by rw [← mul_pow, hprod, hodd.neg_one_pow]
  -- The two `d`-th powers have equal cubes, since their squared sum is 1 and their product is -1.
  have hcubes : r ^ (3 * d) = s ^ (3 * d) := by
    rw [mul_comm 3 d, pow_mul, pow_mul]
    linear_combination (r ^ d - s ^ d) * (hsq + hprod_d)
  have hcubes' : (r / s) ^ (3 * d) = 1 := by
    rw [div_pow]
    exact (div_eq_one_iff_eq (pow_ne_zero _ hroots.2)).mpr hcubes
  have hrfix : r ^ (p * p) = r := pow_prime_mul_self_eq p hsum hprod
  have hsfix : s ^ (p * p) = s :=
    pow_prime_mul_self_eq p (by simpa only [add_comm] using hsum)
      (by simpa only [mul_comm] using hprod)
  have hfix : (r / s) ^ (p * p) = r / s := by rw [div_pow, hrfix, hsfix]
  have hpred : p * p - 1 + 1 = p * p := Nat.sub_add_cancel (Nat.mul_pos hp.pos hp.pos)
  have hperiod : (r / s) ^ (p * p - 1) = 1 := by
    rwa [← hpred, pow_succ, mul_eq_right₀ (div_ne_zero hroots.1 hroots.2)] at hfix
  have hc := coprime_minFac_mul_self_sub_one hodd (by omega : d ≠ 1)
  have horder : orderOf (r / s) ∣ 3 :=
    (hc.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hperiod)).symm.dvd_of_dvd_mul_right
      (orderOf_dvd_of_pow_eq_one hcubes')
  have hcube : r ^ 3 = s ^ 3 := by
    have h : (r / s) ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp horder
    rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hroots.2)] at h
  have hdiff : (2 : K) * (r - s) = 0 := by
    linear_combination hcube - (r - s) * ((r + s + 1) * hsum - hprod)
  have htwo : (2 : K) ≠ 0 := by
    intro hz
    have hp2 := (CharP.cast_eq_zero_iff K p 2).mp hz
    have he := (Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp hp2
    exact hodd.not_two_dvd_nat (he ▸ hpd)
  have hrs : r = s := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left htwo)
  rw [← hrs] at hprod_d hsq
  have hzero : (3 : K) = 0 := by linear_combination -hsq + 2 * hprod_d
  exact hp3 ((CharP.cast_eq_zero_iff K p 3).mp hzero)

@[expose] public section

/-- There is an even Fibonacci pseudoprime of the first kind: an even composite `n` with
`L_n ≡ 1 (mod n)`. -/
def existsEvenFibonacciPseudoprime : Prop :=
  ∃ n : ℕ, Even n ∧ 1 < n ∧ ¬ n.Prime ∧ MetaMathlibExt.lucasNumber n ≡ 1 [MOD n]

/--
Resolved false: Di Porto proves that there are no even Fibonacci pseudoprimes of the first kind,
that is, no even composite `n` with `L_n ≡ 1 (mod n)`. Source: R. K. Guy, Unsolved Problems in
Number Theory, Section A12 (even Fibonacci pseudoprimes; L. Somer), as recorded in the UnsolvedMath
problem GUY-A12c; resolution: A. Di Porto, Nonexistence of even Fibonacci pseudoprimes of the 1st
kind, Fibonacci Quart. 31 (1993), no. 2, 173-177, Theorem (Section 1): there do not exist even
Fibonacci pseudoprimes of the 1st kind, defined there as composite integers n with L_n ≡ 1 (mod n),
https://www.fq.math.ca/Scanned/31-2/diporto.pdf.
-/
theorem existsEvenFibonacciPseudoprime_refuted : ¬ existsEvenFibonacciPseudoprime := by
  rintro ⟨n, ⟨d, hd⟩, hn, hcomposite, hcongr⟩
  rw [← two_mul d] at hd
  subst n
  have hd' : 1 < d := by
    by_contra! h
    have : d = 1 := by omega
    exact hcomposite (by simpa [this] using Nat.prime_two)
  have hperiod : lucasNumber (2 * d) % 4 = lucasNumber ((2 * d) % 6) % 4 := by
    conv_lhs => rw [← Nat.div_add_mod (2 * d) 6]
    exact lucasNumber_six_mul_add_mod_four _ _
  have hthree : ¬ 3 ∣ d := by
    intro h
    rw [show (2 * d) % 6 = 0 by omega] at hperiod
    have hL : lucasNumber (2 * d) % 4 = 2 := hperiod.trans (by decide)
    have h₂ : lucasNumber (2 * d) ≡ 1 [MOD 2] := hcongr.of_dvd (dvd_mul_right 2 d)
    change lucasNumber (2 * d) % 2 = 1 at h₂
    have hh := congrArg (· % 2) hL
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), h₂] at hh
    contradiction
  have hfour : ¬ 4 ∣ 2 * d := by
    intro h
    have h₄ : lucasNumber (2 * d) % 4 = 1 := hcongr.of_dvd h
    rw [h₄] at hperiod
    have hr : (2 * d) % 6 = 0 ∨ (2 * d) % 6 = 2 ∨ (2 * d) % 6 = 4 := by omega
    rcases hr with hr | hr | hr <;> rw [hr] at hperiod <;> exact absurd hperiod (by decide)
  have hodd : Odd d := by
    rw [Nat.odd_iff]
    omega
  exact not_lucasNumber_two_mul_modEq_one hd' hodd hthree hcongr

end

end MathlibExt.NumberTheory.EvenFibonacciPseudoprimeGuyProblemA12cWanted
