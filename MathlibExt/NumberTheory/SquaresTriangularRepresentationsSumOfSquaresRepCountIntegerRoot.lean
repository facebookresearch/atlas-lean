/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.PowerSeries.Inverse

public import MathlibExt.NumberTheory.SquareRepresentationCongruences
public import MathlibExt.NumberTheory.TriangularRepresentationWindow

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Integer roots of the square and triangular counting polynomials

For each `n ≥ 0`, the coefficient of `q^n` in an integer power of either theta series,
scaled by `n!`, is an integer polynomial in the exponent. For `n > 0` the polynomial
has degree `n`, and each nonzero integer root divides its linear coefficient and obeys
the strict bound stated below. At `n = 0` the constant coefficient of each theta power
is `1`, so there are no roots.

The two results use the same truncated falling-factorial expansion and root estimates.

## References

* Mateus Alegri and David Christopher, *On Formulas, Recurrences, and Congruences for
  Representations of Integers as Sums of Squares and Triangular Numbers*, INTEGERS 26
  (2026), Article A93, Section 3.2, Theorems 9 and 10 (p. 8).
* S. Sriram and A. D. Christopher, *Congruences and integral roots of D’Arcais polynomials*,
  Research in Number Theory 10 (2024), Paper No. 9, Lemma 1.1 and Theorem 3.2, cited by
  Alegri and Christopher for the polynomial and root criteria.
-/

namespace MetaMathlibExt

@[expose] public section

-- The nonconstant part of a unit series with constant coefficient one.
private noncomputable def seriesTail (u : (PowerSeries ℤ)ˣ) : PowerSeries ℤ :=
  (u : PowerSeries ℤ) - 1

private theorem one_add_seriesTail (u : (PowerSeries ℤ)ˣ) :
    1 + seriesTail u = (u : PowerSeries ℤ) := by
  simp only [seriesTail]
  abel

private theorem X_dvd_seriesTail (u : (PowerSeries ℤ)ˣ)
    (hu0 : PowerSeries.coeff 0 (u : PowerSeries ℤ) = 1) : PowerSeries.X ∣ seriesTail u := by
  rw [PowerSeries.X_dvd_iff, seriesTail, map_sub, map_one,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0, sub_self]

-- Evaluations of Mathlib's falling factorial polynomial `descPochhammer ℤ j`.
private theorem descPochhammer_eval_succ_add_one (z : ℤ) (i : ℕ) :
    (descPochhammer ℤ (i + 1)).eval (z + 1)
      = (descPochhammer ℤ (i + 1)).eval z + ((i : ℤ) + 1) * (descPochhammer ℤ i).eval z := by
  have h1 : (descPochhammer ℤ (i + 1)).eval (z + 1) = (z + 1) * (descPochhammer ℤ i).eval z := by
    simp [descPochhammer_succ_left]
  rw [h1, descPochhammer_succ_eval]
  ring

-- The cofactor `n! / j!`.
private def cof (n j : ℕ) : ℤ := ((Nat.factorial n / Nat.factorial j : ℕ) : ℤ)

private theorem cof_mul_factorial (n j : ℕ) (h : j ≤ n) :
    cof n j * ((j.factorial : ℕ) : ℤ) = ((n.factorial : ℕ) : ℤ) := by
  have hdiv : n.factorial / j.factorial * j.factorial = n.factorial :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial h)
  calc cof n j * ((j.factorial : ℕ) : ℤ)
        = ((((n.factorial / j.factorial * j.factorial : ℕ))) : ℤ) := by
        simp only [cof]
        push_cast
        ring
    _ = ((n.factorial : ℕ) : ℤ) := by rw [hdiv]

private theorem cof_succ_mul (n i : ℕ) (h : i + 1 ≤ n) :
    cof n (i + 1) * ((i : ℤ) + 1) = cof n i := by
  have hfac : ((((i + 1).factorial : ℕ)) : ℤ)
      = ((i : ℤ) + 1) * (((i.factorial : ℕ)) : ℤ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have e1 := cof_mul_factorial n (i + 1) h
  have e2 := cof_mul_factorial n i (Nat.le_of_succ_le h)
  rw [hfac] at e1
  have hpos : ((((i.factorial : ℕ))) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  apply mul_right_cancel₀ hpos
  calc cof n (i + 1) * (↑i + 1) * ↑(i.factorial)
        = cof n (i + 1) * ↑((i + 1).factorial) := by
        rw [hfac]
        ring
    _ = ↑(n.factorial) := e1
    _ = cof n i * ↑(i.factorial) := e2.symm

-- The truncated binomial expansion and its difference from the unit power.
private noncomputable def truncSum (u : (PowerSeries ℤ)ˣ) (n : ℕ) (z : ℤ) : PowerSeries ℤ :=
  ∑ j ∈ Finset.range (n + 1), PowerSeries.C (cof n j * (descPochhammer ℤ j).eval z) *
    seriesTail u ^ j

private noncomputable def truncDiff (u : (PowerSeries ℤ)ˣ) (n : ℕ) (z : ℤ) : PowerSeries ℤ :=
  PowerSeries.C ((n.factorial : ℕ) : ℤ) * ((u ^ z : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
    - truncSum u n z

private theorem unit_pow_natCast (u : (PowerSeries ℤ)ˣ) (m : ℕ) :
    ((u ^ (m : ℤ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = (1 + seriesTail u) ^ m := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, one_add_seriesTail]

private theorem unit_pow_succ (u : (PowerSeries ℤ)ˣ) (z : ℤ) :
    ((u ^ (z + 1) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
      = ((u ^ z : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) * (1 + seriesTail u) := by
  rw [zpow_add_one, Units.val_mul, one_add_seriesTail]

private theorem natCoeff_identity (n m j : ℕ) (hjm : j ≤ m) (hjn : j ≤ n) :
    ((n.factorial : ℕ) : ℤ) * ((m.choose j : ℕ) : ℤ)
      = cof n j * (descPochhammer ℤ j).eval (m : ℤ) := by
  have hchoose : ((m.choose j : ℕ) : ℤ) * (((j.factorial : ℕ)) : ℤ)
      * ((((m - j).factorial : ℕ)) : ℤ) = (((m.factorial : ℕ)) : ℤ) := by
    have h := Nat.choose_mul_factorial_mul_factorial hjm
    exact_mod_cast h
  have hfall : (descPochhammer ℤ j).eval (m : ℤ) * ((((m - j).factorial : ℕ)) : ℤ)
      = (((m.factorial : ℕ)) : ℤ) := by
    rw [descPochhammer_eval_eq_descFactorial, mul_comm]
    exact_mod_cast Nat.factorial_mul_descFactorial hjm
  have hcof := cof_mul_factorial n j hjn
  have hpos : ((((j.factorial : ℕ))) : ℤ) * ((((m - j).factorial : ℕ)) : ℤ) ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast Nat.factorial_ne_zero j
    · exact_mod_cast Nat.factorial_ne_zero (m - j)
  apply mul_right_cancel₀ hpos
  calc (((n.factorial : ℕ) : ℤ) * ((m.choose j : ℕ) : ℤ))
          * (↑(j.factorial) * ↑((m - j).factorial))
        = ((n.factorial : ℕ) : ℤ)
          * (((m.choose j : ℕ) : ℤ) * ↑(j.factorial) * ↑((m - j).factorial)) := by ring
    _ = ((n.factorial : ℕ) : ℤ) * (((m.factorial : ℕ)) : ℤ) := by rw [hchoose]
    _ = (cof n j * ↑(j.factorial))
          * ((descPochhammer ℤ j).eval (m : ℤ) * ↑((m - j).factorial)) := by
        rw [hcof, hfall]
    _ = (cof n j * (descPochhammer ℤ j).eval (m : ℤ))
          * (↑(j.factorial) * ↑((m - j).factorial)) := by ring

private theorem binom_expansion (u : (PowerSeries ℤ)ˣ) (m : ℕ) :
    (1 + seriesTail u) ^ m
      = ∑ j ∈ Finset.range (m + 1), PowerSeries.C (((m.choose j : ℕ)) : ℤ) * seriesTail u ^ j := by
  rw [add_comm (1 : PowerSeries ℤ) (seriesTail u), add_pow]
  apply Finset.sum_congr rfl
  intro k _
  rw [one_pow, mul_one, map_natCast, mul_comm]

private theorem dvd_truncDiff_nat (u : (PowerSeries ℤ)ˣ)
    (hu0 : PowerSeries.coeff 0 (u : PowerSeries ℤ) = 1) (n m : ℕ) :
    PowerSeries.X ^ (n + 1) ∣ truncDiff u n (m : ℤ) := by
  have hexpand : PowerSeries.C (((n.factorial : ℕ)) : ℤ)
        * (∑ j ∈ Finset.range (m + 1), PowerSeries.C (((m.choose j : ℕ)) : ℤ) * seriesTail u ^ j)
      = ∑ j ∈ Finset.range (m + 1),
        PowerSeries.C (((n.factorial : ℕ) : ℤ) * ((m.choose j : ℕ) : ℤ)) * seriesTail u ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, ← map_mul]
  simp only [truncDiff, truncSum, unit_pow_natCast, binom_expansion, hexpand]
  rcases le_total m n with hmn | hnm
  · have hsub : ∑ j ∈ Finset.range (n + 1),
          PowerSeries.C (cof n j * (descPochhammer ℤ j).eval (m : ℤ)) * seriesTail u ^ j
        = ∑ j ∈ Finset.range (m + 1),
          PowerSeries.C (cof n j * (descPochhammer ℤ j).eval (m : ℤ)) * seriesTail u ^ j := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hmn)]
      have hzero : ∑ j ∈ Finset.Ico (m + 1) (n + 1),
          PowerSeries.C (cof n j * (descPochhammer ℤ j).eval (m : ℤ)) * seriesTail u ^ j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_Ico] at hj
        rw [descPochhammer_eval_natCast_of_lt (by omega : m < j), mul_zero, map_zero, zero_mul]
      rw [hzero, add_zero]
    rw [hsub]
    have hterms : ∀ j ∈ Finset.range (m + 1),
        PowerSeries.C (((n.factorial : ℕ) : ℤ) * ((m.choose j : ℕ) : ℤ)) * seriesTail u ^ j
          = PowerSeries.C (cof n j * (descPochhammer ℤ j).eval (m : ℤ)) * seriesTail u ^ j := by
      intro j hj
      rw [Finset.mem_range] at hj
      congr 1
      congr 1
      exact natCoeff_identity n m j (by omega) (by omega)
    rw [Finset.sum_congr rfl hterms, sub_self]
    exact dvd_zero _
  · have hsplit : ∑ j ∈ Finset.range (m + 1),
          PowerSeries.C (((n.factorial : ℕ) : ℤ) * ((m.choose j : ℕ) : ℤ)) * seriesTail u ^ j
        = ∑ j ∈ Finset.range (n + 1),
            PowerSeries.C (((n.factorial : ℕ) : ℤ) * ((m.choose j : ℕ) : ℤ)) * seriesTail u ^ j
          + ∑ j ∈ Finset.Ico (n + 1) (m + 1),
            PowerSeries.C (((n.factorial : ℕ) : ℤ) * ((m.choose j : ℕ) : ℤ)) *
              seriesTail u ^ j := by
      rw [Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hnm)]
    rw [hsplit]
    have hterms : ∀ j ∈ Finset.range (n + 1),
        PowerSeries.C (((n.factorial : ℕ) : ℤ) * ((m.choose j : ℕ) : ℤ)) * seriesTail u ^ j
          = PowerSeries.C (cof n j * (descPochhammer ℤ j).eval (m : ℤ)) * seriesTail u ^ j := by
      intro j hj
      rw [Finset.mem_range] at hj
      congr 1
      congr 1
      exact natCoeff_identity n m j (by omega) (by omega)
    rw [Finset.sum_congr rfl hterms, add_sub_cancel_left]
    apply Finset.dvd_sum
    intro j hj
    rw [Finset.mem_Ico] at hj
    have h1 : PowerSeries.X ^ (n + 1) ∣ seriesTail u ^ j :=
      dvd_trans (pow_dvd_pow _ hj.1) (pow_dvd_pow_of_dvd (X_dvd_seriesTail u hu0) j)
    exact dvd_trans h1 (dvd_mul_left _ _)

-- Reindexing a sum by shifting the summation variable down by one.
private theorem shift_sum (n : ℕ) (F G : ℕ → PowerSeries ℤ) (hG0 : G 0 = 0)
    (hG : ∀ j, j < n → G (j + 1) = F j) (B : PowerSeries ℤ) (hB : F n = B) :
    ∑ j ∈ Finset.range (n + 1), F j = ∑ j ∈ Finset.range (n + 1), G j + B := by
  rw [Finset.sum_range_succ F n, hB]
  have hEq : ∑ j ∈ Finset.range n, F j = ∑ j ∈ Finset.range (n + 1), G j := by
    rw [Finset.sum_range_succ' G n, hG0, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    exact (hG j hj).symm
  rw [hEq]

private theorem cof_descPochhammer_succ (n i : ℕ) (z : ℤ) (h : i + 1 ≤ n) :
    cof n (i + 1) * (descPochhammer ℤ (i + 1)).eval (z + 1)
      = cof n (i + 1) * (descPochhammer ℤ (i + 1)).eval z
        + cof n i * (descPochhammer ℤ i).eval z := by
  have hfall := descPochhammer_eval_succ_add_one z i
  have hcof := cof_succ_mul n i h
  have hmul : cof n (i + 1) * (((i : ℤ) + 1) * (descPochhammer ℤ i).eval z)
      = cof n i * (descPochhammer ℤ i).eval z := by
    rw [← mul_assoc, hcof]
  rw [hfall, mul_add, hmul]

private theorem truncSum_step (u : (PowerSeries ℤ)ˣ) (n : ℕ) (z : ℤ) :
    truncSum u n (z + 1) = truncSum u n z * (1 + seriesTail u)
      - PowerSeries.C (cof n n * (descPochhammer ℤ n).eval z) * seriesTail u ^ (n + 1) := by
  set F : ℕ → PowerSeries ℤ :=
    fun j => PowerSeries.C (cof n j * (descPochhammer ℤ j).eval z) * seriesTail u ^ (j + 1) with hF
  set G : ℕ → PowerSeries ℤ := fun j =>
    if j = 0 then 0
    else PowerSeries.C (cof n (j - 1) * (descPochhammer ℤ (j - 1)).eval z) *
      seriesTail u ^ j with hG
  set B : PowerSeries ℤ :=
    PowerSeries.C (cof n n * (descPochhammer ℤ n).eval z) * seriesTail u ^ (n + 1) with hB
  have hAF : truncSum u n z * seriesTail u = ∑ j ∈ Finset.range (n + 1), F j := by
    simp only [truncSum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [hF]
    rw [mul_assoc, ← pow_succ]
  have hG0 : G 0 = 0 := by
    rw [hG]
    simp
  have hGs : ∀ j, j < n → G (j + 1) = F j := by
    intro j _
    have hne : j + 1 ≠ 0 := by omega
    simp only [hG, hF, hne, ↓reduceIte, Nat.add_sub_cancel]
  have hBn : F n = B := by rw [hF, hB]
  have hGB : ∑ j ∈ Finset.range (n + 1), F j
      = ∑ j ∈ Finset.range (n + 1), G j + B := shift_sum n F G hG0 hGs B hBn
  have hterm : ∀ j ∈ Finset.range (n + 1),
      PowerSeries.C (cof n j * (descPochhammer ℤ j).eval (z + 1)) * seriesTail u ^ j
        = PowerSeries.C (cof n j * (descPochhammer ℤ j).eval z) * seriesTail u ^ j + G j := by
    intro j hj
    match j with
    | 0 => simp [hG]
    | i + 1 =>
      have hne : i + 1 ≠ 0 := by omega
      simp only [hG, hne, ↓reduceIte, Nat.add_sub_cancel]
      have hmem : i + 1 ≤ n := by
        rw [Finset.mem_range] at hj
        omega
      have hpas := cof_descPochhammer_succ n i z hmem
      rw [← add_mul, ← map_add, ← hpas]
  have hAS : truncSum u n z + ∑ j ∈ Finset.range (n + 1), G j = truncSum u n (z + 1) := by
    simp only [truncSum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact (hterm j hj).symm
  have hA : truncSum u n z * (1 + seriesTail u) =
      truncSum u n z + ∑ j ∈ Finset.range (n + 1), F j := by
    rw [mul_add, mul_one, hAF]
  rw [hA, hGB, ← hAS, hB]
  abel

private theorem truncDiff_step (u : (PowerSeries ℤ)ˣ) (n : ℕ) (z : ℤ) :
    truncDiff u n (z + 1) = truncDiff u n z * (1 + seriesTail u)
      + PowerSeries.C (cof n n * (descPochhammer ℤ n).eval z) * seriesTail u ^ (n + 1) := by
  simp only [truncDiff, unit_pow_succ, truncSum_step]
  ring

private theorem dvd_truncDiff_succ (u : (PowerSeries ℤ)ˣ)
    (hu0 : PowerSeries.coeff 0 (u : PowerSeries ℤ) = 1) (n : ℕ) (z : ℤ)
    (h : PowerSeries.X ^ (n + 1) ∣ truncDiff u n (z + 1)) :
    PowerSeries.X ^ (n + 1) ∣ truncDiff u n z := by
  have hB : PowerSeries.X ^ (n + 1)
      ∣ PowerSeries.C (cof n n * (descPochhammer ℤ n).eval z) * seriesTail u ^ (n + 1) :=
    dvd_trans (pow_dvd_pow_of_dvd (X_dvd_seriesTail u hu0) _) (dvd_mul_left _ _)
  have hmul : PowerSeries.X ^ (n + 1) ∣ truncDiff u n z * (1 + seriesTail u) := by
    have hstep := truncDiff_step u n z
    have heq : truncDiff u n z * (1 + seriesTail u) = truncDiff u n (z + 1)
        - PowerSeries.C (cof n n * (descPochhammer ℤ n).eval z) * seriesTail u ^ (n + 1) := by
      rw [hstep]
      abel
    rw [heq]
    exact dvd_sub h hB
  have hunit : (1 + seriesTail u) * (↑u⁻¹ : PowerSeries ℤ) = 1 := by
    rw [one_add_seriesTail, Units.mul_inv]
  have hfactor : truncDiff u n z
      = truncDiff u n z * (1 + seriesTail u) * ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
    rw [mul_assoc, hunit, mul_one]
  rw [hfactor]
  exact dvd_mul_of_dvd_left hmul _

private theorem dvd_truncDiff_neg (u : (PowerSeries ℤ)ˣ)
    (hu0 : PowerSeries.coeff 0 (u : PowerSeries ℤ) = 1) (n : ℕ) (t : ℕ) :
    PowerSeries.X ^ (n + 1) ∣ truncDiff u n (-(t : ℤ)) := by
  induction t with
  | zero => simpa using dvd_truncDiff_nat u hu0 n 0
  | succ t ih =>
    have h2 : (-(t : ℤ)) - 1 + 1 = -(t : ℤ) := by ring
    have hcast : (-(((t + 1 : ℕ)) : ℤ)) = (-(t : ℤ)) - 1 := by push_cast; ring
    rw [hcast]
    apply dvd_truncDiff_succ u hu0 n _
    rwa [h2]

private theorem dvd_truncDiff (u : (PowerSeries ℤ)ˣ)
    (hu0 : PowerSeries.coeff 0 (u : PowerSeries ℤ) = 1) (n : ℕ) (z : ℤ) :
    PowerSeries.X ^ (n + 1) ∣ truncDiff u n z := by
  rcases le_total 0 z with hz | hz
  · have hnat : (((z.toNat : ℕ)) : ℤ) = z := Int.toNat_of_nonneg hz
    rw [← hnat]
    exact dvd_truncDiff_nat u hu0 n z.toNat
  · have hneg : 0 ≤ -z := by omega
    have hnat : ((((-z).toNat : ℕ)) : ℤ) = -z := Int.toNat_of_nonneg hneg
    have hz2 : z = -((((-z).toNat : ℕ)) : ℤ) := by
      rw [hnat, neg_neg]
    rw [hz2]
    exact dvd_truncDiff_neg u hu0 n _

-- The counting polynomial.
private noncomputable def countPoly (u : (PowerSeries ℤ)ˣ) (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C (PowerSeries.coeff n (seriesTail u ^ j) * cof n j) * descPochhammer ℤ j

private theorem eval_sum_poly (s : Finset ℕ) (f : ℕ → Polynomial ℤ) (z : ℤ) :
    (∑ j ∈ s, f j).eval z = ∑ j ∈ s, (f j).eval z := by
  rw [← Polynomial.coe_evalRingHom, map_sum]

private theorem countPoly_eval (u : (PowerSeries ℤ)ˣ)
    (hu0 : PowerSeries.coeff 0 (u : PowerSeries ℤ) = 1) (n : ℕ) (z : ℤ) :
    (countPoly u n).eval z = (n.factorial : ℤ) *
      PowerSeries.coeff n ((u ^ z : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  have hdiv := dvd_truncDiff u hu0 n z
  have hcoeff := PowerSeries.X_pow_dvd_iff.mp hdiv n (by omega : n < n + 1)
  simp only [truncDiff, truncSum, map_sub, PowerSeries.coeff_C_mul, map_sum] at hcoeff
  have heval : (countPoly u n).eval z
      = ∑ j ∈ Finset.range (n + 1),
        (PowerSeries.coeff n (seriesTail u ^ j) * cof n j) * (descPochhammer ℤ j).eval z := by
    simp only [countPoly, eval_sum_poly, Polynomial.eval_mul, Polynomial.eval_C]
  have hmain : ((n.factorial : ℕ) : ℤ)
        * PowerSeries.coeff n ((u ^ z : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
      = ∑ j ∈ Finset.range (n + 1),
        (cof n j * (descPochhammer ℤ j).eval z) * PowerSeries.coeff n (seriesTail u ^ j) :=
    sub_eq_zero.mp hcoeff
  calc (countPoly u n).eval z
      = ∑ j ∈ Finset.range (n + 1),
        (PowerSeries.coeff n (seriesTail u ^ j) * cof n j) * (descPochhammer ℤ j).eval z := heval
    _ = ∑ j ∈ Finset.range (n + 1),
        (cof n j * (descPochhammer ℤ j).eval z) * PowerSeries.coeff n (seriesTail u ^ j) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = (n.factorial : ℤ) * PowerSeries.coeff n ((u ^ z : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) :=
      hmain.symm

private theorem countPoly_coeff_zero (u : (PowerSeries ℤ)ˣ)
    (hu0 : PowerSeries.coeff 0 (u : PowerSeries ℤ) = 1) (n : ℕ) (hn : 0 < n) :
    (countPoly u n).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, countPoly_eval u hu0]
  simp [PowerSeries.coeff_one, hn.ne']

private theorem dvd_coeff_one_of_root (P : Polynomial ℤ) (hc0 : P.coeff 0 = 0)
    (k : ℤ) (hk : k ≠ 0) (heval : P.eval k = 0) : k ∣ P.coeff 1 := by
  have hdecomp : P = P.divX * Polynomial.X := by
    have h := Polynomial.divX_mul_X_add P
    rw [hc0, Polynomial.C_0, add_zero] at h
    exact h.symm
  have hdivX0 : P.divX.eval k = 0 := by
    have h1 : P.divX.eval k * k = 0 := by
      have hcongr := congrArg (Polynomial.eval k) hdecomp
      rw [heval] at hcongr
      simpa [Polynomial.eval_mul, Polynomial.eval_X] using hcongr
    exact (mul_eq_zero.mp h1).resolve_right hk
  have hdvd := Polynomial.sub_dvd_eval_sub k 0 P.divX
  rw [hdivX0, sub_zero] at hdvd
  have heval0 : P.divX.eval 0 = P.coeff 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact Polynomial.coeff_divX
  rw [heval0, zero_sub] at hdvd
  exact dvd_neg.mp hdvd

private theorem coeff_seriesTail_pow (u : (PowerSeries ℤ)ˣ)
    (hu0 : PowerSeries.coeff 0 (u : PowerSeries ℤ) = 1) (n : ℕ) :
    PowerSeries.coeff n (seriesTail u ^ n) = PowerSeries.coeff 1 (u : PowerSeries ℤ) ^ n := by
  obtain ⟨g, hg⟩ := X_dvd_seriesTail u hu0
  have hcoeff : PowerSeries.coeff 0 g = PowerSeries.coeff 1 (u : PowerSeries ℤ) := by
    rw [← PowerSeries.coeff_succ_X_mul, ← hg]
    simp [seriesTail, PowerSeries.coeff_one]
  have hshift := PowerSeries.coeff_X_pow_mul (g ^ n) n 0
  rw [zero_add] at hshift
  rw [hg, mul_pow, hshift]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow] at hcoeff ⊢
  rw [hcoeff]

private theorem natDegree_term_le' (u : (PowerSeries ℤ)ˣ) (n j : ℕ) :
    (Polynomial.C (PowerSeries.coeff n (seriesTail u ^ j) * cof n j) * descPochhammer ℤ j).natDegree
      ≤ j := by
  refine Polynomial.natDegree_mul_le.trans ?_
  simp only [Polynomial.natDegree_C, descPochhammer_natDegree, zero_add, le_refl]

private theorem natDegree_countPoly_le (u : (PowerSeries ℤ)ˣ) (n : ℕ) :
    (countPoly u n).natDegree ≤ n := by
  simp only [countPoly]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  rw [Finset.mem_range] at hj
  exact le_trans (natDegree_term_le' u n j) (by omega : j ≤ n)

private theorem cof_self (n : ℕ) : cof n n = 1 := by
  simp only [cof, Nat.div_self (Nat.factorial_pos n), Nat.cast_one]

private theorem coeff_finset_sum (s : Finset ℕ) (f : ℕ → Polynomial ℤ) (k : ℕ) :
    (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k := by
  have h := map_sum (Polynomial.lcoeff ℤ k) f s
  rwa [Polynomial.lcoeff_apply] at h

private theorem coeff_countPoly_self (u : (PowerSeries ℤ)ˣ)
    (hu0 : PowerSeries.coeff 0 (u : PowerSeries ℤ) = 1)
    (hu1 : PowerSeries.coeff 1 (u : PowerSeries ℤ) ≠ 0) (n : ℕ) :
    (countPoly u n).coeff n ≠ 0 := by
  have hsum : (countPoly u n).coeff n
      = ∑ j ∈ Finset.range (n + 1),
        (Polynomial.C (PowerSeries.coeff n (seriesTail u ^ j) * cof n j) *
          descPochhammer ℤ j).coeff n := by
    simp only [countPoly, coeff_finset_sum]
  rw [hsum, Finset.sum_range_succ]
  have hzero : ∑ j ∈ Finset.range n,
      (Polynomial.C (PowerSeries.coeff n (seriesTail u ^ j) * cof n j) * descPochhammer ℤ j).coeff n
        = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    exact (natDegree_term_le' u n j).trans_lt hj
  have hlead : (descPochhammer ℤ n).coeff n = 1 := by
    simpa using (monic_descPochhammer ℤ n).coeff_natDegree
  rw [hzero, zero_add, Polynomial.coeff_C_mul, hlead, cof_self, mul_one, mul_one]
  rw [coeff_seriesTail_pow u hu0]
  exact pow_ne_zero n hu1

private theorem geom_half_sum (n : ℕ) :
    ∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ (j + 1)) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private theorem geom_half_sum_lt (n : ℕ) :
    ∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ (j + 1)) < 1 := by
  rw [geom_half_sum]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  linarith

private theorem abs_le_of_rpow_bound (c : ℤ) (K : ℝ) (n i : ℕ) (hi : i < n)
    (h : 2 * (|(c : ℝ)|) ^ ((1 : ℝ) / ((n : ℝ) - (i : ℝ))) ≤ K) :
    |(c : ℝ)| ≤ (K / 2) ^ (n - i) := by
  have hni : (0 : ℝ) < (n : ℝ) - (i : ℝ) := by
    have hlt : (i : ℝ) < (n : ℝ) := by exact_mod_cast hi
    linarith
  have hne : (n : ℝ) - (i : ℝ) ≠ 0 := ne_of_gt hni
  set e : ℝ := (1 : ℝ) / ((n : ℝ) - (i : ℝ)) with he
  have hAK : (|(c : ℝ)|) ^ e ≤ K / 2 := by linarith
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) e) hAK (n - i)
  have hcast : ((((n - i : ℕ))) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub hi.le
  have hem : e * ((((n - i : ℕ))) : ℝ) = 1 := by
    rw [he, hcast, one_div_mul_cancel hne]
  have hLHS : ((|(c : ℝ)|) ^ e) ^ (n - i) = |(c : ℝ)| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), hem, Real.rpow_one]
  rw [hLHS] at hpow
  exact hpow

private theorem abs_bound_of_root (P : Polynomial ℤ) (n : ℕ) (hdeg : P.natDegree ≤ n)
    (hcn : P.coeff n ≠ 0) (k : ℤ) (hk : k ≠ 0) (heval : P.eval k = 0) :
    ∃ i < n, (|k| : ℝ) < 2 * (|P.coeff i| : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - (i : ℝ))) := by
  have hsum := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) k
  rw [heval, Finset.sum_range_succ] at hsum
  have hsplit : P.coeff n * k ^ n
      = -∑ i ∈ Finset.range n, P.coeff i * k ^ i :=
    eq_neg_of_add_eq_zero_right hsum.symm
  have hsplitR : (P.coeff n : ℝ) * (k : ℝ) ^ n
      = -∑ i ∈ Finset.range n, (P.coeff i : ℝ) * (k : ℝ) ^ i := by
    exact_mod_cast hsplit
  have habs : |(P.coeff n : ℝ)| * |(k : ℝ)| ^ n
      ≤ ∑ i ∈ Finset.range n, |(P.coeff i : ℝ)| * |(k : ℝ)| ^ i := by
    have h2 : |(P.coeff n : ℝ)| * |(k : ℝ)| ^ n
        = |∑ i ∈ Finset.range n, (P.coeff i : ℝ) * (k : ℝ) ^ i| := by
      have h3 := congrArg (abs : ℝ → ℝ) hsplitR
      rwa [abs_mul, abs_pow, abs_neg] at h3
    rw [h2]
    calc |∑ i ∈ Finset.range n, (P.coeff i : ℝ) * (k : ℝ) ^ i|
        ≤ ∑ i ∈ Finset.range n, |(P.coeff i : ℝ) * (k : ℝ) ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range n, |(P.coeff i : ℝ)| * |(k : ℝ)| ^ i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [abs_mul, abs_pow]
  by_contra hcon
  have hcon' : ∀ i, i < n →
      2 * (|(P.coeff i : ℝ)|) ^ ((1 : ℝ) / ((n : ℝ) - (i : ℝ)))
        ≤ |(k : ℝ)| := by
    intro i hi
    apply le_of_not_gt
    intro hlt
    exact hcon ⟨i, hi, hlt⟩
  have hterm : ∀ i ∈ Finset.range n,
      |(P.coeff i : ℝ)| * |(k : ℝ)| ^ i
        ≤ |(k : ℝ)| ^ n * (1 / 2 : ℝ) ^ (n - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hAi := abs_le_of_rpow_bound (P.coeff i) |(k : ℝ)| n i hi (hcon' i hi)
    have hKi : (0 : ℝ) ≤ |(k : ℝ)| ^ i := by positivity
    have hmi : (n - i) + i = n := by omega
    have hcalc : (|(k : ℝ)| / 2) ^ (n - i) * |(k : ℝ)| ^ i
        = |(k : ℝ)| ^ n * (1 / 2 : ℝ) ^ (n - i) := by
      have h2 : ((1 / 2 : ℝ) ^ (n - i)) = 1 / (2 : ℝ) ^ (n - i) := by
        rw [div_pow, one_pow]
      rw [div_pow, h2, div_mul_eq_mul_div, mul_one_div, ← pow_add, hmi]
    calc |(P.coeff i : ℝ)| * |(k : ℝ)| ^ i
        ≤ (|(k : ℝ)| / 2) ^ (n - i) * |(k : ℝ)| ^ i :=
          mul_le_mul_of_nonneg_right hAi hKi
      _ = |(k : ℝ)| ^ n * (1 / 2 : ℝ) ^ (n - i) := hcalc
  have hsum_le : ∑ i ∈ Finset.range n, |(P.coeff i : ℝ)| * |(k : ℝ)| ^ i
      ≤ |(k : ℝ)| ^ n * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (n - i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact hterm i hi
  have hreindex : ∑ i ∈ Finset.range n, ((1 / 2 : ℝ) ^ (n - i))
      = ∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ (j + 1)) := by
    rw [← Finset.sum_range_reflect (fun i => (1 / 2 : ℝ) ^ (n - i)) n]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    congr 1
    omega
  have hS_lt1 : ∑ i ∈ Finset.range n, ((1 / 2 : ℝ) ^ (n - i)) < 1 := by
    rw [hreindex]
    exact geom_half_sum_lt n
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hKn_pos : (0 : ℝ) < |(k : ℝ)| ^ n := pow_pos (abs_pos.mpr hkR) n
  have hcn1 : (1 : ℝ) ≤ |(P.coeff n : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |P.coeff n| := by
      have hpos : 0 < |P.coeff n| := abs_pos.mpr hcn
      omega
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|P.coeff n| : ℤ) : ℝ) := by exact_mod_cast h1
    rwa [Int.cast_one, Int.cast_abs] at h2
  have hchain1 : |(P.coeff n : ℝ)| * |(k : ℝ)| ^ n < |(k : ℝ)| ^ n * 1 := by
    calc |(P.coeff n : ℝ)| * |(k : ℝ)| ^ n
        ≤ ∑ i ∈ Finset.range n, |(P.coeff i : ℝ)| * |(k : ℝ)| ^ i := habs
      _ ≤ |(k : ℝ)| ^ n * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (n - i) := hsum_le
      _ < |(k : ℝ)| ^ n * 1 := mul_lt_mul_of_pos_left hS_lt1 hKn_pos
  have hchain2 : |(k : ℝ)| ^ n * 1 ≤ |(P.coeff n : ℝ)| * |(k : ℝ)| ^ n := by
    calc |(k : ℝ)| ^ n * 1 = |(k : ℝ)| ^ n := mul_one _
      _ ≤ |(P.coeff n : ℝ)| * |(k : ℝ)| ^ n := by
          have hle := mul_le_mul_of_nonneg_right hcn1 (le_of_lt hKn_pos)
          rwa [one_mul] at hle
  have hcontra : |(P.coeff n : ℝ)| * |(k : ℝ)| ^ n
      < |(P.coeff n : ℝ)| * |(k : ℝ)| ^ n :=
    lt_of_lt_of_le hchain1 hchain2
  exact lt_irrefl _ hcontra

private theorem coeff_zero_unit_zpow (u : (PowerSeries ℤ)ˣ)
    (hu0 : PowerSeries.coeff 0 (u : PowerSeries ℤ) = 1) (k : ℤ) :
    PowerSeries.coeff 0 ((u ^ k : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
  have h1 : Units.map PowerSeries.constantCoeff.toMonoidHom u = 1 := by
    apply Units.ext
    change PowerSeries.constantCoeff (u : PowerSeries ℤ) = 1
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hmap := map_zpow (Units.map PowerSeries.constantCoeff.toMonoidHom) u k
  rw [h1, one_zpow] at hmap
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact congrArg Units.val hmap

private theorem integer_root_of_unit (u : (PowerSeries ℤ)ˣ)
    (hu0 : PowerSeries.coeff 0 (u : PowerSeries ℤ) = 1)
    (hu1 : PowerSeries.coeff 1 (u : PowerSeries ℤ) ≠ 0) (n : ℕ) :
    ∃ P : Polynomial ℤ, (∀ z : ℤ, P.eval z = (n.factorial : ℤ) *
      PowerSeries.coeff n ((u ^ z : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) ∧
      ∀ k : ℤ, k ≠ 0 → PowerSeries.coeff n ((u ^ k : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 0 →
        k ∣ P.coeff 1 ∧
          ∃ i < n, (|k| : ℝ) < 2 * (|P.coeff i| : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - i)) := by
  refine ⟨countPoly u n, countPoly_eval u hu0 n, ?_⟩
  intro k hk h0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coeff_zero_unit_zpow u hu0] at h0
    exact (one_ne_zero h0).elim
  · have heval : (countPoly u n).eval k = 0 := by rw [countPoly_eval u hu0, h0, mul_zero]
    exact ⟨dvd_coeff_one_of_root _ (countPoly_coeff_zero u hu0 n hn) k hk heval,
      abs_bound_of_root _ n (natDegree_countPoly_le u n) (coeff_countPoly_self u hu0 hu1 n)
        k hk heval⟩

/-- **Integer zeros of the sums-of-squares counting polynomial.** For an integer $k$ and $n \ge 0$,
let $r_k(n)$ be the coefficient of $q^n$ in $\theta(q)^k$, where $\theta$ is the square theta
series. For every $n \ge 0$ there is a polynomial $P(z) = \sum_i c_i z^i$ with integer
coefficients such that $P(z) = n! \, r_z(n)$ for every integer $z$, and every nonzero integer $k$
with $r_k(n) = 0$ divides $c_1$ and satisfies $|k| < 2 |c_i|^{1/(n-i)}$ for some $i$ with
$0 \le i < n$.

Equivalently, $|k| < 2 R_n$ with $R_n = \max_{0 \le i \le n-1} |c_i|^{1/(n-i)}$.

Source: Alegri and Christopher, *On Formulas, Recurrences, and Congruences for
Representations of Integers as Sums of Squares and Triangular Numbers*, INTEGERS
26 (2026), Article A93, Theorem 9 (`integers-2026-A93-thm-9`). -/
public theorem sumOfSquaresRepCount_integer_root (n : ℕ) :
    ∃ P : Polynomial ℤ, (∀ z : ℤ, P.eval z = n.factorial * sumOfSquaresRepCount z n) ∧
      ∀ k : ℤ, k ≠ 0 → sumOfSquaresRepCount k n = 0 →
        k ∣ P.coeff 1 ∧
          ∃ i < n, (|k| : ℝ) < 2 * (|P.coeff i| : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - i)) := by
  have h := integer_root_of_unit isUnit_squareThetaSeries.unit
    (by rw [IsUnit.unit_spec]; exact coeff_squareThetaSeries_small.1)
    (by rw [IsUnit.unit_spec, coeff_squareThetaSeries_small.2.1]; norm_num) n
  simpa only [sumOfSquaresRepCount_eq_coeff_of_unit isUnit_squareThetaSeries.unit
    (IsUnit.unit_spec _)] using h

/-- **Integer roots of triangular representation numbers.** For an integer $k$, let $t_k(n)$ be the
coefficient of $q^n$ in $\psi(q)^k$, where $\psi(q) = \sum_{m \ge 0} q^{m(m+1)/2}$. For every
natural number $n$ there is a polynomial $P(z) = \sum_i a_i z^i$ with integer coefficients such that
$P(z) = n!\, t_z(n)$ for every integer $z$, and every nonzero integer $k$ with $t_k(n) = 0$ divides
$a_1$ and satisfies $|k| < 2 |a_i|^{1/(n-i)}$ for some $i < n$.

For $n \ge 1$ the bound says $|k| < 2 \max_{0 \le i \le n-1} |a_i|^{1/(n-i)}$.

Source: Alegri and Christopher, *On Formulas, Recurrences, and Congruences for
Representations of Integers as Sums of Squares and Triangular Numbers*, INTEGERS
26 (2026), Article A93, Theorem 10 (`integers-2026-A93-thm-10`). -/
public theorem sumOfTriangularRepCount_integer_root (n : ℕ) :
    ∃ P : Polynomial ℤ, (∀ z : ℤ, P.eval z = n.factorial * sumOfTriangularRepCount z n) ∧
      ∀ k : ℤ, k ≠ 0 → sumOfTriangularRepCount k n = 0 →
        k ∣ P.coeff 1 ∧
          ∃ i < n, (|k| : ℝ) < 2 * (|P.coeff i| : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - i)) := by
  have h := integer_root_of_unit isUnit_triangularThetaSeries.unit
    (by rw [IsUnit.unit_spec]; exact coeff_triangularThetaSeries_small.1)
    (by rw [IsUnit.unit_spec, coeff_triangularThetaSeries_small.2.1]; norm_num) n
  simpa only [sumOfTriangularRepCount_eq_coeff_of_unit isUnit_triangularThetaSeries.unit
    (IsUnit.unit_spec _)] using h

end

end MetaMathlibExt
