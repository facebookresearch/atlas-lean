/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CompositionsOddPartsCyclicCompositionCountModEqSumLogSeriesMod
-- Use the existing colored rotation formula and its coefficient and power-sum proofs.
import all MathlibExt.Combinatorics.Enumerative.CompositionsOddPartsCyclicCompositionCountModEqSumLogSeriesMod
import all MathlibExt.Combinatorics.Enumerative.CompositionsOddPartsCompositionCountModIdEq
import all MathlibExt.Combinatorics.Enumerative.CompositionsOddPartsCompositionCountModOddEq
public import MathlibExt.NumberTheory.LucasSequence
import MathlibExt.NumberTheory.LucasOddIndexCubicSums
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The odd core of Bowman's cyclic composition defect

The cyclic count is a totient-weighted average of circular counts. The circular count with
one color per unit of part size agrees with the odd-part circular count at twice the size.
In the difference of the two cyclic averages the only surviving divisors have the full
power of two of the doubled size. This leaves precisely the cyclic count of the odd core.
-/

namespace MetaMathlibExt

open PowerSeries Finset

private abbrev oddMult := setMultiplicity {a | Odd a}

-- For unrestricted length, the logarithmic coefficient is the circular count divided by n.
private theorem coeff_bridge (μ : ℕ → ℕ) {n : ℕ}
    (hc : (circularCompositionCountMod μ 1 0 n : ℚ) =
      ∑ j ∈ range (n + 1), (n : ℚ) / j * coeff n (partSeries μ ^ j)) :
    (n : ℚ) * coeff n ((logSeriesMod 1 0).subst (partSeries μ)) =
      circularCompositionCountMod μ 1 0 n := by
  rw [coeff_logSeriesMod_subst, mul_sum, hc]
  apply sum_congr rfl; intro j _
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj, Nat.mod_one, div_eq_mul_inv, mul_assoc]

private theorem burnside_scaled (μ : ℕ → ℕ) {n : ℕ} (hn : 0 < n)
    (bridge : ∀ t : ℕ, 0 < t → (t : ℚ) * coeff t ((logSeriesMod 1 0).subst (partSeries μ)) =
      circularCompositionCountMod μ 1 0 t) :
    (n : ℚ) * cyclicCompositionCountMod μ 1 0 n =
      ∑ k ∈ n.divisors, (k.totient : ℚ) * circularCompositionCountMod μ 1 0 (n / k) := by
  rw [cyclicCompositionCountMod_eq_sum_logSeriesMod_mult μ (by decide : 0 < 1), mul_sum]
  apply sum_congr rfl; intro k hk
  have hd := Nat.dvd_of_mem_divisors hk
  have hp := Nat.pos_of_mem_divisors hk
  have hq := Nat.div_pos (Nat.le_of_dvd hn hd) hp
  rw [← bridge _ hq]
  simp only [Nat.mod_one, filter_true, range_one, sum_singleton]
  have eq : (n : ℚ) = (n / k : ℕ) * (k : ℚ) := by exact_mod_cast (Nat.div_mul_cancel hd).symm
  conv_lhs => lhs; rw [eq]
  field_simp

private theorem scaled_odd {n : ℕ} (hn : 0 < n) :
    (n : ℚ) * cyclicCompositionCountMod oddMult 1 0 n =
      ∑ k ∈ n.divisors, (k.totient : ℚ) * circularCompositionCountMod oddMult 1 0 (n / k) :=
  burnside_scaled oddMult hn (fun t ht ↦ coeff_bridge _ (by
    simpa only [one_mul, zero_add] using
      odd_circular_eq_power_sum (m := 1) (q := 0) (by decide) ht))

private theorem scaled_colors {n : ℕ} (hn : 0 < n) :
    (n : ℚ) * cyclicCompositionCountMod id 1 0 n =
      ∑ k ∈ n.divisors, (k.totient : ℚ) * circularCompositionCountMod id 1 0 (n / k) :=
  burnside_scaled id hn (fun t ht ↦ coeff_bridge _ (by
    simpa only [one_mul, zero_add] using id_circular_eq_power_sum (m := 1) (q := 0) (by decide) ht))

private theorem circular_double {n : ℕ} (hn : 0 < n) :
    circularCompositionCountMod id 1 0 n = circularCompositionCountMod oddMult 1 0 (2 * n) := by
  have h := (compositionCountMod_id_eq (m := 1) (q := 0) (by decide) hn).2.1
  have a := (compositionCountMod_odd_eq (m := 2) (q := 0) (n := 2 * n) (by decide) (by omega)).2.2
  have b := (compositionCountMod_odd_eq (m := 1) (q := 0) (n := 2 * n) (by decide) (by omega)).2.2
  have eq : compositionHalfIndexSet 2 (2 * n) 0 = compositionHalfIndexSet 1 (2 * n) 0 := by
    ext k; simp [mem_compositionHalfIndexSet, Int.ModEq, Nat.cast_mul]
  rw [eq] at a
  have e := a.trans b.symm
  exact h.trans (by exact_mod_cast e)

private theorem circular_lucas {n : ℕ} (hn : 0 < n) :
    (circularCompositionCountMod oddMult 1 0 n : ℚ) =
      lucasNumber n - (if Even n then 2 else 0 : ℚ) := by
  have h := (compositionCountMod_odd_eq (m := 1) (q := 0) (by decide) hn).2.1
  have luc : Polynomial.aeval (1 : ℂ)
      (generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 n) = (lucasNumber n : ℂ) := by
    simpa using (Polynomial.aeval_algebraMap_apply ℂ (1 : ℝ)
      (generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 n)).trans
        (congrArg (algebraMap ℝ ℂ) (aeval_one_lucasPoly hn))
  by_cases he : Even n
  · simp [he.neg_one_pow, luc] at h
    simpa [he] using (show (circularCompositionCountMod oddMult 1 0 n : ℚ) = lucasNumber n - 2 by
      exact_mod_cast (by linear_combination h :
        (circularCompositionCountMod oddMult 1 0 n : ℂ) = lucasNumber n - 2))
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    simp [ho.neg_one_pow, luc] at h
    simpa [he] using (show (circularCompositionCountMod oddMult 1 0 n : ℚ) = lucasNumber n by
      exact_mod_cast h)

private def weighted (F : ℕ → ℚ) (n : ℕ) := ∑ k ∈ n.divisors, (k.totient : ℚ) * F (n / k)

-- Separate the two-adic exponent of a divisor from its odd part.
private theorem weighted_split (F : ℕ → ℚ) {u : ℕ} (hu : Odd u) (a : ℕ) :
    weighted F (2 ^ a * u) = ∑ j ∈ range (a + 1), ∑ d ∈ u.divisors,
      (((2 ^ j).totient : ℕ) : ℚ) * d.totient * F (2 ^ (a - j) * (u / d)) := by
  have cop := Nat.coprime_two_left.mpr hu
  rw [weighted, (cop.pow_left a).divisors_mul, sum_map]
  change (∑ x ∈ ((2 ^ a).divisors ×ˢ u.divisors).attach,
    ((x.val.1 * x.val.2).totient : ℚ) * F (2 ^ a * u / (x.val.1 * x.val.2))) = _
  let term (z : ℕ × ℕ) := ((z.1 * z.2).totient : ℚ) * F (2 ^ a * u / (z.1 * z.2))
  rw [sum_attach _ term, sum_product, Nat.sum_divisors_prime_pow Nat.prime_two]
  dsimp only [term]
  apply sum_congr rfl; intro j hj
  apply sum_congr rfl; intro d hd
  have ja : j ≤ a := by simpa using hj
  have du := Nat.dvd_of_mem_divisors hd
  rw [Nat.totient_mul ((cop.coprime_dvd_right du).pow_left j), Nat.cast_mul,
    Nat.mul_div_mul_comm (pow_dvd_pow 2 ja) du, Nat.pow_div ja (by decide : 0 < 2)]

-- On doubling, the old divisor layers keep their totients and see twice the quotient.
-- The single new layer has totient 2 ^ a times that of its odd divisor.
private theorem weighted_double (F : ℕ → ℚ) {u : ℕ} (hu : Odd u) (a : ℕ) :
    weighted F (2 ^ (a + 1) * u) = weighted (fun j ↦ F (2 * j)) (2 ^ a * u) +
      (2 : ℚ) ^ a * weighted F u := by
  rw [weighted_split F hu, weighted_split (fun j ↦ F (2 * j)) hu, sum_range_succ]
  congr 1
  · apply sum_congr rfl; intro j hj
    have h : a + 1 - j = a - j + 1 := by have := mem_range.mp hj; omega
    simp only [h, pow_succ, Nat.mul_left_comm, Nat.mul_comm]
  · rw [weighted, mul_sum]
    apply sum_congr rfl; intro d _
    rw [Nat.totient_prime_pow_succ Nat.prime_two]
    simp; ring

private abbrev circ (μ : ℕ → ℕ) (n : ℕ) : ℚ := circularCompositionCountMod μ 1 0 n

/-- **Totient average for cyclic compositions into odd parts.**
For $n>0$, multiply the number of odd-part cyclic compositions by $n$. The result is the
sum over $k\mid n$ of $\varphi(k)$ times the number of odd-part circular compositions of
$n / k$. Circular compositions retain the labelled circle; cyclic ones identify rotations.

Source: Bowman, [*Compositions with an Odd Number of Parts, and Other Congruences*, Theorem 3 and its proof, pp. 9–11](https://cs.uwaterloo.ca/journals/JIS/VOL27/Bowman/bowman4.pdf#page=9),
for the logarithmic series and the circular-to-cyclic divisor relation. -/
public theorem cyclicOddComposition_mul_eq_sum_circular {n : ℕ} (hn : 0 < n) :
    n * (cyclicCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 n : ℚ) =
      ∑ k ∈ n.divisors, (k.totient : ℚ) *
        circularCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 (n / k) := scaled_odd hn

/-- **Totient–Lucas formula for odd-part cyclic compositions of any positive size.**
For $n>0$, the cyclic count $d_O(n)$ satisfies
$n d_O(n)=\sum_{k\mid n}\varphi(k)(L_{n / k}-2[2\mid n / k])$. The parity correction concerns
*the quotient*, not the divisor. For odd $n$ it vanishes in every summand.

Source: Bowman, [Theorem 3 (pp. 9–11) and Theorem 13 (pp. 23–24)](https://cs.uwaterloo.ca/journals/JIS/VOL27/Bowman/bowman4.pdf#page=23),
for the cyclic divisor average and the odd-part circular count. This formula combines them. -/
public theorem cyclicOddComposition_mul_eq_lucas_sum {n : ℕ} (hn : 0 < n) :
    (n : ℚ) * cyclicCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 n =
      ∑ k ∈ n.divisors, (k.totient : ℚ) * (lucasNumber (n / k) -
        (if Even (n / k) then 2 else 0 : ℚ)) := by
  rw [cyclicOddComposition_mul_eq_sum_circular hn]; apply sum_congr rfl; intro k hk
  exact congrArg (fun x : ℚ ↦ (k.totient : ℚ) * x) (circular_lucas
    (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hk)) (Nat.pos_of_mem_divisors hk)))

/-- **Lucas formula for cyclic compositions of an odd integer.**
For odd $u$, the number of cyclic compositions of $u$ into odd parts equals the average
$u^{-1}\sum_{d\mid u}\varphi(d)L_{u/d}$, where $L$ is the Lucas sequence with $L_0=2$ and
$L_1=1$. Rotation classes of nonempty compositions are counted once, including periodic ones.

Source: Bowman, [Theorem 22, pp. 32–33](https://cs.uwaterloo.ca/journals/JIS/VOL27/Bowman/bowman4.pdf#page=32),
specialized to odd total size. -/
public theorem cyclicOddComposition_eq_lucas_average {u : ℕ} (hu : Odd u) :
    (cyclicCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 u : ℚ) =
      (1 / u : ℚ) * ∑ k ∈ u.divisors, (k.totient : ℚ) * lucasNumber (u / k) := by
  have hp : 0 < u := by obtain ⟨a, e⟩ := hu; omega
  have h := cyclicOddComposition_mul_eq_lucas_sum hp
  have replace : (∑ k ∈ u.divisors, (k.totient : ℚ) * (lucasNumber (u / k) -
      (if Even (u / k) then 2 else 0 : ℚ))) =
        ∑ k ∈ u.divisors, (k.totient : ℚ) * lucasNumber (u / k) := by
    apply sum_congr rfl; intro k hk
    have ho := hu.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk))
    simp [Nat.not_even_iff_odd.mpr ho]
  rw [← replace, ← h]
  field_simp

private theorem defect_pow_mul (a u : ℕ) (hu : Odd u) :
    (2 * cyclicCompositionCountMod oddMult 1 0 (2 * (2 ^ a * u)) -
      cyclicCompositionCountMod id 1 0 (2 ^ a * u) : ℤ) =
        cyclicCompositionCountMod oddMult 1 0 u := by
  let n := 2 ^ a * u
  have up : 0 < u := by obtain ⟨d, e⟩ := hu; omega
  have np : 0 < n := by dsimp [n]; positivity
  have o : ((2 * n : ℕ) : ℚ) * cyclicCompositionCountMod oddMult 1 0 (2 * n) =
      weighted (circ oddMult) (2 * n) := scaled_odd (by omega)
  have c : (n : ℚ) * cyclicCompositionCountMod id 1 0 n =
      weighted (fun i ↦ circ oddMult (2 * i)) n := by
    rw [scaled_colors np, weighted]
    apply sum_congr rfl; intro k hk
    rw [circular_double (Nat.div_pos (Nat.le_of_dvd np (Nat.dvd_of_mem_divisors hk))
      (Nat.pos_of_mem_divisors hk))]
  have d : (u : ℚ) * cyclicCompositionCountMod oddMult 1 0 u = weighted (circ oddMult) u :=
    scaled_odd up
  have split := weighted_double (circ oddMult) hu a
  rw [← show 2 * n = 2 ^ (a + 1) * u by dsimp [n]; ring, ← c, ← d] at split
  rw [← o] at split
  have e : (n : ℚ) = (2 : ℚ)^a * u := by simp [n]
  have mulEq : (n : ℚ) * (2 * cyclicCompositionCountMod oddMult 1 0 (2 * n) -
      cyclicCompositionCountMod id 1 0 n : ℚ) =
        n * (cyclicCompositionCountMod oddMult 1 0 u : ℚ) := by
    push_cast at split
    linear_combination split - (cyclicCompositionCountMod oddMult 1 0 u : ℚ) * e
  exact_mod_cast (mul_left_cancel₀ (by exact_mod_cast np.ne' : (n : ℚ) ≠ 0) mulEq)

/-- Theorem 22: for `n ≥ 1`, with `n_O` the greatest odd divisor of `n` and
`d*(n) = 2 d(O; 2n) - d(ℕ_[ν]; n)` (the paper's identification of the coefficients of
`h*(x)`), `d*(n) = d(O; n_O) = (1/n_O)∑_{k ∣ n_O} φ(k) L_{n_O/k}` (`L` the Lucas numbers).

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 22 (`jis-2024-24.3.6-thm-22`). -/
public theorem cyclicCompositionCount_dual_defect_eq {n : ℕ} (hn : 0 < n) :
    (2 * cyclicCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 (2 * n)
        - cyclicCompositionCountMod id 1 0 n : ℤ)
        = cyclicCompositionCountMod (setMultiplicity {a | Odd a}) 1 0
            (n / 2 ^ n.factorization 2) ∧
      (cyclicCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 (n / 2 ^ n.factorization 2)
          : ℚ)
        = (1 / (n / 2 ^ n.factorization 2 : ℕ) : ℚ)
          * ∑ k ∈ (n / 2 ^ n.factorization 2).divisors,
              (Nat.totient k : ℚ) * lucasNumber ((n / 2 ^ n.factorization 2) / k) := by
  let a := n.factorization 2
  let u := n / 2 ^ a
  have eq : 2 ^ a * u = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have odd : Odd u := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hn.ne')
  exact ⟨by simpa only [eq] using defect_pow_mul a u odd, cyclicOddComposition_eq_lucas_average odd⟩

end MetaMathlibExt
