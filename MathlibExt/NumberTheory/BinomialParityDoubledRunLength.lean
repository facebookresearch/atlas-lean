/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.NumberTheory.BinomialModTwoRunLength
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.RunLengthTransformLinearRecurrence

/-!
# Binomial parity sums for the doubled positive integers and the period `(1, 1, 0)`

For every natural number $n$, the sum of the residues of $\binom{n+3k}{6k}\binom{n}{k}$
modulo $2$, for $0 \le k \le n$, is the product of $\lfloor \ell/2 \rfloor+1$ over the lengths
$\ell$ of the runs of ones in the binary expansion of $n$.

The proof uses the binary digit criterion from Lucas's theorem and tracks the carries in
$n+3k$ and $6k$ from the least significant end. At a zero digit the remaining counts factor
through the initial carry state, so each run contributes independently. For all natural `n`,
the analogous sum for $\binom{8k-2n}{n+k}\binom{n}{k}$ is the product, over the lengths $\ell$
of the runs of ones, of $0$ if $\ell \equiv 2 \pmod 3$ and $1$ otherwise (the run length
transform of $1, 1, 0, 1, 1, 0, \dots$, indexed from $0$).
Here a negative top entry contributes zero; the signed carry recurrence reduces to three
states with a cyclic update on a one digit and a reset on a zero digit. Their matrices
agree with the public linear representation for a run length transform.

For every natural number $n$, reversing the first binomial coefficient in the doubled-integer
sum instead gives run weights $1$ for even lengths $ℓ$ and $(ℓ+1)/2$ for odd lengths. The six
carry counts in this case agree with the order-four companion representation.

## References

* Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
  2-Regular Sequences*, INTEGERS 24 (2024), Article A73, pp. 1–17, Definition 1,
  Section 2 (equations (3)–(4)), Theorem 1 (p. 5), Theorem 8 (p. 9), and Theorem 15 (p. 12).
  Theorem 14 (p. 12) is the case with the first binomial coefficient reversed.
  https://math.colgate.edu/~integers/y73/y73.pdf
* Édouard Lucas, *Théorie des fonctions numériques simplement périodiques*,
  American Journal of Mathematics 1 (1878), pp. 184–196, 197–240, 289–321.
  The single-digit congruence is used via `Choose.choose_modEq_choose_mod_mul_choose_div_nat`.
-/

namespace MetaMathlibExt

-- Split a sum by the low bit, padding with a zero-weight odd index if necessary.
private theorem sum_low_bits (n a : ℕ) (ha : a < 2) (f : ℕ → ℕ)
    (hpad : a = 0 → f (2 * n + 1) = 0) :
    ∑ k ∈ Finset.range (2 * n + a + 1), f k =
      (∑ k ∈ Finset.range (n + 1), f (2 * k)) + (∑ k ∈ Finset.range (n + 1), f (2 * k + 1)) := by
  have hpadded : ∑ k ∈ Finset.range (2 * n + a + 1), f k =
      ∑ k ∈ Finset.range ((n + 1) * 2), f k := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · rw [show (n + 1) * 2 = (2 * n + 1) + 1 by omega,
        Finset.sum_range_succ f (2 * n + 1), hpad rfl]
      simp only [add_zero]
    · rw [show 2 * n + 1 + 1 = (n + 1) * 2 by omega]
  rw [hpadded, ← Fin.sum_univ_eq_sum_range]
  let e : Fin (n + 1) × Fin 2 ≃ Fin ((n + 1) * 2) := finProdFinEquiv
  rw [← e.sum_comp (fun k => f k), Fintype.sum_prod_type]
  simp only [e, finProdFinEquiv_apply_val, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Nat.zero_add, Nat.add_comm 1, Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => f (2 * k)),
    Fin.sum_univ_eq_sum_range (fun k => f (2 * k + 1))]

-- The offsets are the carries into the remaining digits of n + 3k and 6k. The two
-- orientations use the same offsets and differ only in which entry is on top.
private def carryChoose (swap : Bool) (x y : ℕ) : ℕ :=
  if swap then y.choose x else x.choose y

private def carryFits (swap : Bool) (x y : ℕ) : Prop :=
  if swap then x ≤ y else y ≤ x

private instance (swap : Bool) (x y : ℕ) : Decidable (carryFits swap x y) :=
  inferInstanceAs (Decidable (if swap then x ≤ y else y ≤ x))

private theorem carryChoose_modEq (swap : Bool) (x y : ℕ) :
    carryChoose swap x y ≡
      carryChoose swap (x % 2) (y % 2) * carryChoose swap (x / 2) (y / 2) [MOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  cases swap <;> exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

private theorem carryChoose_eq_of_lt_two (swap : Bool) (x y : ℕ) (hx : x < 2) (hy : y < 2) :
    carryChoose swap x y = if carryFits swap x y then 1 else 0 := by
  have digits (i j : ℕ) (hi : i < 2) (hj : j < 2) :
      i.choose j = if j ≤ i then 1 else 0 := by
    split_ifs with h
    · exact Nat.choose_eq_one_iff.mpr (by omega)
    · exact Nat.choose_eq_zero_of_lt (by omega)
  cases swap
  · exact digits x y hx hy
  · exact digits y x hy hx

private def parityTerm (swap : Bool) (n k u v : ℕ) : ℕ :=
  (carryChoose swap (n + 3 * k + u) (6 * k + v) * n.choose k) % 2

private theorem parityTerm_step (swap : Bool) (n k u v a b : ℕ) (ha : a < 2) (hb : b < 2) :
    parityTerm swap (2 * n + a) (2 * k + b) u v =
      if b ≤ a ∧ carryFits swap ((a + 3 * b + u) % 2) ((6 * b + v) % 2) then
        parityTerm swap n k ((a + 3 * b + u) / 2) ((6 * b + v) / 2)
      else 0 := by
  have hcarry := carryChoose_modEq swap (2 * n + a + 3 * (2 * k + b) + u)
    (6 * (2 * k + b) + v)
  have hinput := carryChoose_modEq false (2 * n + a) (2 * k + b)
  rw [show (2 * n + a + 3 * (2 * k + b) + u) % 2 = (a + 3 * b + u) % 2 by omega,
    show (6 * (2 * k + b) + v) % 2 = (6 * b + v) % 2 by omega,
    show (2 * n + a + 3 * (2 * k + b) + u) / 2 = n + 3 * k + (a + 3 * b + u) / 2 by omega,
    show (6 * (2 * k + b) + v) / 2 = 6 * k + (6 * b + v) / 2 by omega] at hcarry
  rw [show (2 * n + a) % 2 = a by omega, show (2 * k + b) % 2 = b by omega,
    show (2 * n + a) / 2 = n by omega, show (2 * k + b) / 2 = k by omega] at hinput
  unfold parityTerm
  change (2 * n + a).choose (2 * k + b) ≡ a.choose b * n.choose k [MOD 2] at hinput
  rw [show _ % 2 = _ % 2 from hcarry.mul hinput,
    carryChoose_eq_of_lt_two swap _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
    show a.choose b = if b ≤ a then 1 else 0 from carryChoose_eq_of_lt_two false a b ha hb]
  by_cases hi : b ≤ a <;>
    by_cases hc : carryFits swap ((a + 3 * b + u) % 2) ((6 * b + v) % 2) <;> simp [hi, hc]

private def parityCount (swap : Bool) (n u v : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), parityTerm swap n k u v

-- Split the summation index by its low bit. The extra index used when a = 0 has zero weight.
private theorem parityCount_step (swap : Bool) (n u v a : ℕ) (ha : a < 2) :
    parityCount swap (2 * n + a) u v =
      (if carryFits swap ((a + u) % 2) (v % 2) then
        parityCount swap n ((a + u) / 2) (v / 2) else 0) +
      (if a = 1 ∧ carryFits swap ((a + 3 + u) % 2) ((6 + v) % 2) then
        parityCount swap n ((a + 3 + u) / 2) ((6 + v) / 2) else 0) := by
  unfold parityCount
  rw [sum_low_bits n a ha _ (by
    rintro rfl
    simp [parityTerm])]
  have heven (k : ℕ) := parityTerm_step swap n k u v a 0 ha (by decide)
  simp only [Nat.zero_le, true_and, Nat.mul_zero, add_zero, Nat.zero_add] at heven
  simp only [heven, parityTerm_step swap n _ u v a 1 ha (by decide), Nat.mul_one]
  have h : 1 ≤ a ↔ a = 1 := by omega
  simp only [h, Finset.sum_ite_irrel, Finset.sum_const_zero]

-- In order, the states have carries (0,0), (2,3), and (1,1).
private def counts (n : ℕ) : ℕ × ℕ × ℕ :=
  (parityCount false n 0 0, parityCount false n 2 3, parityCount false n 1 1)

private theorem counts_step (n a : ℕ) (ha : a < 2) :
    counts (2 * n + a) =
      if a = 1 then ((counts n).1 + (counts n).2.1, (counts n).2.2, (counts n).2.1)
      else ((counts n).1, 0, (counts n).1) := by
  simp only [counts, parityCount_step false n _ _ a ha]
  have ha' : a = 0 ∨ a = 1 := by omega
  rcases ha' with rfl | rfl <;> norm_num [carryFits]

-- After c consecutive ones, the three states have weights 1, ⌈c/2⌉, and ⌊c/2⌋.
private theorem counts_eq_runs (n c : ℕ) :
    (counts n).1 + ((c + 1) / 2) * (counts n).2.1 + (c / 2) * (counts n).2.2 =
      ((bitRunLengths (Nat.digits 2 n) c).map fun i => i / 2 + 1).prod := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      -- Only k = 0 remains. The residual choices are (0,0), (2,3), and (1,1).
      have hzero : counts 0 = (1, 0, 1) := by decide
      by_cases hc : c = 0 <;> simp [hzero, bitRunLengths, hc]
      omega
    let a := n % 2
    let m := n / 2
    have ha : a < 2 := Nat.mod_lt _ (by decide)
    have hm : m < n := Nat.div_lt_self (by omega) (by decide)
    have hn' : 2 * m + a = n := by omega
    have hd : Nat.digits 2 n = a :: Nat.digits 2 m := Nat.digits_def' (by decide) (by omega)
    rw [hd, ← hn', counts_step m a ha]
    by_cases h : a = 1
    · simp only [h, ite_true, bitRunLengths]
      rw [← ih m hm (c + 1), show (c + 1 + 1) / 2 = c / 2 + 1 by omega]
      ring
    · simp only [h, ite_false, bitRunLengths]
      by_cases hc : c = 0
      · simpa [hc] using ih m hm 0
      · rw [ite_eq_right hc, List.map_cons, List.prod_cons, ← ih m hm 0]
        simp only [Nat.zero_add, Nat.zero_div, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
        ring

/-- **Sum of $\binom{n+3k}{6k}\binom{n}{k} \bmod 2$ as a run length transform.** For every
natural number $n$, the sum $\sum_{k=0}^{n} \bigl(\binom{n+3k}{6k}\binom{n}{k} \bmod 2\bigr)$
equals the value at $n$ of the run length transform of the sequence
$S(i) = \lfloor i / 2 \rfloor + 1$ of doubled positive integers $1, 1, 2, 2, 3, 3, \dots$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 8. -/
public theorem runLengthTransform_choose_add_three_mul_six_mul_doubled (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((n + 3 * k).choose (6 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => (i / 2 + 1 : ℤ)) n := by
  have h : parityCount false n 0 0 =
      ((bitRunLengths (Nat.digits 2 n) 0).map fun i => i / 2 + 1).prod := by
    simpa [counts] using counts_eq_runs n 0
  change (parityCount false n 0 0 : ℤ) = _
  rw [h, Nat.cast_list_prod, List.map_map, runLengthTransform, binaryRunLengths]
  simp [Function.comp_def]

-- Negative upper entries represent zero, even when the lower entry is zero.
private def chooseSignedTop (x : ℤ) (y : ℕ) : ℕ :=
  if x < 0 then 0 else x.toNat.choose y

private theorem chooseSignedTop_modEq (x : ℤ) (y : ℕ) :
    chooseSignedTop x y ≡ (x % 2).toNat.choose (y % 2) *
      chooseSignedTop (x / 2) (y / 2) [MOD 2] := by
  by_cases hx : x < 0
  · have hx' : x / 2 < 0 := by omega
    simp [chooseSignedTop, hx, hx', Nat.ModEq.refl]
  · have hx' : ¬x / 2 < 0 := by omega
    have hr : (x % 2).toNat = x.toNat % 2 := by omega
    have hd : (x / 2).toNat = x.toNat / 2 := by omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simpa only [chooseSignedTop, ite_eq_right hx, ite_eq_right hx', hr, hd] using
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := x.toNat) (k := y))

-- The upper carry is signed because the top entry is 8k - 2n.
private def signedParityTerm (n k : ℕ) (u : ℤ) (v : ℕ) : ℕ :=
  (chooseSignedTop (8 * (k : ℤ) - 2 * (n : ℤ) + u) (n + k + v) * n.choose k) % 2

private theorem signedParityTerm_step (n k : ℕ) (u : ℤ) (v a b : ℕ)
    (ha : a < 2) (hb : b < 2) :
    signedParityTerm (2 * n + a) (2 * k + b) u v =
      if b ≤ a ∧ (v + a + b) % 2 ≤ ((u + 8 * (b : ℤ) - 2 * (a : ℤ)) % 2).toNat then
        signedParityTerm n k ((u + 8 * (b : ℤ) - 2 * (a : ℤ)) / 2) ((v + a + b) / 2)
      else 0 := by
  let p : ℤ := u + 8 * (b : ℤ) - 2 * (a : ℤ)
  let q := v + a + b
  let x : ℤ := 8 * ((2 * k + b : ℕ) : ℤ) - 2 * ((2 * n + a : ℕ) : ℤ) + u
  let y := (2 * n + a) + (2 * k + b) + v
  have hx : x = 2 * (8 * (k : ℤ) - 2 * (n : ℤ)) + p := by dsimp [x, p]; ring
  have hy : y = 2 * (n + k) + q := by dsimp [y, q]; omega
  have ht := chooseSignedTop_modEq x y
  rw [show x % 2 = p % 2 by omega, show y % 2 = q % 2 by omega,
    show x / 2 = 8 * (k : ℤ) - 2 * (n : ℤ) + p / 2 by omega,
    show y / 2 = n + k + q / 2 by omega] at ht
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hi := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)
    (n := 2 * n + a) (k := 2 * k + b)
  rw [show (2 * n + a) % 2 = a by omega, show (2 * k + b) % 2 = b by omega,
    show (2 * n + a) / 2 = n by omega, show (2 * k + b) / 2 = k by omega] at hi
  change (chooseSignedTop x y * (2 * n + a).choose (2 * k + b)) % 2 =
    if b ≤ a ∧ q % 2 ≤ (p % 2).toNat then signedParityTerm n k (p / 2) (q / 2) else 0
  rw [show _ % 2 = _ % 2 from ht.mul hi]
  by_cases h : b ≤ a ∧ q % 2 ≤ (p % 2).toNat
  · have hi₁ : a.choose b = 1 := Nat.choose_eq_one_iff.mpr (by have := h.1; omega)
    have ht₁ : (p % 2).toNat.choose (q % 2) = 1 :=
      Nat.choose_eq_one_iff.mpr (by have := h.2; omega)
    simp [h, hi₁, ht₁, signedParityTerm]
  · rw [ite_eq_right h]
    by_cases hba : b ≤ a
    · have hlt : (p % 2).toNat < q % 2 := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hba)]

private def signedParityCount (n : ℕ) (u : ℤ) (v : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), signedParityTerm n k u v

private theorem signedParityCount_step (n : ℕ) (u : ℤ) (v a : ℕ) (ha : a < 2) :
    signedParityCount (2 * n + a) u v =
      (if (v + a) % 2 ≤ ((u - 2 * (a : ℤ)) % 2).toNat then
        signedParityCount n ((u - 2 * (a : ℤ)) / 2) ((v + a) / 2) else 0) +
      (if a = 1 ∧ (v + a + 1) % 2 ≤ ((u + 8 - 2 * (a : ℤ)) % 2).toNat then
        signedParityCount n ((u + 8 - 2 * (a : ℤ)) / 2) ((v + a + 1) / 2) else 0) := by
  unfold signedParityCount
  rw [sum_low_bits n a ha _ (by
    rintro rfl
    simp [signedParityTerm])]
  have h₀ (k : ℕ) := signedParityTerm_step n k u v a 0 ha (by decide)
  have h₁ (k : ℕ) := signedParityTerm_step n k u v a 1 ha (by decide)
  have h : 1 ≤ a ↔ a = 1 := by omega
  simp only [Nat.zero_le, true_and, Nat.cast_zero, mul_zero, add_zero] at h₀
  simp only [h₀, h₁, Nat.cast_one, mul_one, h, Finset.sum_ite_irrel, Finset.sum_const_zero]

-- The six zero-output states form a closed subsystem. The two other carries
-- in the initial state's class have the same count as (0,0) at every input.
private theorem signedParityCount_reductions (n : ℕ) :
    signedParityCount n 0 1 = 0 ∧ signedParityCount n (-1) 0 = 0 ∧
    signedParityCount n (-1) 1 = 0 ∧ signedParityCount n (-2) 0 = 0 ∧
    signedParityCount n 2 1 = 0 ∧ signedParityCount n (-2) 1 = 0 ∧
    signedParityCount n 1 0 = signedParityCount n 0 0 ∧
    signedParityCount n 1 1 = signedParityCount n 0 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      decide
    have hm : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
    obtain ⟨h01, h10, h11, h20, h21, h22, _, _⟩ := ih (n / 2) hm
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h
    · rw [show n = 2 * (n / 2) + 0 from by omega]
      simp only [signedParityCount_step (n / 2) _ _ 0 (by decide)]
      norm_num [h01, h10, h11, h20, h21, h22]
    · rw [show n = 2 * (n / 2) + 1 from by omega]
      simp only [signedParityCount_step (n / 2) _ _ 1 (by decide)]
      norm_num [h01, h10, h11, h20, h21, h22]

private def periodicCounts (n : ℕ) : ℕ × ℕ × ℕ :=
  (signedParityCount n 0 0, signedParityCount n 3 1, signedParityCount n 4 1)

private theorem periodicCounts_step (n a : ℕ) (ha : a < 2) :
    periodicCounts (2 * n + a) =
      if a = 1 then ((periodicCounts n).2.1, (periodicCounts n).2.2, (periodicCounts n).1)
      else ((periodicCounts n).1, (periodicCounts n).1, 0) := by
  obtain ⟨h01, _, _, _, _, _, h10, h11⟩ := signedParityCount_reductions n
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · simp only [periodicCounts, signedParityCount_step n _ _ 0 (by decide)]
    norm_num [h10]
  · simp only [periodicCounts, signedParityCount_step n _ _ 1 (by decide)]
    norm_num [h01, h11]

-- The input column after c low-order ones consists of the next three run weights.
private def periodThreeWeight (i : ℕ) : ℤ := if i % 3 = 2 then 0 else 1

private def periodThreeColumn (c : ℕ) (i : Fin 3) : ℤ := periodThreeWeight (c + i)

private def periodThreeCoeffs (i : Fin 3) : ℤ := if (i : ℕ) = 2 then 1 else 0

private theorem periodThreeWeight_recurrence (m : ℕ) (hm : 2 ≤ m) :
    periodThreeWeight (m + 1) = ∑ i : Fin 3, periodThreeCoeffs i * periodThreeWeight (m - i) := by
  rw [Fin.sum_univ_three]
  norm_num [periodThreeCoeffs, periodThreeWeight, show (m + 1) % 3 = (m - 2) % 3 by omega]

open Matrix in
private def periodThreeMatrix (b : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  if b = 0 then Matrix.of fun i j => if j = 0 then periodThreeWeight i else 0
  else Matrix.of fun i j =>
    if (i : ℕ) < 2 then (if (j : ℕ) = i + 1 then 1 else 0) else periodThreeCoeffs (Fin.rev j)

open Matrix in
private theorem periodThreeMatrix_zero (c : ℕ) :
    periodThreeMatrix 0 *ᵥ periodThreeColumn c = periodThreeWeight c • periodThreeColumn 0 := by
  funext i
  simp [periodThreeMatrix, periodThreeColumn, mulVec_apply_eq_sum, mul_comm]

open Matrix in
private theorem periodThreeMatrix_one (c : ℕ) :
    periodThreeMatrix 1 *ᵥ periodThreeColumn c = periodThreeColumn (c + 1) := by
  funext i
  have hc : (c + 1 + 2) % 3 = c % 3 := by omega
  fin_cases i <;> norm_num [periodThreeMatrix, periodThreeColumn, mulVec_apply_eq_sum,
    Fin.sum_univ_three, periodThreeCoeffs, Fin.rev, periodThreeWeight, hc, Nat.add_assoc]

-- Completing c low-order ones selects the c mod 3 rotation of the initial state.
private def periodicOutput (n c : ℕ) : ℤ :=
  if c % 3 = 0 then (periodicCounts n).1
  else if c % 3 = 1 then (periodicCounts n).2.1 else (periodicCounts n).2.2

open Matrix in
-- Peel the low bit at the right end of the matrix product. The three shifted
-- input columns represent the three possibilities for the run already in progress.
private theorem periodicOutput_eq_linearRep (n c : ℕ) :
    periodicOutput n c = Pi.single 0 1 ⬝ᵥ
      (((Nat.digits 2 n).reverse.map periodThreeMatrix).prod *ᵥ periodThreeColumn c) := by
  simp only [single_one_dotProduct]
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    have hc : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
    by_cases hn : n = 0
    · subst n
      have hzero : periodicCounts 0 = (1, 1, 0) := by decide
      rcases hc with hc | hc | hc <;>
        simp [hc, hzero, periodicOutput, periodThreeColumn, periodThreeWeight]
    let a := n % 2
    let m := n / 2
    have ha : a < 2 := Nat.mod_lt _ (by decide)
    have hm : m < n := Nat.div_lt_self (by omega) (by decide)
    have hd : Nat.digits 2 n = a :: Nat.digits 2 m := Nat.digits_def' (by decide) (by omega)
    rw [hd, ← show 2 * m + a = n by omega, periodicOutput, periodicCounts_step m a ha]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← mulVec_mulVec]
    rcases (show a = 0 ∨ a = 1 by omega) with h | h
    · rw [h, periodThreeMatrix_zero, mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul, ← ih m hm 0]
      rcases hc with hc | hc | hc <;> norm_num [hc, periodicOutput, periodThreeWeight]
    · rw [h, periodThreeMatrix_one, ← ih m hm (c + 1)]
      have hc' : (c + 1) % 3 = (c % 3 + 1) % 3 := by omega
      rcases hc with hc | hc | hc <;> norm_num [hc, hc', periodicOutput]

/-- **Rampersad–Wiebe Theorem 15.** Let $T$ be the run length transform of the periodic sequence
$S$ with $S(i) = 0$ if $i \equiv 2 \pmod 3$ and $S(i) = 1$ otherwise, i.e. of
$1, 1, 0, 1, 1, 0, \dots$. Then for every natural number $n$,
$\sum_{k=0}^{n} \left(\binom{8k - 2n}{n + k} \binom{n}{k} \bmod 2\right) = T(n)$, where a binomial
coefficient $\binom{a}{b}$ with $a < 0$ is $0$.

Equivalently, a negative top entry $8k - 2n$ may be replaced by $0$, since the bottom entry $n + k$
is then positive.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 15. -/
public theorem runLengthTransform_choose_eight_mul_sub_period_three (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((8 * k - 2 * n).choose (n + k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => if i % 3 = 2 then 0 else 1) n := by
  have hsum : (∑ k ∈ Finset.range (n + 1), ((8 * k - 2 * n).choose (n + k) * n.choose k) % 2) =
      signedParityCount n 0 0 := by
    unfold signedParityCount
    apply Finset.sum_congr rfl
    intro k _
    simp only [signedParityTerm, chooseSignedTop, add_zero]
    have ht : (8 * (k : ℤ) - 2 * (n : ℤ)).toNat = 8 * k - 2 * n := by omega
    rw [ht]
    split_ifs with h
    · have htop : 8 * k - 2 * n = 0 := by omega
      have hbottom : 0 < n + k := by omega
      simp [htop, Nat.choose_eq_zero_of_lt hbottom]
    · rfl
  change _ = runLengthTransform periodThreeWeight n
  rw [hsum, runLengthTransform_linearRecurrence_eq_linearRep 2 periodThreeCoeffs periodThreeWeight
    (by decide) periodThreeWeight_recurrence n]
  have h := periodicOutput_eq_linearRep n 0
  unfold periodThreeMatrix at h
  have hcolumn : periodThreeColumn 0 = fun i : Fin 3 => periodThreeWeight i := by
    funext i
    simp [periodThreeColumn]
  rw [hcolumn] at h
  simpa only [periodicOutput, periodicCounts, Nat.zero_mod, ite_true] using h

-- The (top, bottom) offsets are (0,0), (3,2), (1,1), (4,3), (0,1), and (2,2).
private def alternatingCounts (n : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  (parityCount true n 0 0, parityCount true n 2 3, parityCount true n 1 1,
   parityCount true n 3 4, parityCount true n 1 0, parityCount true n 2 2)

private theorem alternatingCounts_step (n a : ℕ) (ha : a < 2) :
    alternatingCounts (2 * n + a) =
      let (s₀, s₁, s₂, s₃, s₄, s₅) := alternatingCounts n
      if a = 1 then (s₁, s₂ + s₃, s₄ + s₁, s₅, s₄, s₃) else (s₀, s₂, s₀, 0, 0, s₂) := by
  have ha' : a = 0 ∨ a = 1 := by omega
  simp only [alternatingCounts, parityCount_step true n _ _ a ha]
  rcases ha' with rfl | rfl <;> norm_num [carryFits]

private def alternatingWeight (i : ℕ) : ℤ :=
  if Even i then 1 else (i / 2 + 1 : ℤ)

private theorem alternatingWeight_add_four (i : ℕ) :
    alternatingWeight (i + 4) = 2 * alternatingWeight (i + 2) - alternatingWeight i := by
  simp only [alternatingWeight, Nat.even_iff, show (i + 4) % 2 = i % 2 by omega,
    show (i + 2) % 2 = i % 2 by omega]
  split <;> omega

private def alternatingCoeffs (i : Fin 4) : ℤ :=
  if (i : ℕ) = 1 then 2 else if (i : ℕ) = 3 then -1 else 0

private theorem alternatingWeight_recurrence (m : ℕ) (hm : 3 ≤ m) :
    alternatingWeight (m + 1) =
      ∑ i : Fin 4, alternatingCoeffs i * alternatingWeight (m - i) := by
  have h := alternatingWeight_add_four (m - 3)
  rw [show m - 3 + 4 = m + 1 by omega, show m - 3 + 2 = m - 1 by omega] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [alternatingCoeffs, Fin.val_succ, Fin.val_zero]
  omega

open Matrix in
private def alternatingMatrix (b : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  if b = 0 then Matrix.of fun i j => if j = 0 then alternatingWeight i else 0
  else Matrix.of fun i j =>
    if (i : ℕ) < 3 then (if (j : ℕ) = i + 1 then 1 else 0) else alternatingCoeffs (Fin.rev j)

-- The column stores the four weights following a run of c ones.
private def alternatingColumn (c : ℕ) (i : Fin 4) : ℤ := alternatingWeight (c + i)

open Matrix in
private theorem alternatingMatrix_zero (c : ℕ) :
    alternatingMatrix 0 *ᵥ alternatingColumn c = alternatingWeight c • alternatingColumn 0 := by
  funext i
  simp [alternatingMatrix, alternatingColumn, mulVec_apply_eq_sum, mul_comm]

open Matrix in
private theorem alternatingMatrix_one (c : ℕ) :
    alternatingMatrix 1 *ᵥ alternatingColumn c = alternatingColumn (c + 1) := by
  funext i
  have h := alternatingWeight_add_four c
  fin_cases i <;> norm_num [alternatingMatrix, alternatingColumn, mulVec_apply_eq_sum,
    Fin.sum_univ_succ, alternatingCoeffs, Fin.rev, Nat.add_assoc]
  omega

open Matrix in
private def alternatingValue (bs : List ℕ) (c : ℕ) : ℤ :=
  (((bs.reverse.map alternatingMatrix).prod) *ᵥ alternatingColumn c) 0

private theorem alternatingValue_nil (c : ℕ) : alternatingValue [] c = alternatingWeight c := by
  simp [alternatingValue, alternatingColumn]

open Matrix in
private theorem alternatingValue_cons_zero (bs : List ℕ) (c : ℕ) :
    alternatingValue (0 :: bs) c = alternatingWeight c * alternatingValue bs 0 := by
  simp only [alternatingValue, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← mulVec_mulVec,
    alternatingMatrix_zero, mulVec_smul, Pi.smul_apply, smul_eq_mul]

open Matrix in
private theorem alternatingValue_cons_one (bs : List ℕ) (c : ℕ) :
    alternatingValue (1 :: bs) c = alternatingValue bs (c + 1) := by
  simp only [alternatingValue, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← mulVec_mulVec,
    alternatingMatrix_one]

open Matrix in
private theorem alternatingValue_add_four (bs : List ℕ) (c : ℕ) :
    alternatingValue bs (c + 4) = 2 * alternatingValue bs (c + 2) - alternatingValue bs c := by
  have hcol : alternatingColumn (c + 4) = (2 : ℤ) • alternatingColumn (c + 2) -
      alternatingColumn c := by
    funext i
    simpa only [alternatingColumn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.add_right_comm]
      using alternatingWeight_add_four (c + i)
  simp only [alternatingValue, hcol, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]

-- The six carry counts are linear combinations of the four companion-matrix evaluations.
private theorem alternatingCounts_eq_linearValue (n : ℕ) :
    alternatingCounts n =
      let t := alternatingValue (Nat.digits 2 n)
      (t 0, t 1, t 0, t 2 - t 0, 0, t 3 - t 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp only [Nat.digits_zero, alternatingValue_nil]
      decide
    let a := n % 2
    let m := n / 2
    have ha : a < 2 := Nat.mod_lt _ (by decide)
    have hm : m < n := Nat.div_lt_self (by omega) (by decide)
    have hn' : 2 * m + a = n := by omega
    have hd : Nat.digits 2 n = a :: Nat.digits 2 m := Nat.digits_def' (by decide) (by omega)
    rw [hd, ← hn', alternatingCounts_step m a ha, ih m hm]
    rcases (show a = 0 ∨ a = 1 by omega) with h | h
    · norm_num [h, alternatingValue_cons_zero, alternatingWeight, Nat.even_iff]
      omega
    · simp only [h, ↓reduceIte, alternatingValue_cons_one, Prod.mk.injEq]
      norm_num [alternatingValue_add_four]
      omega

open Matrix in
/-- **Rampersad–Wiebe Theorem 14.** Let $T$ be the run length transform of the sequence $S$ with
$S(i) = 1$ for even $i$ and $S(i) = (i + 1)/2$ for odd $i$, i.e. of $1, 1, 1, 2, 1, 3, 1, 4, \dots$.
Then for every natural number $n$,
$\sum_{k=0}^{n} \left(\binom{6k}{n + 3k} \binom{n}{k} \bmod 2\right) = T(n)$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 14. -/
public theorem runLengthTransform_choose_six_mul_alternating (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((6 * k).choose (n + 3 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => if Even i then 1 else (i / 2 + 1 : ℤ)) n := by
  change (alternatingCounts n).1 = runLengthTransform alternatingWeight n
  rw [runLengthTransform_linearRecurrence_eq_linearRep 3 alternatingCoeffs alternatingWeight
    (by decide) alternatingWeight_recurrence n]
  have hcolumn : alternatingColumn 0 = (fun i : Fin 4 => alternatingWeight i) := by
    funext i
    simp [alternatingColumn]
  have h := congrArg Prod.fst (alternatingCounts_eq_linearValue n)
  change _ = alternatingValue (Nat.digits 2 n) 0 at h
  unfold alternatingValue alternatingMatrix at h
  simpa only [hcolumn, single_one_dotProduct] using h

end MetaMathlibExt
