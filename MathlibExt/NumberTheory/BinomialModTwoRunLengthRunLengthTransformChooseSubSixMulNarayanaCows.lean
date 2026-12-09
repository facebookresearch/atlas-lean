/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.NarayanaSequence
public import MathlibExt.NumberTheory.BinomialModTwoRunLength
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Narayana's cows run length transform of a binomial parity sum

Lucas's theorem reduces the parity sum to three carry counts. Their binary transitions
identify the sum with the product of Narayana's cows weights over maximal runs of ones.

## Main results

* `MetaMathlibExt.runLengthTransform_choose_sub_six_mul_narayanaCows` proves the identity
  for every natural number.

Statements from Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2
and 2-Regular Sequences*, INTEGERS 24 (2024), Article A73 (arXiv:2309.04012).
-/

namespace MetaMathlibExt

private def parityTerm (n k v : ℕ) : ℕ :=
  ((n - k).choose (6 * k + v) * n.choose k) % 2

private theorem parityTerm_step (n k v a b : ℕ) (hk : k ≤ n) (ha : a < 2) (hb : b < 2) :
    parityTerm (2 * n + a) (2 * k + b) v =
      if b ≤ a ∧ v % 2 ≤ a - b then parityTerm n k (3 * b + v / 2) else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hi := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)
    (n := 2 * n + a) (k := 2 * k + b)
  rw [show (2 * n + a) % 2 = a by omega, show (2 * k + b) % 2 = b by omega,
    show (2 * n + a) / 2 = n by omega, show (2 * k + b) / 2 = k by omega] at hi
  by_cases hba : b ≤ a
  · have ht := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)
      (n := (2 * n + a) - (2 * k + b)) (k := 6 * (2 * k + b) + v)
    rw [show ((2 * n + a) - (2 * k + b)) % 2 = a - b by omega,
      show (6 * (2 * k + b) + v) % 2 = v % 2 by omega,
      show ((2 * n + a) - (2 * k + b)) / 2 = n - k by omega,
      show (6 * (2 * k + b) + v) / 2 = 6 * k + (3 * b + v / 2) by omega] at ht
    unfold parityTerm
    rw [show _ % 2 = _ % 2 from ht.mul hi]
    have hi₁ : a.choose b = 1 := Nat.choose_eq_one_iff.mpr (by omega)
    by_cases hfit : v % 2 ≤ a - b
    · have ht₁ : (a - b).choose (v % 2) = 1 := Nat.choose_eq_one_iff.mpr (by omega)
      simp [hba, hfit, hi₁, ht₁]
    · have ht₀ : (a - b).choose (v % 2) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      simp [hba, hfit, ht₀]
  · have hz : (2 * n + a).choose (2 * k + b) % 2 = 0 := by
      simpa [Nat.choose_eq_zero_of_lt (show a < b by omega)] using
        (show _ % 2 = _ % 2 from hi)
    rw [ite_eq_right (fun h => hba h.1), parityTerm, Nat.mul_mod, hz]
    simp

private def parityCount (n v : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), parityTerm n k v

private theorem parityCount_step (n v a : ℕ) (ha : a < 2) :
    parityCount (2 * n + a) v =
      (if v % 2 ≤ a then parityCount n (v / 2) else 0) +
      (if a = 1 ∧ v % 2 = 0 then parityCount n (3 + v / 2) else 0) := by
  let f := fun k => parityTerm (2 * n + a) k v
  have hpad : (∑ k ∈ Finset.range (2 * n + a + 1), f k) =
      ∑ k : Fin ((n + 1) * 2), f k := by
    rw [Fin.sum_univ_eq_sum_range]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    have hk' : 2 * n + a < k := by simpa using hk
    simp [f, parityTerm, Nat.choose_eq_zero_of_lt hk']
  change (∑ k ∈ Finset.range (2 * n + a + 1), f k) = _
  let e : Fin (n + 1) × Fin 2 ≃ Fin ((n + 1) * 2) := finProdFinEquiv
  rw [hpad, ← e.sum_comp (fun k => f k), Fintype.sum_prod_type]
  simp only [e, finProdFinEquiv_apply_val, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Nat.zero_add, Nat.add_comm 1, Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => f (2 * k)),
    Fin.sum_univ_eq_sum_range (fun k => f (2 * k + 1))]
  have h₀ (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      f (2 * k) = if v % 2 ≤ a then parityTerm n k (v / 2) else 0 := by
    simpa [f] using parityTerm_step n k v a 0 (by simpa using hk) ha (by decide)
  have h₁ (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      f (2 * k + 1) =
        if a = 1 ∧ v % 2 = 0 then parityTerm n k (3 + v / 2) else 0 := by
    have h := parityTerm_step n k v a 1 (by simpa using hk) ha (by decide)
    rcases (show a = 0 ∨ a = 1 by omega) with h' | h' <;> simpa [f, h'] using h
  rw [Finset.sum_congr rfl h₀, Finset.sum_congr rfl h₁]
  simp only [parityCount, Finset.sum_ite_irrel, Finset.sum_const_zero]

private def counts (n : ℕ) : ℕ × ℕ × ℕ :=
  (parityCount n 0, parityCount n 3, parityCount n 1)

private theorem counts_step (n a : ℕ) (ha : a < 2) :
    counts (2 * n + a) =
      if a = 1 then ((counts n).1 + (counts n).2.1, (counts n).2.2, (counts n).1)
      else ((counts n).1, 0, 0) := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · simp only [counts, parityCount_step n _ 0 (by decide)]
    norm_num
  · simp only [counts, parityCount_step n _ 1 (by decide)]
    norm_num

private theorem narayana_step (c : ℕ) :
    narayanaCowsSequence (c + 2) = narayanaCowsSequence (c + 1) +
      narayanaCowsSequence (c - 1) := by
  cases c with
  | zero => rfl
  | succ c =>
    change narayanaCowsSequence (c + 3) =
      narayanaCowsSequence (c + 2) + narayanaCowsSequence c
    rfl

private def output (n c : ℕ) : ℤ :=
  (narayanaCowsSequence (c + 1) : ℤ) * (counts n).1 +
    (narayanaCowsSequence c : ℤ) * (counts n).2.1 +
    (narayanaCowsSequence (c - 1) : ℤ) * (counts n).2.2

private theorem output_zero (c : ℕ) : output 0 c = narayanaCowsSequence (c + 1) := by
  have hzero : counts 0 = (1, 0, 0) := by decide
  simp [output, hzero]

private theorem output_even (n c : ℕ) :
    output (2 * n) c = (narayanaCowsSequence (c + 1) : ℤ) * output n 0 := by
  have h := counts_step n 0 (by decide)
  simp only [add_zero, zero_ne_one, ite_false] at h
  simp [output, h, narayanaCowsSequence]

private theorem output_odd (n c : ℕ) : output (2 * n + 1) c = output n (c + 1) := by
  simp only [output, counts_step n 1 (by decide), ite_true, Nat.cast_add,
    Nat.add_assoc, Nat.add_sub_cancel]
  rw [narayana_step, Nat.cast_add]
  ring

private theorem output_eq_prod (n c : ℕ) : output n c =
    ((bitRunLengths (Nat.digits 2 n) c).map
      (fun i => (narayanaCowsSequence (i + 1) : ℤ))).prod := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rw [output_zero]
      by_cases hc : c = 0 <;> simp [bitRunLengths_nil, hc, narayanaCowsSequence]
    let m := n / 2
    let a := n % 2
    have hm : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
    rw [Nat.digits_def' (by decide : 2 ≤ 2) (Nat.pos_of_ne_zero hn)]
    change output n c = ((bitRunLengths (a :: Nat.digits 2 m) c).map
      (fun i => (narayanaCowsSequence (i + 1) : ℤ))).prod
    rcases (show a = 0 ∨ a = 1 by dsimp [a]; omega) with h | h
    · have he : n = 2 * m := by dsimp [m, a] at *; omega
      rw [he, output_even, h, bitRunLengths_cons, ih m hm 0]
      by_cases hc : c = 0 <;> simp [hc, narayanaCowsSequence]
    · have ho : n = 2 * m + 1 := by dsimp [m, a] at *; omega
      rw [ho, output_odd, h, bitRunLengths_cons, ite_eq_left rfl, ih m hm (c + 1)]

@[expose] public section

/-- **Rampersad–Wiebe Theorem 7.** Let $(N_j)_{j \ge 0}$ be Narayana's cows sequence, $N_0 = 0$,
$N_1 = N_2 = 1$ and $N_j = N_{j-1} + N_{j-3}$ for $j \ge 3$, and let $T$ be the run length
transform of $S(i) = N_{i+1}$, i.e. of $1, 1, 1, 2, 3, 4, 6, 9, \dots$. Then for every natural
number $n$, $\sum_{k=0}^{n} \left(\binom{n - k}{6k} \binom{n}{k} \bmod 2\right) = T(n)$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 7. -/
public theorem runLengthTransform_choose_sub_six_mul_narayanaCows (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((n - k).choose (6 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => (narayanaCowsSequence (i + 1) : ℤ)) n := by
  have h := output_eq_prod n 0
  simpa [output, counts, parityCount, parityTerm, narayanaCowsSequence,
    runLengthTransform, binaryRunLengths] using h

end

end MetaMathlibExt
