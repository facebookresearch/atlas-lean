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
import Mathlib.Tactic.Ring

/-!
# A binomial parity sum for the run length transform of the doubled positive integers

For every natural number $n$, the sum of the residues of $\binom{n+3k}{6k}\binom{n}{k}$
modulo $2$, for $0 \le k \le n$, is the product of $\lfloor \ell/2 \rfloor+1$ over the lengths
$\ell$ of the runs of ones in the binary expansion of $n$.

The proof uses the binary digit criterion from Lucas's theorem and tracks the carries in
$n+3k$ and $6k$ from the least significant end. At a zero digit the remaining counts factor
through the initial carry state, so each run contributes independently.

## References

* Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
  2-Regular Sequences*, INTEGERS 24 (2024), Article A73, pp. 1–17, Definition 1,
  Section 2 (equations (3)–(4)), and Theorem 8 (p. 9).
  https://math.colgate.edu/~integers/y73/y73.pdf
* Édouard Lucas, *Théorie des fonctions numériques simplement périodiques*,
  American Journal of Mathematics 1 (1878), pp. 184–196, 197–240, 289–321.
  The single-digit congruence is used via `Choose.choose_modEq_choose_mod_mul_choose_div_nat`.
-/

namespace MetaMathlibExt

-- The offsets are the carries into the remaining digits of n + 3k and 6k.
private def parityTerm (n k u v : ℕ) : ℕ :=
  ((n + 3 * k + u).choose (6 * k + v) * n.choose k) % 2

private theorem parityTerm_step (n k u v a b : ℕ) (ha : a < 2) (hb : b < 2) :
    parityTerm (2 * n + a) (2 * k + b) u v =
      if b ≤ a ∧ (6 * b + v) % 2 ≤ (a + 3 * b + u) % 2 then
        parityTerm n k ((a + 3 * b + u) / 2) ((6 * b + v) / 2)
      else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcarry := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)
    (n := 2 * n + a + 3 * (2 * k + b) + u) (k := 6 * (2 * k + b) + v)
  have hinput := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)
    (n := 2 * n + a) (k := 2 * k + b)
  rw [show (2 * n + a + 3 * (2 * k + b) + u) % 2 = (a + 3 * b + u) % 2 by omega,
    show (6 * (2 * k + b) + v) % 2 = (6 * b + v) % 2 by omega,
    show (2 * n + a + 3 * (2 * k + b) + u) / 2 = n + 3 * k + (a + 3 * b + u) / 2 by omega,
    show (6 * (2 * k + b) + v) / 2 = 6 * k + (6 * b + v) / 2 by omega] at hcarry
  rw [show (2 * n + a) % 2 = a by omega, show (2 * k + b) % 2 = b by omega,
    show (2 * n + a) / 2 = n by omega, show (2 * k + b) / 2 = k by omega] at hinput
  unfold parityTerm
  rw [show _ % 2 = _ % 2 from hcarry.mul hinput]
  by_cases h : b ≤ a ∧ (6 * b + v) % 2 ≤ (a + 3 * b + u) % 2
  · have hi : a.choose b = 1 := Nat.choose_eq_one_iff.mpr (by have := h.1; omega)
    have hc : ((a + 3 * b + u) % 2).choose ((6 * b + v) % 2) = 1 :=
      Nat.choose_eq_one_iff.mpr (by have := h.2; omega)
    simp [h, hi, hc]
  · rw [ite_eq_right h]
    by_cases hba : b ≤ a
    · have hlt : (a + 3 * b + u) % 2 < (6 * b + v) % 2 := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hba)]

private def parityCount (n u v : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), parityTerm n k u v

-- Split the summation index by its low bit. The extra index used when a = 0 has zero weight.
private theorem parityCount_step (n u v a : ℕ) (ha : a < 2) :
    parityCount (2 * n + a) u v =
      (if v % 2 ≤ (a + u) % 2 then parityCount n ((a + u) / 2) (v / 2) else 0) +
      (if a = 1 ∧ (6 + v) % 2 ≤ (a + 3 + u) % 2 then
        parityCount n ((a + 3 + u) / 2) ((6 + v) / 2) else 0) := by
  have hpadded : parityCount (2 * n + a) u v =
      ∑ k ∈ Finset.range ((n + 1) * 2), parityTerm (2 * n + a) k u v := by
    have ha' : a = 0 ∨ a = 1 := by omega
    rcases ha' with rfl | rfl
    · rw [show (n + 1) * 2 = (2 * n + 1) + 1 by omega, Finset.sum_range_succ]
      simp [parityCount, parityTerm]
    · rw [parityCount, show 2 * n + 1 + 1 = (n + 1) * 2 by omega]
  rw [hpadded, ← Fin.sum_univ_eq_sum_range]
  let e : Fin (n + 1) × Fin 2 ≃ Fin ((n + 1) * 2) := finProdFinEquiv
  rw [← e.sum_comp (fun k => parityTerm (2 * n + a) k u v), Fintype.sum_prod_type]
  simp only [e, finProdFinEquiv_apply_val, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Nat.zero_add, Nat.add_comm 1]
  have heven (k : ℕ) := parityTerm_step n k u v a 0 ha (by decide)
  simp only [Nat.zero_le, true_and, Nat.mul_zero, add_zero, Nat.zero_add] at heven
  simp only [heven, parityTerm_step n _ u v a 1 ha (by decide), Nat.mul_one,
    Finset.sum_add_distrib]
  have h : 1 ≤ a ↔ a = 1 := by omega
  simp only [h, parityCount, ← Fin.sum_univ_eq_sum_range, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

-- In order, the states have carries (0,0), (2,3), and (1,1).
private def counts (n : ℕ) : ℕ × ℕ × ℕ :=
  (parityCount n 0 0, parityCount n 2 3, parityCount n 1 1)

private theorem counts_step (n a : ℕ) (ha : a < 2) :
    counts (2 * n + a) =
      if a = 1 then ((counts n).1 + (counts n).2.1, (counts n).2.2, (counts n).2.1)
      else ((counts n).1, 0, (counts n).1) := by
  simp only [counts, parityCount_step n _ _ a ha]
  have ha' : a = 0 ∨ a = 1 := by omega
  rcases ha' with rfl | rfl <;> norm_num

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
  have h : parityCount n 0 0 =
      ((bitRunLengths (Nat.digits 2 n) 0).map fun i => i / 2 + 1).prod := by
    simpa [counts] using counts_eq_runs n 0
  change (parityCount n 0 0 : ℤ) = _
  rw [h, Nat.cast_list_prod, List.map_map, runLengthTransform, binaryRunLengths]
  simp [Function.comp_def]

end MetaMathlibExt
