/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Nat.Fib.Basic
public import MathlibExt.NumberTheory.PellNumberSequence
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.HoradamCompositionSumRecurrence
import MathlibExt.NumberTheory.PellNumberRecurrence

/-!
# Fibonacci and Pell numbers as composition sums

For $n \ge 1$, the composition sums for $F_{2n}$, $F_{3n-1}$ and $P_{n-1}$ follow by
absorbing the powers of two into the weights and matching the resulting Horadam recurrences
and their first two values.

## References

* Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical Recurrent
  Sequences*, INTEGERS 25 (2025), Article A97, p. 2, Proposition 1, equations (1)–(3).
  https://math.colgate.edu/~integers/z97/z97.pdf
* Taras Goy and Roman Zatorsky, *On Oresme Numbers and Their Connection with Fibonacci and
  Pell Numbers*, The Fibonacci Quarterly 57 (2019), 238–245, Corollary 4.1, pp. 242–243.
  https://www.fq.math.ca/Papers/57-3/goy06022019.pdf
* `MathlibExt.NumberTheory.HoradamCompositionSumRecurrence` supplies the recurrence from
  Goy and Shattuck's Theorem 1.
-/

namespace MetaMathlibExt

open scoped BigOperators

/-- **Composition-sum formulas for $F_{2n}$, $F_{3n-1}$ and $P_{n-1}$.** Let $F_k$ be the
Fibonacci numbers and $P_k$ the Pell numbers. For every $n \ge 1$, with each sum running over all
compositions $(c_1, \dots, c_r)$ of $n$ (tuples of positive integers with
$c_1 + \dots + c_r = n$),
$F_{2n} = \sum \prod_{i=1}^{r} c_i$,
$F_{3n-1} = 2^{n-1} \sum \prod_{i=1}^{r} \frac{2 c_i - 1}{2^{c_i - 1}}$ and
$P_{n-1} = 2^{n-1} \sum \prod_{i=1}^{r} \frac{c_i - 1}{2^{c_i - 1}}$.

In the last sum only compositions with no part equal to $1$ contribute; the source writes it as
a multinomial sum over $2s_1 + 3s_2 + \dots + n s_{n-1} = n$.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Proposition 1. -/
public theorem fib_pell_composition_sums (n : ℕ) (hn : 1 ≤ n) :
    (Nat.fib (2 * n) : ℚ) =
        ∑ c : Composition n, ∏ i : Fin c.length, (c.blocksFun i : ℚ) ∧
      (Nat.fib (3 * n - 1) : ℚ) = 2 ^ (n - 1) *
        ∑ c : Composition n, ∏ i : Fin c.length,
          (2 * (c.blocksFun i : ℚ) - 1) / 2 ^ (c.blocksFun i - 1) ∧
      (pellNumber (n - 1) : ℚ) = 2 ^ (n - 1) *
        ∑ c : Composition n, ∏ i : Fin c.length,
          ((c.blocksFun i : ℚ) - 1) / 2 ^ (c.blocksFun i - 1) := by
  let S (w : ℕ → ℚ) (m : ℕ) := ∑ c : Composition m, ∏ i : Fin c.length, w (c.blocksFun i)
  have univ₁ : (Finset.univ : Finset (Composition 1)) = {Composition.single 1 (by decide)} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    change _ ≤ Fintype.card (Composition 1)
    simp [composition_card]
  let a := Composition.single 2 (by decide)
  let b := Composition.ones 2
  have hab : a ≠ b := by
    intro h
    have hlen := congrArg Composition.length h
    simp [a, b] at hlen
  have hanb : a ∉ ({b} : Finset (Composition 2)) := by
    simpa only [Finset.mem_singleton] using hab
  have univ₂ : (Finset.univ : Finset (Composition 2)) = {a, b} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    change ({a, b} : Finset (Composition 2)).card ≤ Fintype.card (Composition 2)
    rw [Finset.card_insert_of_notMem hanb]
    simp [composition_card]
  have prod_single (m : ℕ) (hm : 0 < m) (w : ℕ → ℚ) :
      (∏ i : Fin (Composition.single m hm).length, w ((Composition.single m hm).blocksFun i)) =
        w m := by
    simp_rw [Composition.single_blocksFun]
    have hcard : (Finset.univ : Finset (Fin (Composition.single m hm).length)).card = 1 := by
      rw [Finset.card_univ, Fintype.card_fin, Composition.single_length]
    rw [Finset.prod_const, hcard, pow_one]
  have S₁ (w : ℕ → ℚ) : S w 1 = w 1 := by
    unfold S
    rw [univ₁, Finset.sum_singleton, prod_single]
  have S₂ (w : ℕ → ℚ) : S w 2 = w 2 + w 1 ^ 2 := by
    unfold S
    rw [univ₂, Finset.sum_insert hanb, Finset.sum_singleton, prod_single 2 (by decide) w]
    simp [b]
  have identify (w : ℕ → ℚ) (r s : ℚ) (v : ℕ → ℚ)
      (h₀ : w 1 = v 0) (h₁ : w 2 + w 1 ^ 2 = v 1)
      (hS : ∀ k, S w (k + 3) = r * S w (k + 2) + s * S w (k + 1))
      (hv : ∀ k, v (k + 2) = r * v (k + 1) + s * v k) (k : ℕ) :
      S w (k + 1) = v k := by
    induction k using Nat.twoStepInduction with
    | zero => exact (S₁ w).trans h₀
    | one => exact (S₂ w).trans h₁
    | more k ih₀ ih₁ => rw [hS, ih₀, ih₁, hv]
  have fibStep (k : ℕ) : (Nat.fib (k + 2) : ℚ) = Nat.fib (k + 1) + Nat.fib k := by
    exact_mod_cast (Nat.fib_add_two (n := k)).trans (Nat.add_comm _ _)
  have fibStrideTwo (k : ℕ) : (Nat.fib (k + 4) : ℚ) = 3 * Nat.fib (k + 2) - Nat.fib k := by
    linear_combination fibStep (k + 2) + fibStep (k + 1) - fibStep k
  have fibStrideThree (k : ℕ) : (Nat.fib (k + 6) : ℚ) = 4 * Nat.fib (k + 3) + Nat.fib k := by
    linear_combination fibStep (k + 4) + fibStep (k + 3) + 2 * fibStep (k + 2) -
      fibStep (k + 1) + fibStep k
  -- For the weight `w j = a * j - b` with `r = a - b + 2`, `s = b - 1` and `b ≠ 1`, the
  -- composition sums satisfy `S w (k + 3) = r * S w (k + 2) + s * S w (k + 1)` for every
  -- `k : ℕ` (Horadam's recurrence at `p = b / (b - 1)`, `q = a - b`).
  have linearWeightRecurrence (a b r s : ℚ) (hr : r = a - b + 2) (hs : s = b - 1) (hb : b ≠ 1)
      (k : ℕ) : S (fun j => a * (j : ℚ) - b) (k + 3) =
        r * S (fun j => a * (j : ℚ) - b) (k + 2) + s * S (fun j => a * (j : ℚ) - b) (k + 1) := by
    apply (show Function.Injective (Rat.castHom ℂ) from Rat.cast_injective)
    simp only [S, map_sum, map_prod, map_natCast, map_mul, map_add, map_sub]
    have hb' : (b : ℂ) - 1 ≠ 0 := by exact_mod_cast sub_ne_zero.2 hb
    have h := horadam_composition_sum_recurrence ((b / (b - 1) : ℚ) : ℂ) ((a - b : ℚ) : ℂ) r s
      (by subst hr hs; push_cast; field_simp; ring) (by subst hs; push_cast; field_simp; norm_num)
      (k + 3) (by omega)
    have hrq : (r : ℂ) - ((a - b : ℚ) : ℂ) = 2 := by subst hr; push_cast; ring
    have hp : 2 * ((b / (b - 1) : ℚ) : ℂ) * s / 2 = b := by subst hs; push_cast; field_simp
    have hq : ((a - b : ℚ) : ℂ) + b = a := by push_cast; ring
    rw [hrq, hp, hq] at h
    norm_num at h ⊢
    exact h
  have scale (w : ℕ → ℚ) (m : ℕ) (hm : 1 ≤ m) :
      2 * (2 ^ (m - 1) * ∑ c : Composition m, ∏ i : Fin c.length,
        w (c.blocksFun i) / 2 ^ (c.blocksFun i - 1)) = S (fun j => 2 * w j) m := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hpow : (2 : ℚ) ^ m = ∏ i : Fin c.length, (2 : ℚ) ^ c.blocksFun i := by
      rw [Finset.prod_pow_eq_pow_sum, c.sum_blocksFun]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hblock : (2 : ℚ) ^ c.blocksFun i = 2 * 2 ^ (c.blocksFun i - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (c.one_le_blocksFun i)]
    rw [hblock]
    field_simp
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have e₁ := identify (fun j => (j : ℚ)) 3 (-1) (fun i => (Nat.fib (2 * (i + 1)) : ℚ))
    (by norm_num [Nat.fib_two]) (by norm_num [show Nat.fib 4 = 3 by decide]) (fun k => by
      simpa using linearWeightRecurrence 1 0 3 (-1) (by norm_num) (by norm_num) (by norm_num) k)
    (fun j => by
      simp only [show 2 * (j + 2 + 1) = 2 * (j + 1) + 4 by omega,
        show 2 * (j + 1 + 1) = 2 * (j + 1) + 2 by omega, neg_one_mul, ← sub_eq_add_neg]
      exact fibStrideTwo _) k
  have e₂ := identify (fun j => 4 * (j : ℚ) - 2) 4 1
    (fun i => 2 * (Nat.fib (3 * i + 2) : ℚ))
    (by norm_num [Nat.fib_two]) (by norm_num [show Nat.fib 5 = 5 by decide])
    (linearWeightRecurrence 4 2 4 1 (by norm_num) (by norm_num) (by norm_num)) (fun j => by
      simp only [show 3 * (j + 2) + 2 = (3 * j + 2) + 6 by omega,
        show 3 * (j + 1) + 2 = (3 * j + 2) + 3 by omega, one_mul]
      linear_combination 2 * fibStrideThree (3 * j + 2)) k
  have e₃ := identify (fun j => 2 * (j : ℚ) - 2) 2 1
    (fun i => 2 * (pellNumber i : ℚ))
    (by norm_num [pellNumber_initial.1]) (by norm_num [pellNumber_initial.2])
    (linearWeightRecurrence 2 2 2 1 (by norm_num) (by norm_num) (by norm_num)) (fun j => by
      rw [pellNumber_succ_succ j, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, one_mul]
      ring) k
  have hscale₂ := scale (fun j => 2 * (j : ℚ) - 1) (k + 1) hn
  have hweight₂ : (fun j : ℕ => 2 * (2 * (j : ℚ) - 1)) = fun j : ℕ => 4 * (j : ℚ) - 2 := by
    funext j
    ring
  rw [hweight₂, e₂] at hscale₂
  have hscale₃ := scale (fun j => (j : ℚ) - 1) (k + 1) hn
  have hweight₃ : (fun j : ℕ => 2 * ((j : ℚ) - 1)) = fun j : ℕ => 2 * (j : ℚ) - 2 := by
    funext j
    ring
  rw [hweight₃, e₃] at hscale₃
  refine ⟨e₁.symm, ?_, ?_⟩
  · rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega]
    exact (mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) hscale₂).symm
  · exact (mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) hscale₃).symm

end MetaMathlibExt
