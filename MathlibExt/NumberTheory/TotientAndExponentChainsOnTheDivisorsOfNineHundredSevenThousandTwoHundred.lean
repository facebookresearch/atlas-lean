/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Totient and exponent chains on the divisors of nine hundred seven thousand two hundred -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def first (f : ℕ → ℕ) (n k : ℕ) : Prop :=
  f^[k] n = 1 ∧ ∀ j : ℕ, j < k → f^[j] n ≠ 1

private def trace (f : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (List.range (k + 1)).map (fun j ↦ f^[j] 907200)

private def primeExponent (p k : ℕ) :=
  if p = 2 then if k ≤ 2 then 2 ^ (k - 1) else 2 ^ (k - 2) else p ^ (k - 1) * (p - 1)

private def localExponent (n : ℕ) :=
  if n = 0 then 0 else n.primeFactors.lcm (fun p ↦ primeExponent p (n.factorization p))

private theorem exponentEq (n : ℕ) : ArithmeticFunction.carmichael n = localExponent n := by
  by_cases hn : n = 0
  · subst n; rfl
  · let inst : NeZero n := ⟨hn⟩
    rw [localExponent, ite_eq_right hn, ArithmeticFunction.carmichael_factorization];
    apply Finset.lcm_congr rfl; intro p hp; have facts := Nat.mem_primeFactors.mp hp
    have kp : 0 < n.factorization p := by
      have z := Nat.factorization_eq_zero_iff n p
      by_contra! e;
      exact
        (z.mp (by omega)).elim (fun w ↦ w facts.1) (fun t ↦ t.elim (fun w ↦ w facts.2.1) hn)
    by_cases eq : p = 2
    · subst p; unfold primeExponent; rw [ite_eq_left rfl]; split <;> rename_i h
      · exact ArithmeticFunction.carmichael_two_pow_of_le_two h
      · exact ArithmeticFunction.carmichael_two_pow_of_ne_two (by omega)
    · rw [primeExponent, ite_eq_right eq,
        ArithmeticFunction.carmichael_pow_of_prime_ne_two _ facts.1 eq,
        Nat.totient_prime_pow facts.1 kp]

private def ph (n : ℕ) :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - 1)

private theorem phEq (n : ℕ) : n.totient = ph n := by
  by_cases h : n = 0
  · subst n; rfl
  · rw [Nat.totient_eq_prod_factorization h, Finsupp.prod, Nat.support_factorization, ph,
    ite_eq_right h]

private def good (f : ℕ → ℕ) (n : ℕ) : ℕ → Bool
  | 0 => n == 1
  | k + 1 => n != 1 && good f (f n) k

private theorem genuine (f : ℕ → ℕ) (n k : ℕ) (h : good f n k = true) : first f n k := by
  induction k generalizing n with
  | zero => exact ⟨eq_of_beq h, by omega⟩
  | succ k ih =>
    rw [good, Bool.and_eq_true_iff] at h; obtain ⟨last, early⟩ := ih (f n) h.2
    refine ⟨by rw [Function.iterate_succ_apply, last], ?_⟩; intro j hj;
    cases j with
    | zero => exact bne_iff_ne.mp h.1
    | succ j => rw [Function.iterate_succ_apply]; exact early j (by omega)

private def groupD :=
  Finset.image₂ (· * ·)
    (Finset.image₂ (· * ·) (Finset.image₂ (· * ·) (64 : ℕ).divisors (81 : ℕ).divisors)
      (25 : ℕ).divisors)
    (7 : ℕ).divisors

private theorem dEq : (907200 : ℕ).divisors = groupD := by
  change ((64 * 81 * 25) * 7 : ℕ).divisors = _; simp only [Nat.divisors_mul]; rfl

private def tab : Fin 210 → ℕ × ℕ :=
  ![(0, 0), (1, 1), (2, 2), (3, 2), (4, 3), (5, 3), (6, 4), (2, 2), (2, 2), (3, 2), (4, 2),
    (5, 3), (6, 3), (7, 4), (3, 3), (3, 3), (4, 3), (5, 3), (6, 3), (7, 3), (8, 4), (4, 4),
    (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (5, 5), (5, 5), (6, 5), (7, 5), (8, 5),
    (9, 5), (10, 5), (3, 3), (3, 3), (4, 3), (5, 3), (6, 3), (7, 3), (8, 4), (4, 3), (4, 3),
    (5, 3), (6, 3), (7, 3), (8, 3), (9, 4), (5, 3), (5, 3), (6, 3), (7, 3), (8, 3), (9, 3),
    (10, 4), (6, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (7, 5), (7, 5), (8, 5),
    (9, 5), (10, 5), (11, 5), (12, 5), (5, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4),
    (10, 4), (6, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (7, 4), (7, 4), (8, 4),
    (9, 4), (10, 4), (11, 4), (12, 4), (8, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4),
    (13, 4), (9, 5), (9, 5), (10, 5), (11, 5), (12, 5), (13, 5), (14, 5), (3, 3), (3, 3),
    (4, 3), (5, 3), (6, 3), (7, 3), (8, 4), (4, 3), (4, 3), (5, 3), (6, 3), (7, 3), (8, 3),
    (9, 4), (5, 3), (5, 3), (6, 3), (7, 3), (8, 3), (9, 3), (10, 4), (6, 4), (6, 4), (7, 4),
    (8, 4), (9, 4), (10, 4), (11, 4), (7, 5), (7, 5), (8, 5), (9, 5), (10, 5), (11, 5),
    (12, 5), (5, 3), (5, 3), (6, 3), (7, 3), (8, 3), (9, 3), (10, 4), (6, 3), (6, 3), (7, 3),
    (8, 3), (9, 3), (10, 3), (11, 4), (7, 3), (7, 3), (8, 3), (9, 3), (10, 3), (11, 3),
    (12, 4), (8, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (9, 5), (9, 5),
    (10, 5), (11, 5), (12, 5), (13, 5), (14, 5), (7, 4), (7, 4), (8, 4), (9, 4), (10, 4),
    (11, 4), (12, 4), (8, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (9, 4),
    (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (14, 4), (10, 4), (10, 4), (11, 4), (12, 4),
    (13, 4), (14, 4), (15, 4), (11, 5), (11, 5), (12, 5), (13, 5), (14, 5), (15, 5), (16, 5)]

private def rank (n : ℕ) :=
  tab
    (Fin.ofNat 210
      (n.factorization 2 + 7 * n.factorization 3 + 35 * n.factorization 5 +
        105 * n.factorization 7))

private theorem cert :
    ∀ n ∈ groupD,
      good ph n (rank n).1 = true ∧
        good localExponent n (rank n).2 = true ∧
          (rank n).2 ≤ (rank n).1 ∧ (rank n).1 ≤ (rank n).2 + 11 :=
  by decide +kernel

private theorem witness :
    ∃ a b : ℕ → ℕ,
      (907200 : ℕ).divisors.card = 210 ∧
        (∀ n ∈ (907200 : ℕ).divisors,
            first Nat.totient n (a n) ∧
              first ArithmeticFunction.carmichael n (b n) ∧ b n ≤ a n ∧ a n ≤ b n + 11) ∧
          (List.range 12).map
                (fun j ↦ ((907200 : ℕ).divisors.filter (fun n ↦ a n - b n = j)).card) =
              [15, 14, 28, 24, 34, 26, 26, 18, 12, 8, 3, 2] ∧
            ((907200 : ℕ).divisors.filter (fun n ↦ a n - b n = 11)) = { 302400, 907200 } := by
  refine ⟨fun n ↦ (rank n).1, fun n ↦ (rank n).2, ?_⟩
  rw [dEq, show Nat.totient = ph from funext phEq,
    show (ArithmeticFunction.carmichael : ℕ → ℕ) = localExponent from funext exponentEq];
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩; intro n hn;
  obtain ⟨v, w, h, k⟩ := cert n hn; exact ⟨genuine _ _ _ v, genuine _ _ _ w, h, k⟩

private theorem paths :
    trace Nat.totient 16 =
        [907200, 207360, 55296, 18432, 6144, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2,
          1] ∧
      trace ArithmeticFunction.carmichael 5 = [907200, 2160, 36, 6, 2, 1] := by
  rw [show Nat.totient = ph from funext phEq,
    show (ArithmeticFunction.carmichael : ℕ → ℕ) = localExponent from funext exponentEq];
  decide +kernel

/-- **Totient and exponent chains on the divisors of nine hundred seven thousand two hundred**

On the 210 positive divisors of $907200=2^6 3^4 5^2 7$, count applications to first reach
one under Euler’s totient and under the unit-group exponent, respectively. Their height
difference is nonnegative. For differences $0,1,\ldots,11$ the counts are
$15,14,28,24,34,26,26,18,12,8,3,2$. Only $302400$ and $907200$ attain eleven.
For $907200$ the totient chain is $907200,207360,55296,18432,6144,2048,1024,512,256,$
$128,64,32,16,8,4,2,1$; the exponent chain is $907200,2160,36,6,2,1$.

Source: Carl Pomerance, [Euler’s φ function](https://math.dartmouth.edu/~carlp/PDF/phitalk2.pdf#page=24),
numbered slides 23, 25–26 and 28. The finite comparison is derived here. -/
public theorem
  totient_and_exponent_chains_on_the_divisors_of_nine_hundred_seven_thousand_two_hundred :
    let first (f : ℕ → ℕ) (n k : ℕ) : Prop := f^[k] n = 1 ∧ ∀ j : ℕ, j < k → f^[j] n ≠ 1
    let trace (f : ℕ → ℕ) (k : ℕ) : List ℕ := (List.range (k + 1)).map (fun j ↦ f^[j] 907200)
    (∃ a b : ℕ → ℕ,
        (907200 : ℕ).divisors.card = 210 ∧
          (∀ n ∈ (907200 : ℕ).divisors,
              first Nat.totient n (a n) ∧
                first ArithmeticFunction.carmichael n (b n) ∧ b n ≤ a n ∧ a n ≤ b n + 11) ∧
            (List.range 12).map
                  (fun j ↦ ((907200 : ℕ).divisors.filter (fun n ↦ a n - b n = j)).card) =
                [15, 14, 28, 24, 34, 26, 26, 18, 12, 8, 3, 2] ∧
              ((907200 : ℕ).divisors.filter (fun n ↦ a n - b n = 11)) = { 302400, 907200 }) ∧
      (trace Nat.totient 16 =
          [907200, 207360, 55296, 18432, 6144, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2,
            1] ∧
        trace ArithmeticFunction.carmichael 5 = [907200, 2160, 36, 6, 2, 1]) := by
  intro first trace
  exact ⟨witness, paths⟩

end MetaMathlibExt
