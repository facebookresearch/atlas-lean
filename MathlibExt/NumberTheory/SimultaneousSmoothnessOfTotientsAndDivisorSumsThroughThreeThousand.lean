/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Simultaneous smoothness of totients and divisor sums through three thousand -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def sig (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d

private def base : Finset ℕ :=
  (Icc 1 3000).filter (fun n ↦ n.primeFactorsList.Nodup)

private def A (y : ℕ) : Finset ℕ :=
  base.filter (fun n ↦ ∀ p ∈ n.primeFactors, p - 1 ∈ Nat.smoothNumbers (y + 1))

private def B (y : ℕ) : Finset ℕ :=
  base.filter (fun n ↦ ∀ p ∈ n.primeFactors, p + 1 ∈ Nat.smoothNumbers (y + 1))

private def ys : Fin 5 → ℕ :=
  ![3, 5, 7, 11, 13]

private theorem primeSum {p : ℕ} (h : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_one_apply, h.divisors]; simp [Ne.symm h.ne_one, add_comm]

private theorem smoothProd (s : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) :
    (∏ i ∈ s, f i) ∈ Nat.smoothNumbers (y + 1) ↔ ∀ i ∈ s, f i ∈ Nat.smoothNumbers (y + 1) := by
  constructor
  · intro h i hi; exact Nat.mem_smoothNumbers_of_dvd h (Finset.dvd_prod_of_mem f hi)
  · intro h;
    exact
      Finset.prod_induction f (fun n ↦ n ∈ Nat.smoothNumbers (y + 1))
        (fun _ _ ↦ Nat.mul_mem_smoothNumbers) (by simp [Nat.mem_smoothNumbers]) h

private theorem testRules :
    (∀ n y : ℕ,
      0 < n →
        Squarefree n →
          (n.totient ∈ Nat.smoothNumbers (y + 1) ↔
              ∀ p ∈ n.primeFactors, p - 1 ∈ Nat.smoothNumbers (y + 1)) ∧
            (sig n ∈ Nat.smoothNumbers (y + 1) ↔
              ∀ p ∈ n.primeFactors, p + 1 ∈ Nat.smoothNumbers (y + 1))) := by
  intro n y hn sf; have t := Nat.totient_eq_div_primeFactors_mul n;
  rw [Nat.prod_primeFactors_of_squarefree sf, Nat.div_self hn, one_mul] at t
  have g :=
    ArithmeticFunction.isMultiplicative_sigma (k := 1) |>.map_prod_of_subset_primeFactors n
      n.primeFactors (by rfl)
  rw [Nat.prod_primeFactors_of_squarefree sf, ArithmeticFunction.sigma_one_apply n] at g;
  change sig n = _ at g
  have sigmaProd : sig n = ∏ p ∈ n.primeFactors, (p + 1) :=
    g.trans (prod_congr rfl (fun p hp ↦ primeSum (Nat.prime_of_mem_primeFactors hp)))
  rw [t, sigmaProd]; exact ⟨smoothProd _ _ _, smoothProd _ _ _⟩

private theorem dom (n : ℕ) : n ∈ base ↔ 0 < n ∧ n ≤ 3000 ∧ Squarefree n := by
  simp only [base, mem_filter, mem_Icc]; by_cases h : n = 0
  · subst n; simp
  · rw [← Nat.squarefree_iff_nodup_primeFactorsList h]; tauto

private theorem identified :
    (∀ n y : ℕ,
      (n ∈ A y ↔ 0 < n ∧ n ≤ 3000 ∧ Squarefree n ∧ n.totient ∈ Nat.smoothNumbers (y + 1)) ∧
        (n ∈ B y ↔ 0 < n ∧ n ≤ 3000 ∧ Squarefree n ∧ sig n ∈ Nat.smoothNumbers (y + 1))) := by
  intro n y; simp only [A, B, mem_filter, dom]; by_cases h : 0 < n ∧ n ≤ 3000 ∧ Squarefree n
  · rw [← (testRules n y h.1 h.2.2).1, ← (testRules n y h.1 h.2.2).2]; tauto
  · tauto

private theorem numeric :
    base.card = 1824 ∧
      (∀ i : Fin 5,
          (A (ys i)).card = ![209, 458, 682, 858, 985] i ∧
            (B (ys i)).card = ![240, 484, 740, 885, 975] i ∧
              (A (ys i) ∩ B (ys i)).card = ![31, 113, 303, 465, 559] i ∧
                (A (ys i) ∩ B (ys i)).sup id = ![1785, 2945, 2982, 2990, 2990] i) ∧
        ((A 5 ∩ B 5).filter Nat.Prime) = { 2, 3, 5, 7, 11, 17, 19, 31 } :=
  by repeat' apply And.intro <;> decide +kernel

/-- **Simultaneous smoothness of totients and divisor sums through three thousand**

Among the squarefree integers $1\le n\le3000$, test the largest prime factors of
$\varphi(n)$ and $\sigma(n)$ against $y=3,5,7,11,13$, taking $P(1)=1$.
There are 1824 squarefree inputs. The totient passes at $209,458,682,858,985$ inputs;
the divisor sum passes at $240,484,740,885,975$. Both pass at $31,113,303,465,559$,
with largest such inputs $1785,2945,2982,2990,2990$. For squarefree $n$, both pass
exactly when each $p\mid n$ prime has $p-1$ and $p+1$ smooth at the threshold.
At $y=5$ the admissible primes at most 3000 are $2,3,5,7,11,17,19,31$.

Source: Carl Pomerance, [On amicable numbers](https://math.dartmouth.edu/~carlp/amicablesv3.pdf#page=2),
§2, pp. 2–3, the counting functions before Lemma 2.1. The joint census is derived here. -/
public theorem simultaneous_smoothness_of_totients_and_divisor_sums_through_three_thousand :
    let sig (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d
    let base : Finset ℕ := (Icc 1 3000).filter (fun n ↦ n.primeFactorsList.Nodup)
    let A (y : ℕ) : Finset ℕ :=
      base.filter (fun n ↦ ∀ p ∈ n.primeFactors, p - 1 ∈ Nat.smoothNumbers (y + 1))
    let B (y : ℕ) : Finset ℕ :=
      base.filter (fun n ↦ ∀ p ∈ n.primeFactors, p + 1 ∈ Nat.smoothNumbers (y + 1))
    let ys : Fin 5 → ℕ := ![3, 5, 7, 11, 13]
    (∀ n y : ℕ,
        0 < n →
          Squarefree n →
            (n.totient ∈ Nat.smoothNumbers (y + 1) ↔
                ∀ p ∈ n.primeFactors, p - 1 ∈ Nat.smoothNumbers (y + 1)) ∧
              (sig n ∈ Nat.smoothNumbers (y + 1) ↔
                ∀ p ∈ n.primeFactors, p + 1 ∈ Nat.smoothNumbers (y + 1))) ∧
      (∀ n y : ℕ,
          (n ∈ A y ↔
              0 < n ∧ n ≤ 3000 ∧ Squarefree n ∧ n.totient ∈ Nat.smoothNumbers (y + 1)) ∧
            (n ∈ B y ↔ 0 < n ∧ n ≤ 3000 ∧ Squarefree n ∧ sig n ∈ Nat.smoothNumbers (y + 1))) ∧
        (base.card = 1824 ∧
          (∀ i : Fin 5,
              (A (ys i)).card = ![209, 458, 682, 858, 985] i ∧
                (B (ys i)).card = ![240, 484, 740, 885, 975] i ∧
                  (A (ys i) ∩ B (ys i)).card = ![31, 113, 303, 465, 559] i ∧
                    (A (ys i) ∩ B (ys i)).sup id = ![1785, 2945, 2982, 2990, 2990] i) ∧
            ((A 5 ∩ B 5).filter Nat.Prime) = { 2, 3, 5, 7, 11, 17, 19, 31 }) := by
  intro sig base A B ys
  exact ⟨testRules, identified, numeric⟩

end MetaMathlibExt
