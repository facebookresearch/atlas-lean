/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Even prime exponents in `n!` (Erdős Problem 646)

`factorialEvenExponentsInfinite` states that, for every finite set of primes, infinitely many
factorials have even exact valuations at every prime in the set. Its theorem follows from
factorial-valuation additivity across sufficiently large prime powers and the pigeonhole principle
for finite vectors of parities.

Sources:
- T. F. Bloom, Erdős Problems, Problem #646, https://www.erdosproblems.com/646.
- D. Berend, On the parity of exponents in the factorization of n!, J. Number Theory 64 (1997),
  13–19.
- W. Liu and Y.-G. Chen, On the exponents modulo 3 in the standard factorisation of n!,
  Bull. Austral. Math. Soc. 73 (2006), 329–334, §1.
- UnsolvedMath record UM-30006966 (`EP-646`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
  Compared with the formal-conjectures statement `ErdosProblems/646.lean` (equivalent; no code
  imported).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FactorialEvenPrimeExponentsErdosProblem646Wanted

/-- Erdős Problem 646 (Erdős and Graham): for any finite set `S` of primes there are infinitely
many `n` such that every `p ∈ S` divides `n!` to an even power. -/
def factorialEvenExponentsInfinite : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    {n : ℕ | ∀ p ∈ S, Even (padicValNat p n.factorial)}.Infinite

private theorem factorial_div (p n : ℕ) (hp : p.Prime) :
    multiplicity p n.factorial = multiplicity p (n / p).factorial + n / p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← multiplicity_factorial_mul, multiplicity_mul_div_factorial]

private theorem factorial_add (p k b a : ℕ) (hp : p.Prime) (ha : a < p ^ k) :
    multiplicity p (p ^ k * b + a).factorial =
      multiplicity p (p ^ k * b).factorial + multiplicity p a.factorial := by
  induction k generalizing b a with
  | zero =>
    have : a = 0 := by simpa using ha
    simp [this]
  | succ k ih =>
    have hdiv : a / p < p ^ k := by
      apply (Nat.div_lt_iff_lt_mul hp.pos).2
      simpa [pow_succ] using ha
    have hadd : (p ^ (k + 1) * b + a) / p = p ^ k * b + a / p := by
      rw [pow_succ', mul_assoc, Nat.mul_add_div hp.pos]
    have hmul : (p ^ (k + 1) * b) / p = p ^ k * b := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    rw [factorial_div p _ hp, hadd, ih b (a / p) hdiv,
      factorial_div p (p ^ (k + 1) * b) hp, hmul, factorial_div p a hp]
    ac_rfl

private def spaced (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => q ^ (spaced q n + 1)

private theorem spaced_strictMono (q : ℕ) (hq : 1 < q) : StrictMono (spaced q) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change spaced q n < q ^ (spaced q n + 1)
  exact (Nat.lt_succ_self _).trans (Nat.lt_pow_self hq)

private theorem spaced_add (p q i j : ℕ) (hp : p.Prime) (hpq : p ∣ q)
    (hq : 1 < q) (hij : i < j) :
    multiplicity p (spaced q j + spaced q i).factorial =
      multiplicity p (spaced q j).factorial + multiplicity p (spaced q i).factorial := by
  cases j with
  | zero => omega
  | succ j =>
    have hi : spaced q i < p ^ (spaced q j + 1) :=
      ((spaced_strictMono q hq).monotone (by omega : i ≤ j)).trans_lt
        ((Nat.lt_succ_self _).trans (Nat.lt_pow_self hp.one_lt))
    obtain ⟨b, hb⟩ := pow_dvd_pow_of_dvd hpq (spaced q j + 1)
    change multiplicity p (q ^ (spaced q j + 1) + spaced q i).factorial =
      multiplicity p (q ^ (spaced q j + 1)).factorial + multiplicity p (spaced q i).factorial
    rw [hb]
    exact factorial_add p (spaced q j + 1) b (spaced q i) hp hi

/--
Resolved true: Berend proved that for any finite set of primes there are infinitely many `n` for
which every exponent `v_p(n!)` is even, and also, which is not proved here, that these `n` have
bounded gaps; erdosproblems.com/646 lists the problem as proved. Source: T. F. Bloom, Erdős
Problems, Problem #646, https://www.erdosproblems.com/646 (status
PROVED (LEAN)); resolution: D. Berend, On the parity of exponents in the factorization of n!, J.
Number Theory (1997), 13-19, erdosproblems.com/646: the answer is yes, proved by Berend, who further
proved that the sequence of such n has bounded gaps, https://www.erdosproblems.com/646.
-/
public theorem factorialEvenExponentsInfinite_holds : factorialEvenExponentsInfinite := by
  classical
  intro S hS
  let q := 2 * ∏ p ∈ S, p
  have hprod : 0 < ∏ p ∈ S, p :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero)
  have hq : 1 < q := by dsimp [q]; omega
  have hpq : ∀ p ∈ S, p ∣ q := by
    intro p hp
    exact (Finset.dvd_prod_of_mem (fun p : ℕ => p) hp).trans (dvd_mul_left _ _)
  let color : ℕ → (S → Bool) :=
    fun i p => decide (Even (multiplicity (p : ℕ) (spaced q i).factorial))
  apply Set.infinite_of_forall_exists_gt
  intro N
  have hs : {i : ℕ | N < i}.Infinite := Set.infinite_of_forall_exists_gt fun a =>
    ⟨max N a + 1, by change N < max N a + 1; omega, by omega⟩
  obtain ⟨i, hi, j, _, hij, hc⟩ := hs.exists_ne_map_eq_of_mapsTo
    (f := color) (t := Set.univ) (fun _ _ => Set.mem_univ _) Set.finite_univ
  refine ⟨spaced q i + spaced q j, ?_, ?_⟩
  · intro p hp
    have hval : multiplicity p (spaced q i + spaced q j).factorial =
        multiplicity p (spaced q i).factorial + multiplicity p (spaced q j).factorial := by
      rcases lt_or_gt_of_ne hij with hij | hji
      · simpa [add_comm] using spaced_add p q i j (hS p hp) (hpq p hp) hq hij
      · exact spaced_add p q j i (hS p hp) (hpq p hp) hq hji
    rw [Nat.padicValNat_def, hval, Nat.even_add]
    have h := congrFun hc ⟨p, hp⟩
    simpa only [color, decide_eq_decide] using h
  · have hNi : N < i := hi
    have hi_le : i ≤ spaced q i := (spaced_strictMono q hq).id_le i
    omega

end MathlibExt.NumberTheory.FactorialEvenPrimeExponentsErdosProblem646Wanted
