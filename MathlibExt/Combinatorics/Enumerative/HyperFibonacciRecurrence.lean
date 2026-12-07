/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HyperLeonardo
import Mathlib.Data.Nat.Choose.Basic

/-!
# Recurrence for the hyperfibonacci numbers

For every order $r \ge 0$, the hyperfibonacci numbers start with $F^{(r)}_0 = 0$ and
$F^{(r)}_1 = 1$. For orders $r + 1$, with $r, n \ge 0$, their second-order recurrence has
correction term $\binom{n+r+1}{r}$. The proof takes the difference between two consecutive
partial sums and uses Pascal's identity on the recurrence defects.

## References

- Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
  INTEGERS 24 (2024), Article A70, pp. 1–31, Theorem 4, Equation (2.9), p. 6.
  https://math.colgate.edu/~integers/y70/y70.pdf
- Ligia L. Cristea, Ivica Martinjak, and Igor Urbiha, *Hyperfibonacci Sequences and Polytopic
  Numbers*, Journal of Integer Sequences 19 (2016), Article 16.7.6, pp. 1–13, Equation (3)
  and Lemma 2, pp. 3–4. https://cs.uwaterloo.ca/journals/JIS/VOL19/Urbiha/urbiha4.pdf
- The proof adapts the argument of `MathlibExt.Combinatorics.Enumerative.HyperLucasRecurrence`:
  the signed recurrence defect, the consecutive partial-sum identity, and the double induction
  with Pascal's identity.
-/

namespace MetaMathlibExt

/-- **Recurrence for the hyperfibonacci numbers.** Let $F^{(r)}_n$ denote the hyperfibonacci
numbers. For all natural numbers $r$ and $n$, $F^{(r)}_0 = 0$, $F^{(r)}_1 = 1$, and
$F^{(r+1)}_{n+2} = F^{(r+1)}_{n+1} + F^{(r+1)}_n + \binom{n+r+1}{r}$.

Equivalently, for $r \ge 1$, $F^{(r)}_{n+2} = F^{(r)}_{n+1} + F^{(r)}_n + \binom{n+r}{r-1}$, the
form in which Parisse quotes this result of Cristea, Martinjak and Urbiha.

Source: Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
INTEGERS 24 (2024), Article A70, Theorem 4, Equation (2.9) (`integers-2024-A70-thm-4`). -/
public theorem hyperFibonacci_recurrence (r n : ℕ) :
    hyperFibonacci r 0 = 0 ∧ hyperFibonacci r 1 = 1 ∧
      hyperFibonacci (r + 1) (n + 2) =
        hyperFibonacci (r + 1) (n + 1) + hyperFibonacci (r + 1) n + (n + r + 1).choose r := by
  have step (k m : ℕ) :
      hyperFibonacci (k + 1) (m + 1) = hyperFibonacci (k + 1) m + hyperFibonacci k (m + 1) := by
    rw [hyperFibonacci_succ k (m + 1), hyperFibonacci_succ k m, Finset.sum_range_succ]
  have initial (k : ℕ) :
      hyperFibonacci k 0 = 0 ∧ hyperFibonacci k 1 = 1 ∧ hyperFibonacci k 2 = k + 1 := by
    induction k with
    | zero => simp [hyperFibonacci_zero, Nat.fib_add_two]
    | succ k ih =>
      have hzero : hyperFibonacci (k + 1) 0 = 0 := by
        simpa only [hyperFibonacci_succ, Nat.zero_add, Finset.sum_range_one] using ih.1
      have hone : hyperFibonacci (k + 1) 1 = 1 := by
        rw [step k 0, hzero, ih.2.1, zero_add]
      refine ⟨hzero, hone, ?_⟩
      rw [step k 1, hone, ih.2.2, add_comm]
  let defect (k m : ℕ) : ℤ :=
    (hyperFibonacci k (m + 2) : ℤ) - hyperFibonacci k (m + 1) - hyperFibonacci k m
  have defect_zero (m : ℕ) : defect 0 m = 0 := by
    simp only [defect, hyperFibonacci_zero, Nat.fib_add_two, Nat.cast_add]
    omega
  have defect_at_zero (k : ℕ) : defect (k + 1) 0 = (k : ℤ) + 1 := by
    simp only [defect, Nat.zero_add, (initial (k + 1)).1, (initial (k + 1)).2.1,
      (initial (k + 1)).2.2]
    omega
  have defect_step (k m : ℕ) : defect (k + 1) (m + 1) = defect (k + 1) m + defect k (m + 1) := by
    dsimp only [defect]
    rw [show m + 1 + 2 = m + 2 + 1 by omega, step k (m + 2), step k (m + 1), step k m]
    omega
  have defect_eq_choose (k m : ℕ) : defect (k + 1) m = ((m + k + 1).choose k : ℤ) := by
    induction k generalizing m with
    | zero =>
      induction m with
      | zero => simpa using defect_at_zero 0
      | succ m ih =>
        rw [defect_step, defect_zero, add_zero, ih]
        simp only [Nat.choose_zero_right]
    | succ k ih =>
      induction m with
      | zero => simpa [Nat.choose_succ_self_right] using defect_at_zero (k + 1)
      | succ m ihm =>
        rw [defect_step, ihm, ih (m + 1)]
        change ((m + k + 2).choose (k + 1) : ℤ) + ((m + 1 + k + 1).choose k : ℤ) =
          ((m + 1 + k + 2).choose (k + 1) : ℤ)
        rw [show m + 1 + k = m + k + 1 by omega, Nat.choose_succ_succ' (m + k + 2) k,
          Nat.cast_add, add_comm]
  refine ⟨(initial r).1, (initial r).2.1, ?_⟩
  have h := defect_eq_choose r n
  dsimp only [defect] at h
  omega

end MetaMathlibExt
