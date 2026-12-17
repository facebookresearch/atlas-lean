/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc
-- Reuse the insertion recurrence and its initial value for the very same polynomial.
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! # Cancellation at cycle weight minus the number of separated points

The largest-label insertion recurrence specializes at $q=-s$ to a closed polynomial:
adding a free label multiplies it by $s(X-1)$. This gives Corollary 48 of
[Rakotoson and Rakotondrajao, p. 21](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=21).
-/

namespace MetaMathlibExt

open Polynomial

private lemma closed {R : Type*} [CommRing R] (n s : ℕ) :
    firstPointsPolynomial (n + s) s (-(s : R)) =
      C ((-(s : R)) ^ s * s ^ n) * (X - 1) ^ n := by
  induction n with
  | zero => simp [firstPointsPolynomial_initial]
  | succ n ih =>
    rw [show n + 1 + s = (n + s) + 1 by omega,
      firstPointsPolynomial_succ _ s (by omega), ih, derivative_C_mul]
    have hd : (X - 1) * derivative ((X - 1) ^ n : R[X]) = C (n : R) * (X - 1) ^ n := by
      cases n with
      | zero => simp
      | succ d => rw [derivative_pow_succ, pow_succ]; simp; ring
    calc
      _ = (C (-(s : R)) + C ((n + s : ℕ) : R) * X) *
            (C ((-(s : R)) ^ s * s ^ n) * (X - 1) ^ n) -
            X * C ((-(s : R)) ^ s * s ^ n) * ((X - 1) * derivative ((X - 1) ^ n)) := by ring
      _ = _ := by rw [hd]; simp only [Nat.cast_add, C_add, C_neg, C_mul, pow_succ (s : R) n,
          pow_succ (X - 1 : R[X]) n]; ring

/-- **Signed excedance sum with weight $-s$ over permutations with separated first points.** Let
$R$ be a commutative ring, $x \in R$ and $n, s \ge 0$ integers. For a permutation $\sigma$ write
$e(\sigma)$ for its number of excedances (points $i$ with $\sigma(i) > i$) and $c(\sigma)$ for
its number of cycles, fixed points included. Summing over the permutations $\sigma$ of
$\{0, \dots, n+s-1\}$ in which the points $0, \dots, s-1$ lie in pairwise distinct cycles,
$\sum_{\sigma} x^{e(\sigma)} (-s)^{c(\sigma)} = (-1)^s s^{n+s} (x-1)^n$, with $0^0 = 1$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 48 (`jis-2025-25.5.7-cor-48`). -/
public theorem firstPoints_excedance_cycle_sum_neg {R : Type*} [CommRing R] (x : R)
    (n s : ℕ) :
    ∑ σ ∈ Finset.univ.filter (FirstPointsInDistinctCycles s (n + s)),
        x ^ excedanceCount (n + s) σ * (-(s : R)) ^ cycleQuotientCount σ =
      (-1) ^ s * (s : R) ^ (n + s) * (x - 1) ^ n := by
  have h := congrArg (Polynomial.eval x) (closed (R := R) n s)
  simp only [firstPointsPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    eval_sub, eval_one, ← Finset.sum_filter] at h
  conv_rhs at h => rw [neg_pow]
  simpa only [pow_add, mul_comm, mul_left_comm, mul_assoc] using h

end MetaMathlibExt
