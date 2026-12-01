/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GenLeonardoRecurrence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Product of generalized Leonardo numbers and their duals

For every integer $k$ and natural number $n$, the product $L_{k,n}M_{k,n}$ is a
linear combination of $L_{k,2n+1}$, $L_{k,n+3}$, and a constant. The proof uses the
initial values at $n=0$ and specializes the shift identity at positive indices.
It extends the published identity from nonnegative to arbitrary integer parameters.

## References

* Kantaphon Kuhapatanakul, *Note on the Generalized Leonardo Numbers*, The Fibonacci Quarterly
  62 (2024), no. 3, 201–207, Theorem 2.2, p. 202 (identity (2.8)), and Theorem 2.5, p. 203.
  https://www.fq.math.ca/Papers/62-3/kuhapatanakul05292024.pdf
-/

namespace MetaMathlibExt

/-- **Product of a generalized Leonardo number and its dual.** Let $k$ be an integer, and let
$L_{k,n}$ and $M_{k,n}$ denote the generalized Leonardo numbers and the dual generalized Leonardo
numbers. For every natural number $n$,
$$L_{k,n} M_{k,n} = (k+1) L_{k,2n+1} - k L_{k,n+3} + k\,(2k+1).$$

Source: Kuhapatanakul, *Note on the Generalized Leonardo Numbers*, Fibonacci
Quarterly (2024), Theorem 2.2 (`fq-2024-kuhapatanakul05292024-thm-2.2`). -/
public theorem genLeonardo_mul_companion (k : ℤ) (n : ℕ) :
    genLeonardo k n * genLeonardoCompanion k n
      = (k + 1) * genLeonardo k (2 * n + 1) - k * genLeonardo k (n + 3)
        + k * (2 * k + 1) := by
  cases n with
  | zero =>
    have h₀ : genLeonardo k 0 = 1 := rfl
    simp only [h₀, Nat.mul_zero, Nat.zero_add, genLeonardoCompanion_zero,
      genLeonardo_rec k 1, genLeonardo_one]
    rw [genLeonardo_two]
    ring
  | succ n =>
    have hM : genLeonardoCompanion k (n + 1) = genLeonardo k n + genLeonardo k (n + 2) := rfl
    have hL : genLeonardo k (n + 4) =
        2 * genLeonardo k (n + 1) + (genLeonardo k n + genLeonardo k (n + 2)) + 3 * k := by
      linear_combination genLeonardo_rec k (n + 2) + genLeonardo_rec k (n + 1) +
        genLeonardo_rec k n
    have h := genLeonardo_shift k (n + 1) (n + 2) (n + 2) (by omega) (by omega) (by omega)
    rw [show n + 1 + (n + 2) = 2 * (n + 1) + 1 by omega,
      show 2 * (n + 1) + 1 - (n + 2) - 1 = n by omega,
      Nat.sub_self, show n + 2 - 1 = n + 1 by omega] at h
    have h₀ : genLeonardo k 0 = 1 := rfl
    rw [h₀] at h
    rw [hM]
    linear_combination h + k * hL

end MetaMathlibExt
