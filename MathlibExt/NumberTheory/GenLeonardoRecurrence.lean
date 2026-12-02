/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GenLeonardo
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Recurrences for generalized Leonardo numbers

For any integer $k$, the generalized Leonardo sequence satisfies the Fibonacci recurrence
with an added $k$, and the dual sequence satisfies it with an added $2k$. The formulation of
the dual recurrence here is derived from the sum-of-two-Leonardo-numbers definition.
For $n \ge 1$, the cross-product identity follows from the recurrences and the shift identity
with $m = n = t$. The formulation permits any integer $k$ and uses no negative indices.

## References

* Kantaphon Kuhapatanakul, *Note on the Generalized Leonardo Numbers*, The Fibonacci Quarterly
  62 (2024), no. 3, 201–207, pp. 201–202, Definition 2.1 and (2.1), and p. 203, Theorem 2.3
  (2.9) and the specialization (2.12) of Theorem 2.5.
  <https://www.fq.math.ca/Papers/62-3/kuhapatanakul05292024.pdf>
* `MathlibExt.NumberTheory.GenLeonardoGenLeonardoBinomialAlternating` previously proved
  the dual recurrence in shifted form in `genLeonardoCompanion_add_rec`.
-/

namespace MetaMathlibExt

public section

/-- **First generalized Leonardo number.** For any integer $k$, $L_{k,1} = 1$. -/
theorem genLeonardo_one (k : ℤ) : genLeonardo k 1 = 1 := rfl

/-- **Generalized Leonardo recurrence.** For any integer $k$ and natural number $n$,
$L_{k,n+2} = L_{k,n+1} + L_{k,n} + k$. -/
theorem genLeonardo_rec (k : ℤ) (n : ℕ) :
    genLeonardo k (n + 2) = genLeonardo k (n + 1) + genLeonardo k n + k := rfl

/-- **Zeroth dual generalized Leonardo number.** For any integer $k$, $M_{k,0} = 1-k$. -/
theorem genLeonardoCompanion_zero (k : ℤ) : genLeonardoCompanion k 0 = 1 - k := rfl

/-- **Dual generalized Leonardo recurrence.** For any integer $k$ and natural number $n$,
$M_{k,n+2} = M_{k,n+1} + M_{k,n} + 2k$. -/
theorem genLeonardoCompanion_rec (k : ℤ) (n : ℕ) :
    genLeonardoCompanion k (n + 2) =
      genLeonardoCompanion k (n + 1) + genLeonardoCompanion k n + 2 * k := by
  have hs (m : ℕ) : genLeonardoCompanion k (m + 1) =
      genLeonardo k m + genLeonardo k (m + 2) := rfl
  cases n with
  | zero =>
    rw [hs 1, genLeonardoCompanion_one, genLeonardoCompanion_zero,
      genLeonardo_rec k 1, genLeonardo_one, genLeonardo_two]
    ring
  | succ n =>
    rw [hs (n + 2), hs (n + 1), hs n, genLeonardo_rec k (n + 2), genLeonardo_rec k n]
    ring

private theorem genLeonardo_zero_from_rec (k : ℤ) : genLeonardo k 0 = 1 := by
  have h := genLeonardo_rec k 0
  change genLeonardo k 2 = genLeonardo k 1 + genLeonardo k 0 + k at h
  linear_combination genLeonardo_two k - h - genLeonardo_one k

-- Both sides obey the dual recurrence and have the same first two terms.
private theorem genLeonardoCompanion_eq_two_mul_sub (k : ℤ) : ∀ i : ℕ,
    genLeonardoCompanion k i = 2 * genLeonardo k (i + 1) - genLeonardo k i - k
  | 0 => by
    rw [genLeonardoCompanion_zero, genLeonardo_one, genLeonardo_zero_from_rec]
    ring
  | 1 => by
    rw [genLeonardoCompanion_one, genLeonardo_two, genLeonardo_one]
    ring
  | i + 2 => by
    rw [genLeonardoCompanion_rec k i, genLeonardoCompanion_eq_two_mul_sub k (i + 1),
      genLeonardoCompanion_eq_two_mul_sub k i, genLeonardo_rec k (i + 1), genLeonardo_rec k i]
    ring

/-- **Cross-product identity for generalized Leonardo numbers.** Let $k$ be an integer, and let
$L_{k,n}$ and $M_{k,n}$ denote the generalized Leonardo numbers and the dual generalized Leonardo
numbers. For every natural number $n \ge 1$,
$$L_{k,n} M_{k,n+1} - L_{k,n+1} M_{k,n-1} = (k+1) L_{k,2n} - k L_{k,n} + k.$$

Source: Kuhapatanakul, *Note on the Generalized Leonardo Numbers*, Fibonacci
Quarterly (2024), Theorem 2.3 (`fq-2024-kuhapatanakul05292024-thm-2.3`). -/
public theorem genLeonardo_cross (k : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    genLeonardo k n * genLeonardoCompanion k (n + 1)
        - genLeonardo k (n + 1) * genLeonardoCompanion k (n - 1)
      = (k + 1) * genLeonardo k (2 * n) - k * genLeonardo k n + k := by
  -- The shift by n gives a sum of squares of the two consecutive shifted terms.
  have h := genLeonardo_shift k n n n hn le_rfl (by omega)
  rw [show n + n - n - 1 = n - 1 by omega, Nat.sub_self, show n + n = 2 * n by omega,
    genLeonardo_zero_from_rec, zero_add, pow_one] at h
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h ⊢
  rw [genLeonardoCompanion_eq_two_mul_sub k (i + 2), genLeonardoCompanion_eq_two_mul_sub k i,
    genLeonardo_rec k (i + 1), genLeonardo_rec k i]
  linear_combination h

end

end MetaMathlibExt
