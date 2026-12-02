/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GenLeonardo
import Mathlib.Tactic.Ring

/-!
# Recurrences for generalized Leonardo numbers

For any integer $k$, the generalized Leonardo sequence satisfies the Fibonacci recurrence
with an added $k$, and the dual sequence satisfies it with an added $2k$. The formulation of
the dual recurrence here is derived from the sum-of-two-Leonardo-numbers definition.

## References

* Kantaphon Kuhapatanakul, *Note on the Generalized Leonardo Numbers*, The Fibonacci Quarterly
  62 (2024), no. 3, 201–207, pp. 201–202, Definition 2.1 and (2.1).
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

end

end MetaMathlibExt
