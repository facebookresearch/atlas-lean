/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.HashedGramCovariance
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Two different Gram queries on the same two-bucket sketch

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.6, Problem 3.6, pp. 75–76, concerns a squared counter. The
negative covariance and dependent bucket assignments in this finite example are verified here.
-/

open Finset MathlibExt.Probability.HashedGramCovariance

namespace MathlibExtTest.HashedGramCovariance

/-- **Exhaustive negative covariance on four keys.** Use two buckets, assigning the first
three keys independent bits and the last their XOR. Every pair of bucket values is uniform,
but four values have fixed parity. Enumerate all eight bucket tables and all sixteen sign
tables independently. The two distinct vector pairs below have true inner products one and
two; the estimated means are one and two, but the centered product averages to minus one.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.6, Problem 3.6(1)–(2), p. 76, asks about a single quadratic
query. This enumeration uses all entries of the actual shared bucket sketches. -/
public theorem two_buckets :
    let h (a : Fin 3 → Bool) : Fin 4 → Bool := ![a 0, a 1, a 2, xor (xor (a 0) (a 1)) (a 2)]
    let x : Fin 4 → ℤ := ![1, 1, 0, 0]
    let y : Fin 4 → ℤ := ![0, 1, 1, 0]
    let u : Fin 4 → ℤ := ![1, -1, 1, 0]
    let v : Fin 4 → ℤ := ![0, -1, 1, -1]
    let g (k : (Fin 3 → Bool) × (Fin 4 → Bool)) := gram (h k.1) k.2 x y
    let l (k : (Fin 3 → Bool) × (Fin 4 → Bool)) := gram (h k.1) k.2 u v
    (∀ i j, i ≠ j → ∀ b c, (univ.filter fun a ↦ h a i = b ∧ h a j = c).card = 2) ∧
    (∑ i, x i * y i) = 1 ∧ (∑ i, u i * v i) = 2 ∧ (∑ k, g k) = 128 ∧ (∑ k, l k) = 256 ∧
      (∑ k, (g k - 1) * (l k - 2)) = -128 := by
  decide +kernel

end MathlibExtTest.HashedGramCovariance
