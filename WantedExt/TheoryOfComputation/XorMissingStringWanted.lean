/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.XorMissingStringWanted

/-- A valid XOR-Missing-String answer differs from every cross-pair bitwise XOR
of Alice's sequence `x` and Bob's sequence `y`. -/
def ValidAnswer {n m : ℕ} (x y : Fin m → Fin n → Bool) (s : Fin n → Bool) : Prop :=
  ∀ i j : Fin m, s ≠ fun k : Fin n => Bool.xor (x i k) (y j k)

/-- **XOR-Missing-String** `(n, m)` is the search problem in which Alice and Bob
each receive `m` strings of length `n` and output an `n`-bit string different
from every cross-pair bitwise XOR. Its relation accepts exactly the triples
`(x, y, s)` satisfying the admissible-instance bound and `ValidAnswer x y s`.
The bound `m < 2^(n/2)` is expressed equivalently as `m^2 < 2^n`, without
rounding `n/2` when `n` is odd. Repeated input strings are allowed; no positivity
assumption on `n` or `m` is imposed.

Source: Lijie Chen, Yang Hu and Hanlin Ren,
"New Algebrization Barriers to Circuit Lower Bounds via Communication Complexity
of Missing-String", ITCS 2026, arXiv:2511.14038v1, Problem 1.2. -/
public def_wanted xorMissingString (n m : ℕ) :
    { R : (Fin m → Fin n → Bool) → (Fin m → Fin n → Bool) → (Fin n → Bool) → Prop //
      ∀ (x y : Fin m → Fin n → Bool) (s : Fin n → Bool),
        R x y s ↔ m ^ 2 < 2 ^ n ∧ ValidAnswer x y s }

end Cslib.XorMissingStringWanted
