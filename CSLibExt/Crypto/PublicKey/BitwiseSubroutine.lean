/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.BitwiseEncryption

/-!
# Black-box subroutines and the costed bitwise reduction

A terminating subroutine in an atomic state-transition model, its first halting time and output,
and the challenge-splicing run of the bit-by-bit reduction with its transition count.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey

open Cslib.Crypto.Framework

/-- A terminating subroutine in an atomic state-transition model: `start` loads an input into a
state, `step` makes one transition and returns `none` at a halted state, `output` reads the result
from a state, and `terminates` says that from every input some number of transitions reaches a
halted state. -/
structure BitwiseSubroutine (I O : Type*) where
  State : Type
  start : I → State
  step : State → Option State
  output : State → O
  terminates : ∀ x, ∃ t : ℕ,
    step ((fun s => (step s).getD s)^[t] (start x)) = none

/-- The first halting time of `P` on `x`: the least `t` such that `step` returns `none` after `t`
transitions from `start x`. -/
noncomputable def BitwiseSubroutine.time {I O : Type*} (P : BitwiseSubroutine I O)
    (x : I) : ℕ := by
  classical
  exact Nat.find (P.terminates x)

/-- The output of `P` on `x`: `output` read at the state reached after `time x` transitions from
`start x`, its first halted state. -/
noncomputable def BitwiseSubroutine.run {I O : Type*} (P : BitwiseSubroutine I O)
    (x : I) : O :=
  P.output ((fun s => (P.step s).getD s)^[P.time x] (P.start x))

/-- The black-box splice for challenge bit `b`, key `pk`, coins `r`, coordinate `j`, encryption
coins `rs` and challenge ciphertext `c`. Let `x` be the word of `choose`'s output on `(pk, r)`
selected by `b`. Position `i` of the ciphertext word is `c` when `i = j`, and otherwise `encrypt`'s
output on `(pk, hybridWord x j i, rs i)`. The first component is `guess`'s output on
`(pk, ciphertexts, r)`; the second is the halting time of `choose` on `(pk, r)`, plus that of
`guess` on its input, plus that of `encrypt` at every position other than `j`. No other step is
charged. -/
noncomputable def bitwiseReductionRun {PK C R Rnd : Type*} {ℓ : ℕ}
    (choose : BitwiseSubroutine (PK × R) ((Fin ℓ → Bool) × (Fin ℓ → Bool)))
    (guess : BitwiseSubroutine (PK × (Fin ℓ → C) × R) Bool)
    (encrypt : BitwiseSubroutine (PK × Bool × Rnd) C)
    (b : Bool) (pk : PK) (r : R) (j : ℕ) (rs : Fin ℓ → Rnd) (c : C) : Bool × ℕ :=
  let x := pick (choose.run (pk, r)) b
  let cs := fun i : Fin ℓ => if (i : ℕ) = j then c else
    encrypt.run (pk, Bitwise.hybridWord x j i, rs i)
  let g := (pk, cs, r)
  (guess.run g, choose.time (pk, r) + guess.time g +
    ∑ i : Fin ℓ, if (i : ℕ) = j then 0 else
      encrypt.time (pk, Bitwise.hybridWord x j i, rs i))

end Cslib.Crypto.PublicKey

end
