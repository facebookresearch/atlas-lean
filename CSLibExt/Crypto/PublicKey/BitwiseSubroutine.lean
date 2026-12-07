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

/-- A terminating subroutine in a fixed atomic state-transition model.
Inputs are loaded by `start`; `none` signals halting. Its cost is the number of
transitions until the first halted state, rather than a supplied runtime label. -/
structure BitwiseSubroutine (I O : Type*) where
  State : Type
  start : I → State
  step : State → Option State
  output : State → O
  terminates : ∀ x, ∃ t : ℕ,
    step ((fun s => (step s).getD s)^[t] (start x)) = none

/-- First halting time of a subroutine on an input. -/
noncomputable def BitwiseSubroutine.time {I O : Type*} (P : BitwiseSubroutine I O)
    (x : I) : ℕ := by
  classical
  exact Nat.find (P.terminates x)

/-- Output obtained by executing a subroutine to its first halted state. -/
noncomputable def BitwiseSubroutine.run {I O : Type*} (P : BitwiseSubroutine I O)
    (x : I) : O :=
  P.output ((fun s => (P.step s).getD s)^[P.time x] (P.start x))

/-- Execute the black-box splice with the first-stage output cached. The second
component counts only transitions of `choose`, `guess` and `encrypt`. By convention,
sampling the coordinate and coins, splicing ciphertexts, coordinate bookkeeping,
subroutine input loading, output reading and dispatch are not separately charged.
For a nonempty word and a sampled coordinate, there are exactly `ℓ - 1` encryption
calls; for an empty word there are none. -/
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
