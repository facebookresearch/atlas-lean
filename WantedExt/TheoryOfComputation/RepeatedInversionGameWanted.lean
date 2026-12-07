/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Asymptotic

@[expose] public section

namespace Cslib.RepeatedInversionGameWanted

open Cslib.Crypto.Framework Cslib.Probability.PMF

/-- The repeated inversion game for a bitstring function `f` with polynomial repetition count
`t`: independently sample `t.eval n` uniform `n`-bit strings, give the adversary unary `1^n`
and all their images, and answer its adaptive requests by revealing the indexed samples.
The adversary wins exactly when its final index was never revealed and its candidate maps
under `f` to that index's image. Inputs and images may repeat; candidates are bitstrings of
any length and are evaluated without padding or truncation. An absent final answer loses,
including when `t.eval n = 0`.

The experiment is defined for any `f`; its restrictions `fun n x => f (List.ofFn x)` have the
family type used by `Cslib.Complexity.Classes.IsOneWayFunction` and `invertGame`.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6, 2023. -/
public def_wanted repeatedInversionGame (f : List Bool → List Bool) (t : Polynomial ℕ)
    (n : ℕ) {R : Type*} (coins : PMF R)
    (A : List Bool → (Fin (t.eval n) → List Bool) → R →
      OracleComp (Fin (t.eval n)) (Fin n → Bool)
        (Option (Fin (t.eval n) × List Bool))) :
    { game : PMF Bool //
      game = (uniformOfFintype (Fin (t.eval n) → Fin n → Bool)).bind fun xs =>
        coins.bind fun r =>
          (OracleComp.evalLog (fun i => PMF.pure (xs i))
            (A (List.replicate n true) (fun i => f (List.ofFn (xs i))) r)).map fun out =>
              match out.1 with
              | none => false
              | some (j, x') =>
                decide (j ∉ out.2.map Prod.fst ∧ f x' = f (List.ofFn (xs j))) }

end Cslib.RepeatedInversionGameWanted
