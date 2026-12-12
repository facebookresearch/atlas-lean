/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.IdentityBlockcipher
import CSLibExt.ComputerScience.BlindGuessKeyRecovery
public import Mathlib.Tactic.NormNum

/-!
# Tests for the identity blockcipher

* With $2$-bit keys, an adversary that asks no query and outputs a fixed key, and one that asks
  two queries and outputs the first answer, both recover the key with probability $1/4$.
* The blind-guess adversary, which outputs its uniform coin as the key, gets $1/|K|$ for the key
  set $K$ from the blind-guess baseline, and $2^{-k}$ from the theorem.
* With $1$-bit blocks the one-query distinguisher has PRP advantage $1/2$, and with $0$-bit
  blocks, where every permutation is the identity, it has advantage $0$.
-/

namespace Cslib.Crypto.KeyRecovery

open Cslib.Crypto.Framework Cslib.Crypto.PRP

/-- A fixed guess without queries recovers a $2$-bit key with probability $1/4$. -/
example (ℓ : ℕ) :
    keyRecoverySuccessRate
        (fun _ : Unit => (OracleComp.done 3 : OracleComp (BitVec ℓ) (BitVec ℓ) (BitVec 2)))
        (fun _ => 1) = 1 / 4 := by
  rw [(keyRecoverySuccessRate_and_prpAdvantage_identity 2 ℓ).1 Unit]
  norm_num

/-- Two queries do not help: outputting the first answer recovers a $2$-bit key with probability
$1/4$. -/
example :
    keyRecoverySuccessRate
        (fun _ : Unit => (OracleComp.query 1 fun y => OracleComp.query 2 fun _ =>
          OracleComp.done y : OracleComp (BitVec 2) (BitVec 2) (BitVec 2)))
        (fun _ => 1) = 1 / 4 := by
  rw [(keyRecoverySuccessRate_and_prpAdvantage_identity 2 2).1 Unit]
  norm_num

/-- The blind-guess baseline gives the blind guess the success probability $1/|K|$ for the key set
$K$. -/
example (k ℓ : ℕ) :
    keyRecoverySuccessRate (fun r : BitVec k => OracleComp.done (X := BitVec ℓ) (Y := BitVec ℓ) r)
        (fun _ => 1) =
      1 / (Fintype.card (BitVec k) : ℝ) := by
  rw [keyRecoverySuccessRate_blindGuess]

/-- The blind guess, computed by the theorem. -/
example (k ℓ : ℕ) :
    keyRecoverySuccessRate (fun r : BitVec k => OracleComp.done (X := BitVec ℓ) (Y := BitVec ℓ) r)
        (fun _ => 1) = 1 / 2 ^ k :=
  (keyRecoverySuccessRate_and_prpAdvantage_identity k ℓ).1 (BitVec k) _

/-- With $1$-bit blocks the one-query distinguisher has PRP advantage $1/2$. -/
example (k : ℕ) :
    prpAdvantage (fun _ : BitVec k => (1 : Equiv.Perm (BitVec 1)))
        (fun _ : Unit => OracleComp.query 0 fun y => OracleComp.done (decide (y = 0))) =
      1 / 2 := by
  rw [(keyRecoverySuccessRate_and_prpAdvantage_identity.{0} k 1).2]
  norm_num

/-- With $0$-bit blocks every permutation is the identity, and the advantage is $0$. -/
example (k : ℕ) :
    prpAdvantage (fun _ : BitVec k => (1 : Equiv.Perm (BitVec 0)))
        (fun _ : Unit => OracleComp.query 0 fun y => OracleComp.done (decide (y = 0))) = 0 := by
  rw [(keyRecoverySuccessRate_and_prpAdvantage_identity.{0} k 0).2]
  norm_num

end Cslib.Crypto.KeyRecovery
