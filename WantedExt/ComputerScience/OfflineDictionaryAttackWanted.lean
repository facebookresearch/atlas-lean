/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Oracle

/-!
# Offline dictionary attack against hashed passwords
-/

@[expose] public section

namespace Cslib.Crypto.PasswordHash

open Cslib.Crypto.Framework

/-- Search an ordered dictionary through the hash oracle, stopping at the first matching hash. -/
def dictionaryAttack {Password Digest : Type*} [DecidableEq Digest]
    (D : List Password) (v : Digest) : OracleComp Password Digest (Option Password) :=
  match D with
  | [] => .done none
  | w :: rest => .query w fun hash =>
      if hash = v then .done (some w) else dictionaryAttack rest v

/-- **Offline dictionary attack.** Searching a finite ordered dictionary returns its first
candidate whose hash equals the supplied target, using at most the dictionary's cardinality
in hash-oracle evaluations. If the dictionary contains the original password, the attack
returns a candidate with the same hash. For any password law `μ`, its success probability is
at least the probability of dictionary membership.

The dictionary is a duplicate-free list, so its length is its cardinality; digest equality
is decidable. Collisions are allowed, and success means hash agreement. The target hash is
supplied to the attack, so producing it is not charged as an attack query.

Source: A. J. Menezes, P. C. van Oorschot and S. A. Vanstone, *Handbook of Applied
Cryptography*, CRC Press, 1996, §10.2.2(ii)–(iii). -/
theorem_wanted offlineDictionaryAttack {Password Digest : Type*} [DecidableEq Digest]
    (H : Password → Digest) (D : List Password) (hD : D.Nodup) :
    (∀ v : Digest,
      OracleComp.run H (dictionaryAttack D v) = D.find? (fun w => decide (H w = v)) ∧
      (OracleComp.queries H (dictionaryAttack D v)).length ≤ D.length) ∧
    (∀ pw : Password, pw ∈ D →
      ∃ w ∈ D, OracleComp.run H (dictionaryAttack D (H pw)) = some w ∧ H w = H pw) ∧
    (∀ μ : PMF Password,
      μ.toOuterMeasure {pw | pw ∈ D} ≤
        μ.toOuterMeasure {pw | ∃ w ∈ D,
          OracleComp.run H (dictionaryAttack D (H pw)) = some w ∧ H w = H pw})

end Cslib.Crypto.PasswordHash

end
