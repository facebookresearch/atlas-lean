/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games

/-!
# Factoring public-key CPA games by the public-key marginal

The public-key CPA game never uses the secret key. Its continuation at a supplied public key is
itself a CPA game, using a point mass on that key and a dummy secret key. Running this continuation
is the test used to distinguish the two public-key marginals in the key-replacement argument.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January
  2023, Attack Games 3.3 and 11.1.
-/

public section

namespace Cslib.Crypto.Framework

variable {M PK SK C R : Type*}

/-- **Public-key test from a CPA adversary.** On input `pk`, run `pubCpaGame` with public key fixed
at `pk`, encryption `enc` and adversary `A`, and output whether `A` guessed the fair challenge bit.
The dummy secret key and always-failing decryption are not used by this game. -/
noncomputable def pubCpaKeyTest (enc : PK → M → PMF C) (A : PubCPAAdversary M PK C R)
    (pk : PK) : PMF Bool :=
  pubCpaGame (SK := Unit) ⟨PMF.pure (pk, ()), enc, fun _ _ => none⟩ A

/-- **Left-or-right experiment on the public-key marginal.** The experiment first draws the public
key from the first marginal of key generation, then draws the adversary's coins, encrypts the
selected message, and outputs the guess. -/
theorem pubCpaExp_eq_bind_publicKey (S : PKEScheme M PK SK C) (A : PubCPAAdversary M PK C R)
    (b : Bool) :
    pubCpaExp S A b = (S.gen.map Prod.fst).bind fun pk => A.coins.bind fun r =>
      (S.enc pk (pick (A.choose pk r) b)).map fun c => A.guess pk c r := by
  rw [PMF.bind_map]
  rfl

/-- **Fixed-key CPA test.** For a given public key, the test runs the bit-guessing game that samples
`A`'s coins, encrypts the selected message under that same key, and passes the ciphertext to `A`.
There is no key-generation sample in the resulting game. -/
theorem pubCpaKeyTest_eq_bitGame (enc : PK → M → PMF C) (A : PubCPAAdversary M PK C R) (pk : PK) :
    pubCpaKeyTest enc A pk = bitGame fun b => A.coins.bind fun r =>
      (enc pk (pick (A.choose pk r) b)).map fun c => A.guess pk c r := by
  unfold pubCpaKeyTest pubCpaGame
  congr 1
  funext b
  simp only [pubCpaExp_eq_bind_publicKey, PMF.pure_map, PMF.pure_bind]

/-- **CPA game as a public-key test.** Sampling the key pair in the CPA game has the same effect
as drawing only its public-key marginal and running the fixed-key test with the same encryption
and adversary. -/
theorem pubCpaGame_eq_bind_publicKey (S : PKEScheme M PK SK C) (A : PubCPAAdversary M PK C R) :
    pubCpaGame S A = (S.gen.map Prod.fst).bind (pubCpaKeyTest S.enc A) := by
  simp only [pubCpaGame, bitGame, pubCpaExp_eq_bind_publicKey, PMF.map_bind]
  rw [PMF.bind_comm fairCoin (S.gen.map Prod.fst)]
  congr 1
  funext pk
  simp only [pubCpaKeyTest_eq_bitGame, bitGame, PMF.map_bind]

end Cslib.Crypto.Framework
