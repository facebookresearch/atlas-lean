/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.AcyclicKeyChain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

@[expose] public section

namespace Cslib.Crypto.Homomorphic

open Cslib.Crypto.Framework Computability
open scoped BigOperators ENNReal

/-- **Acyclic chains of encrypted secret keys.** At depth `L`, sample `L + 1` key pairs
independently. Conditional on those keys, encrypt each bit of secret key `i` independently
under public key `i + 1`, retaining the `L` ciphertext lists in order. The public law projects
away the plaintext secrets. Validity means ordered, supported encryption of each encoded bit;
sampling additionally requires every key pair to be supported by key generation.

The `Fin` indices enforce one fewer link than key pairs. Depth zero and variable-length binary
secret encodings, including empty encodings, are allowed. No correctness or security assumption
is needed for this definition.

Source: Craig Gentry, *Fully Homomorphic Encryption Using Ideal Lattices*, STOC 2009,
pp. 169–178, leveled key generation on p. 171, with the direction of indexing reversed.
https://doi.org/10.1145/1536414.1536440 -/
theorem_wanted acyclicKeyChain_spec {PK SK C : Type*} (S : PKEScheme Bool PK SK C)
    (secretCode : Encoding SK Bool) (L : ℕ) :
    (∀ (keys : Fin (L + 1) → PK × SK)
        (ct : (i : Fin L) → Fin (secretCode.encode (keys i.castSucc).2).length → C),
      acyclicKeyChain S secretCode L (keys, fun i => List.ofFn (ct i)) =
        (∏ i, S.gen (keys i)) *
          ∏ i, ∏ j, S.enc (keys i.succ).1
            ((secretCode.encode (keys i.castSucc).2).get j) (ct i j)) ∧
    (∀ (pks : Fin (L + 1) → PK) (links : Fin L → List C),
      publicAcyclicKeyChain S secretCode L (pks, links) =
        ∑' sks : Fin (L + 1) → SK,
          acyclicKeyChain S secretCode L (fun i => (pks i, sks i), links)) ∧
    (∀ (keys : Fin (L + 1) → PK × SK) (links : Fin L → List C),
      ValidAcyclicKeyChain S secretCode keys links ↔
        ∀ i, List.Forall₂ (fun b c => c ∈ (S.enc (keys i.succ).1 b).support)
          (secretCode.encode (keys i.castSucc).2) (links i)) ∧
    (∀ (keys : Fin (L + 1) → PK × SK) (links : Fin L → List C),
      (keys, links) ∈ (acyclicKeyChain S secretCode L).support ↔
        (∀ i, keys i ∈ S.gen.support) ∧ ValidAcyclicKeyChain S secretCode keys links)

end Cslib.Crypto.Homomorphic

end
