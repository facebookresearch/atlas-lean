/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.PublicKey.PublicKeyCpaKeyTest

@[expose] public section

namespace Cslib.Crypto.Framework

/-- **Replacing the public-key distribution in chosen-message security.** For computationally
indistinguishable public-key marginals and common encryption, the CPA advantages of the same
adversary differ by at most twice the key-distinguishing advantage of `pubCpaKeyTest` at every
security parameter. This reduction samples a fair challenge bit and the adversary's coins,
encrypts the selected message under the supplied public key, and reports whether the guess
was correct.

Computational indistinguishability is negligible distinguishing advantage for every family
in `Admissible`; the reduction family must belong to this class. The source's probabilistic
polynomial-time class is supplied by the caller, since the framework does not model running
time. `pubCpaAdvantage` is the absolute success bias from `1/2`, while `advantage` is the
absolute difference of output probabilities; the bound retains the stated factor `2` with
these conventions. Each `M n` represents fixed-length messages. Arbitrary public-key laws
are covered, including lossy or simulated keys: the secret-key types may be `Unit`, and
neither decryption nor correctness is used. No finiteness or common-support assumption is
required.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023; J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd edition, CRC Press,
2020. -/
theorem_wanted pubCpaAdvantage_key_distribution_replacement
    {M PK SK₀ SK₁ C R : ℕ → Type*}
    (S₀ : (n : ℕ) → PKEScheme (M n) (PK n) (SK₀ n) (C n))
    (S₁ : (n : ℕ) → PKEScheme (M n) (PK n) (SK₁ n) (C n))
    (hEnc : ∀ n, (S₀ n).enc = (S₁ n).enc)
    (A : (n : ℕ) → PubCPAAdversary (M n) (PK n) (C n) (R n))
    (Admissible : ((n : ℕ) → PK n → PMF Bool) → Prop)
    (hCI : AsymptoticallySecure
      (fun n D => advantage (((S₀ n).gen.map Prod.fst).bind D)
        (((S₁ n).gen.map Prod.fst).bind D)) Admissible)
    (hReduction : Admissible (fun n => pubCpaKeyTest (S₀ n).enc (A n))) :
    ∀ n, |pubCpaAdvantage (S₀ n) (A n) - pubCpaAdvantage (S₁ n) (A n)| ≤
      2 * advantage
        (((S₀ n).gen.map Prod.fst).bind (pubCpaKeyTest (S₀ n).enc (A n)))
        (((S₁ n).gen.map Prod.fst).bind (pubCpaKeyTest (S₀ n).enc (A n)))

end Cslib.Crypto.Framework
