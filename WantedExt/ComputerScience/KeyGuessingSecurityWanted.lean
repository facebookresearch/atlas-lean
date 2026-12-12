/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.DHSecurity
public import CSLibExt.Crypto.Framework.Asymptotic

@[expose] public section

namespace Cslib.Crypto.AnonymousKeyExchange

open Cslib.Crypto.Framework

/-- **Key-guessing security of anonymous key exchange.** Represent a pair of interacting
probabilistic algorithms by its honest execution law `honest n` on transcript/key pairs
at security parameter `n`. The returned predicate `secure` holds exactly when, for every
adversary family `A` satisfying `Admissible`, the probability that `A n`, given only the
honest transcript, outputs the shared key is negligible as a function of `n`:
`secure ↔ ∀ A, Admissible A → NegligibleAdv (fun n => Pr[A n (transcript) = key])`.
The adversary's random output is sampled from `A n transcript` after the honest execution.
Key equality is decidable. Computational efficiency is represented by the supplied
`Admissible` predicate on whole families; it is not inferred from their PMF types.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.5,
2020, Section 10.1 (p. 399), Attack Game 10.1 and Definition 10.1,
https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_5.pdf. -/
def_wanted keyGuessingSecure {T K : ℕ → Type*} [∀ n, DecidableEq (K n)]
    (honest : (n : ℕ) → PMF (T n × K n))
    (Admissible : ((n : ℕ) → T n → PMF (K n)) → Prop) :
    { secure : Prop // secure ↔
      AsymptoticallySecure
        (fun n (A : T n → PMF (K n)) =>
          winProb ((honest n).bind fun tk =>
            (A tk.1).map fun guess => decide (guess = tk.2)))
        Admissible }

end Cslib.Crypto.AnonymousKeyExchange

end
