/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.KeyRecovery

@[expose] public section

namespace Cslib.Crypto.KeyRecovery

open Cslib.Crypto.Framework

/-- **Blind-guess baseline for key recovery.** Let `K` and `X` be finite nonempty types and
`F : K → Equiv.Perm X`. The coin type is `K`, sampled uniformly and independently of the
uniform secret key. The adversary returns its coin `r` without making any oracle queries.
Its probability of recovering the sampled key is exactly `1 / |K|`.

Sources: Bellare and Rogaway, *Introduction to Modern Cryptography*, §4.7, Definition 4.12,
https://web.cs.ucdavis.edu/~rogaway/classes/227/spring05/book/main.pdf;
Boneh and Shoup, *A Graduate Course in Applied Cryptography*, v0.6, §4.1.1.3,
https://toc.cryptobook.us/book.pdf. -/
theorem_wanted keyRecoverySuccessRate_blindGuess {K X : Type*} [Fintype K] [Nonempty K]
    [Fintype X] [Nonempty X] (F : K → Equiv.Perm X) :
    keyRecoverySuccessRate (fun r : K => OracleComp.done (X := X) (Y := X) r) F =
      1 / (Fintype.card K : ℝ)

end Cslib.Crypto.KeyRecovery

end
