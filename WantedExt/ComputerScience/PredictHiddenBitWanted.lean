/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Advantage

/-! # Predicting a hidden bit from a distinguishing test -/

@[expose] public section

namespace Cslib.Crypto.Framework

/-- **Predicting a hidden bit from a distinguishing test.** For any joint law of side information
and a hidden bit, a randomized test with signed gap `ε` between the actual bit and an independent
fair bit gives a predictor with success `1/2 + ε`: draw a fair bit, keep it on acceptance and flip
it on rejection. Conversely, a randomized predictor with success `1/2 + ε` gives the same signed
gap by testing agreement with the supplied bit.
The hidden bit need not be uniform or independent of the side information, and `ε` may be negative.

Sources: O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge University
Press, 2001; D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023. -/
theorem_wanted predictHiddenBit {Z : Type*} (joint : PMF (Z × Bool)) (ε : ℝ) :
    (∀ D : Z → Bool → PMF Bool,
      let real := joint.bind fun zb => D zb.1 zb.2
      let fresh := joint.bind fun zb => fairCoin.bind (D zb.1)
      let wins := joint.bind fun zb => fairCoin.bind fun r =>
        (D zb.1 r).map fun a => (if a then r else !r) == zb.2
      winProb real - winProb fresh = ε → winProb wins = 1 / 2 + ε) ∧
    (∀ P : Z → PMF Bool,
      let agree := fun z b => (P z).map (· == b)
      let real := joint.bind fun zb => agree zb.1 zb.2
      let fresh := joint.bind fun zb => fairCoin.bind (agree zb.1)
      winProb real = 1 / 2 + ε → winProb real - winProb fresh = ε)

end Cslib.Crypto.Framework

end
