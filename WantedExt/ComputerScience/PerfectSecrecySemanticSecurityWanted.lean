/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.CpaPureStages

public section

namespace Cslib.Crypto.Framework

/-- **Perfectly secret ciphers have zero one-time semantic-security advantage.** If the
key-averaged ciphertext laws coincide for every admissible challenge pair, every adversary
selecting such pairs and making zero encryption-oracle queries across both stages has guessing
advantage `|Pr[correct guess] - 1/2| = 0`. The challenge ciphertext is supplied separately.
Key generation, encryption and adversary coins may be arbitrary probability mass functions;
there is no computational bound or finiteness assumption on their carrier types.

Global perfect secrecy supplies `hLaw` for any admissibility predicate. Requiring equality only
on admissible pairs also covers the variable-length one-time pad on equal-length challenges;
the fixed-length and group one-time pads satisfy global ciphertext-law equality.

Sources: C. E. Shannon, "Communication Theory of Secrecy Systems", Bell System Technical
Journal 28(4), 1949, §10, Theorem 6; D. Boneh and V. Shoup, *A Graduate Course in Applied
Cryptography*, version 0.6, 2023, Theorem 2.1 and §2.2.2, Attack Game 2.1. -/
theorem_wanted perfectSecrecySemanticSecurity {M K C R : Type*}
    (S : SymmEncScheme M K C) (A : CPAAdversary M C R) (Admissible : M → M → Prop)
    (hA : A.QueryBounded 0)
    (hPairs : ∀ r ∈ A.coins.support, ∀ out,
      A.run r = OracleComp.done out → Admissible out.1.1 out.1.2)
    (hLaw : ∀ m₀ m₁, Admissible m₀ m₁ →
      (S.gen.bind fun k => S.enc k m₀) = (S.gen.bind fun k => S.enc k m₁)) :
    cpaAdvantage S A = 0

end Cslib.Crypto.Framework

end
