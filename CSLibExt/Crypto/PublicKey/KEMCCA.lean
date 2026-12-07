/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.KEM

/-!
# Chosen-ciphertext security of key encapsulation

The CCA experiment for a key-encapsulation mechanism (Boneh and Shoup, Exercise 12.5) is the CPA
experiment `kemExp` of `CSLibExt.Crypto.PublicKey.KEM` in which the adversary also has a
decapsulation oracle. As `pubDecOracle` does for the challenge ciphertext of `pubCcaGame`, the
oracle answers `⊥` on the challenge encapsulation, which is equivalent to forbidding that query.

* `KEMCCAAdversary PK E K R`: from the public key, the challenge encapsulation and a candidate
  key, the adversary runs an oracle algorithm (`OracleComp`) whose queries are encapsulations,
  answered in `Option K`, and outputs a guess; `KEMCCAAdversary.QueryBounded q` bounds its
  decapsulation queries.
* `decapsOracle S sk ch`, `kemCcaExp`, `kemCcaGame = bitGame (kemCcaExp S A)` and
  `kemCcaAdvantage`. The experiment chooses the real or a uniform key with `kemExp`'s
  `challengeKey`. `kemCcaAdvantage_eq`: the guessing advantage is half the distinguishing
  advantage `|Pr[W₀] - Pr[W₁]|` between the two worlds, which is Boneh and Shoup's form.
* `KEMAdversary.toCCA`: a CPA adversary as a CCA adversary that makes no decapsulation queries
  (`KEMAdversary.toCCA_queryBounded`). `kemCcaGame_toCCA`: its CCA game is its CPA game
  `kemGame`, so the two advantages agree (`kemCcaAdvantage_toCCA`).

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Exercise 12.5.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.KEM

open Cslib.Crypto.Framework FreeM OracleComp

/-- **Chosen-ciphertext adversary against a KEM.** From the public key, the challenge
encapsulation and a candidate key, it runs an oracle algorithm with decapsulation queries (a
query `e` is answered in `Option K`, with `none` for `⊥`) and guesses whether the key is random.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
Exercise 12.5: the adversary of the 1CCA attack game for a KEM, which is sent a key and the
challenge encapsulation, makes decryption queries and outputs a bit. -/
structure KEMCCAAdversary (PK E K R : Type*) where
  /-- The distribution of the adversary's random coins. -/
  coins : PMF R
  /-- The guess (`true`: the key is random), with access to the decapsulation oracle. -/
  guess : PK → E → K → R → OracleComp E (Option K) Bool

-- The KEM CCA adversary makes at most `q` decapsulation queries, along every path.
def KEMCCAAdversary.QueryBounded {PK E K R : Type*} (q : ℕ) (A : KEMCCAAdversary PK E K R) :
    Prop :=
  ∀ pk e k r, IsQueryBounded q (A.guess pk e k r)

section CCA

variable {K PK SK E R : Type*} [DecidableEq E]

/-- **Decapsulation oracle of the KEM CCA experiment.** With secret key `sk`, it answers a query
`e` with the decapsulation of `e`, and with `⊥` when `e` is the challenge encapsulation `ch`.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
Exercise 12.5, whose challenger answers each decryption query `ĉ` with `Dkem(sk, ĉ)` and admits
no query equal to the challenge encapsulation; here that query is answered with `⊥` instead, as
`pubDecOracle` answers the challenge ciphertext. -/
noncomputable def decapsOracle (S : KEMScheme K PK SK E) (sk : SK) (ch : E) :
    E → PMF (Option K) :=
  fun e => PMF.pure (if ch = e then none else S.decaps sk e)

variable [Fintype K] [Nonempty K]

/-- **KEM CCA experiment with a fixed challenge bit.** The CPA experiment `kemExp` with
challenge bit `b`, in which the adversary's guess is run against the decapsulation oracle for the
challenge encapsulation.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
Exercise 12.5: Experiment `b` of the 1CCA attack game for a KEM, with `false` for `0` (the
encapsulated key) and `true` for `1` (a uniform key); the book admits no decryption query equal to
the challenge encapsulation, which the oracle here answers with `⊥`. -/
noncomputable def kemCcaExp (S : KEMScheme K PK SK E) (A : KEMCCAAdversary PK E K R) (b : Bool) :
    PMF Bool :=
  S.gen.bind fun kp => A.coins.bind fun r => (S.encaps kp.1).bind fun ke =>
    (challengeKey b ke.1).bind fun k => evalPMF (decapsOracle S kp.2 ke.2) (A.guess kp.1 ke.2 k r)

/-- **CCA experiment for key encapsulation.** A uniform bit selects the encapsulated key or a
uniform key; the adversary sees the public key, the encapsulation and that key, and has a
decapsulation oracle that answers `⊥` on the challenge encapsulation; the experiment outputs `1`
when the adversary guesses the bit.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
Exercise 12.5, the 1CCA attack game for a KEM, in the bit-guessing version of Section 2.2.5.1;
the book admits no decryption query equal to the challenge encapsulation, which the oracle here
answers with `⊥`. -/
noncomputable def kemCcaGame (S : KEMScheme K PK SK E) (A : KEMCCAAdversary PK E K R) :
    PMF Bool :=
  bitGame (kemCcaExp S A)

/-- **KEM CCA advantage.** The bit-guessing advantage `|Pr[kemCcaGame S A = 1] - 1/2|` of the
CCA experiment for key encapsulation.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
the bit-guessing advantage of Section 2.2.5.1 for the 1CCA attack game of Exercise 12.5. That
exercise defines the distinguishing advantage `1CCAadv[A, Ekem] = |Pr[W₀] - Pr[W₁]|`, which is
twice the bit-guessing one by equation (2.11). -/
noncomputable def kemCcaAdvantage (S : KEMScheme K PK SK E) (A : KEMCCAAdversary PK E K R) : ℝ :=
  guessAdvantage (kemCcaGame S A)

/-- **KEM CCA advantage as half the distinguishing advantage.** The KEM CCA advantage is half
the distinguishing advantage between the encapsulated-key and the uniform-key experiments.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
equation (2.11) of Section 2.2.5.1, for the 1CCA attack game of Exercise 12.5. -/
theorem kemCcaAdvantage_eq (S : KEMScheme K PK SK E) (A : KEMCCAAdversary PK E K R) :
    kemCcaAdvantage S A = advantage (kemCcaExp S A true) (kemCcaExp S A false) / 2 :=
  guessAdvantage_bitGame _

end CCA

/-! ### The CPA experiment as the case without decapsulation queries -/

/-- **CPA adversary against a KEM as a CCA adversary.** The CCA adversary with the coins and
the guess of a CPA adversary, which makes no decapsulation queries.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
comparing the attack games for a KEM of Exercise 11.9 (semantic security) and Exercise 12.5 (1CCA
security), the second of which adds decryption queries to the first. -/
def KEMAdversary.toCCA {PK E K R : Type*} (A : KEMAdversary PK E K R) :
    KEMCCAAdversary PK E K R where
  coins := A.coins
  guess pk e k r := pure (A.guess pk e k r)

-- The CCA adversary of a CPA adversary makes no decapsulation queries.
theorem KEMAdversary.toCCA_queryBounded {PK E K R : Type*} (A : KEMAdversary PK E K R) :
    A.toCCA.QueryBounded 0 := fun _ _ _ _ =>
  isQueryBounded_pure 0 _

section ToCCA

variable {K PK SK E R : Type*} [DecidableEq E] [Fintype K] [Nonempty K]

-- The CCA experiment of `A.toCCA` is the CPA experiment of `A`, for each challenge bit.
theorem kemCcaExp_toCCA (S : KEMScheme K PK SK E) (A : KEMAdversary PK E K R) (b : Bool) :
    kemCcaExp S A.toCCA b = kemExp S A b := by
  simp only [kemCcaExp, kemExp, KEMAdversary.toCCA, evalPMF_pure, PMF.map, Function.comp_def]

/-- **The KEM CPA experiment is the CCA experiment without decapsulation queries**: for a CPA
adversary `A`, the CCA game of `A.toCCA` is the CPA game `kemGame S A`.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
comparing the attack games for a KEM of Exercise 11.9 (semantic security) and Exercise 12.5 (1CCA
security), the second of which adds decryption queries to the first. -/
theorem kemCcaGame_toCCA (S : KEMScheme K PK SK E) (A : KEMAdversary PK E K R) :
    kemCcaGame S A.toCCA = kemGame S A := by
  rw [kemCcaGame, kemGame]
  exact congrArg bitGame (funext (kemCcaExp_toCCA S A))

-- So the CCA advantage of `A.toCCA` is the CPA advantage of `A`: CCA security implies CPA
-- security.
theorem kemCcaAdvantage_toCCA (S : KEMScheme K PK SK E) (A : KEMAdversary PK E K R) :
    kemCcaAdvantage S A.toCCA = kemAdvantage S A := by
  rw [kemCcaAdvantage, kemAdvantage, kemCcaGame_toCCA]

end ToCCA

end Cslib.Crypto.PublicKey.KEM
