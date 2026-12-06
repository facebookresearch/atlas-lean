/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.GapCDH

@[expose] public section

namespace Cslib.Crypto.PublicKey.Assumptions

open Cslib.Crypto.Framework

/-- **Gap computational Diffie–Hellman assumption.** A public setup law specifies, at each
security parameter, a finite commutative group of prime order with a distinguished generator.
The assumption holds exactly when every probabilistic polynomial-time oracle adversary family
has negligible probability of outputting `g^(α * β)`, given the public description and
`(g, g^α, g^β)` for independent uniform exponents modulo the group order and independent
uniform random coins. Its adaptive DDH oracle answers a query `(g^x, g^y, g^z)` by deciding
`z = x * y` modulo the group order.

This characterizes the assumption; prime order alone does not assert hardness. The finite,
nonempty coin spaces model probabilistic adversaries. As in `GapCDH`, the caller supplies
`PPT` for the intended polynomial-time oracle model, including encodings and uniformity;
the framework does not formalize that model, and an empty admitted class is vacuous.
Success is the existing `cdhGame` with the solver run against `ddhOracle`; `GapCDH` uses
the equivalent real-DDH experiment `ElGamal.ddhReal` through `gapCdhGame`.

Sources: T. Okamoto and D. Pointcheval, *The Gap-Problems: A New Class of Problems for the
Security of Cryptographic Schemes*, PKC 2001, LNCS 1992, Sections 2.2–2.3 and 3.2;
D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Attack Game 10.5 and Section 10.5.2. -/
theorem_wanted gapCDH_iff {D S : ℕ → Type*} {G : (n : ℕ) → D n → Type*}
    [∀ n d, CommGroup (G n d)] [∀ n d, Fintype (G n d)]
    [∀ n d, DecidableEq (G n d)] [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (setup : (n : ℕ) → PMF (D n)) (q : (n : ℕ) → D n → ℕ)
    (g : (n : ℕ) → (d : D n) → G n d) (hprime : ∀ n d, (q n d).Prime)
    (hgen : ∀ n d (X : G n d), X ∈ Subgroup.zpowers (g n d))
    (hcard : ∀ n d, Fintype.card (G n d) = q n d)
    (PPT : ((n : ℕ) → (d : D n) → G n d → G n d → G n d → S n →
      OracleComp (G n d × G n d × G n d) Bool (G n d)) → Prop) :
    GapCDH setup q g hprime hgen hcard PPT ↔
      ∀ A, PPT A → NegligibleAdv fun n => winProb ((setup n).bind fun d =>
        letI : NeZero (q n d) := ⟨(hprime n d).ne_zero⟩
        cdhGame (q n d) (g n d) fun X Y s =>
          (A n d (g n d) X Y s).run (ddhOracle (hgen n d) (hcard n d)))

end Cslib.Crypto.PublicKey.Assumptions

end
