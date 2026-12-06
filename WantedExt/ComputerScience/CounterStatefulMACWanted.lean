/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Games

@[expose] public section

namespace Cslib.Crypto.CounterStatefulMAC

open Cslib.Crypto.Framework

/-- Supply successive natural-number nonces to adaptive signing queries, returning the nonce
with each tag. The initial counter is zero. -/
def counterQueries {M T α : Type*} :
    ℕ → OracleComp M (ℕ × T) α → OracleComp (M × ℕ) T α
  | _, .pure a => .pure a
  | i, .liftBind m next =>
    .liftBind (m, i) fun t => counterQueries (i + 1) (next (i, t))

/-- A stateful forgery `(m, (i, t))` becomes the nonce-based forgery `((m, i), t)`.
The reduction preserves the adversary's coins. -/
def counterReduction {M T R : Type*} (A : MACForger M (ℕ × T) R) :
    MACForger (M × ℕ) T R where
  coins := A.coins
  forge r := PFunctor.FreeM.bind (counterQueries 0 (A.forge r)) fun out =>
    .pure ((out.1, out.2.1), out.2.2)

/-- The counter-stateful MAC forgery experiment. At counter `i`, the signing oracle samples
`t` from `S.tag k (m, i)`, returns `(i, t)`, and increments the counter. Verification of
`(i, t)` uses `S.verify k (m, i) t`; a winning message must never have been signed. -/
noncomputable def counterGame {M K T R : Type*} [DecidableEq M]
    (S : MACScheme (M × ℕ) K T) (A : MACForger M (ℕ × T) R) : PMF Bool :=
  S.gen.bind fun k => A.coins.bind fun r =>
    (OracleComp.evalLog (S.tag k) (counterQueries 0 (A.forge r))).map fun p =>
      S.verify k (p.1.1, p.1.2.1) p.1.2.2 &&
        decide (p.1.1 ∉ p.2.map fun entry => entry.1.1)

/-- Every supported signing transcript has distinct nonces. Repeated queries are not
aborted: nonce-respecting security restricts the adversaries. -/
def NonceRespecting {M K T R : Type*} (S : MACScheme (M × ℕ) K T)
    (A : MACForger (M × ℕ) T R) : Prop :=
  ∀ k ∈ S.gen.support, ∀ r ∈ A.coins.support,
    ∀ p ∈ (OracleComp.evalLog (S.tag k) (A.forge r)).support,
      (p.2.map fun entry => entry.1.2).Nodup

/-- **Counter-stateful MACs from nonce-based MACs.** A nonce-based MAC is represented by
`MACScheme (M × ℕ) K T`, with the nonce supplied explicitly to tagging and verification.
If its forgery probability is at most `ε` for admissible nonce-respecting adversaries making
at most `q` signing queries, the counter-stateful construction has forgery probability at most
`ε` for any `q`-query adversary whose `counterReduction` is admissible.

Signing starts at zero, returns `(i, S(k, m, i))`, and increments the unbounded natural counter;
verification uses `V(k, m, t, i)`. Tagging may be randomized. The nonce-based experiment is
`macGame` on message/nonce pairs; the stateful experiment retains ordinary message freshness.
The admissible class is supplied explicitly: computational security uses an efficient class
closed under this reduction, rather than identifying efficiency with a query bound.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023.
https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf -/
theorem_wanted counterStatefulMAC_secure {M K T R : Type*} [DecidableEq M]
    (S : MACScheme (M × ℕ) K T) (q : ℕ) (ε : ℝ)
    (admissible : MACForger (M × ℕ) T R → Prop)
    (hSecure : ∀ B, admissible B → B.QueryBounded q → NonceRespecting S B →
      macAdvantage S B ≤ ε)
    (A : MACForger M (ℕ × T) R) (hAdmissible : admissible (counterReduction A))
    (hQueries : A.QueryBounded q) :
    winProb (counterGame S A) ≤ ε

end Cslib.Crypto.CounterStatefulMAC

end
