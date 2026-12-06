/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Advantage
public import CSLibExt.Crypto.Framework.Oracle
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

namespace Cslib.Crypto.KeyRecovery

open Cslib.Crypto.Framework

/-- Independently sample a uniform key and uniform adversary coins, run the forward oracle,
and return whether the adversary outputs the sampled key. -/
noncomputable def keyRecoveryGame {K X R : Type*} [Fintype K] [Nonempty K]
    [Fintype R] [Nonempty R] (A : R → OracleComp X X K) (F : K → Equiv.Perm X) :
    PMF Bool := by
  classical
  exact (Cslib.Probability.PMF.uniformOfFintype K).bind fun k =>
    (Cslib.Probability.PMF.uniformOfFintype R).map fun r =>
      decide (OracleComp.run (fun x => F k x) (A r) = k)

/-- A query budget holds for every coin choice and every possible reply path;
it places no bound on local computation between queries. -/
def IsKeyRecoveryQueryBounded {K X R : Type*} (A : R → OracleComp X X K) (q : ℕ) :
    Prop := ∀ r, FreeM.IsQueryBounded q (A r)

/-- **Key-recovery success rate.** For finite nonempty key, query/reply, and coin types,
`F` is a family of permutations and each `A r` is a terminating adaptive oracle algorithm.
The key and coins are drawn uniformly and independently. Only forward queries `x ↦ F k x`
are available. Recovery requires the output to equal the sampled key `k`, even when distinct
keys induce the same permutation. The rate is the probability of success itself.

For a budget `q`, restrict `A` by `IsKeyRecoveryQueryBounded A q`; this bounds oracle calls
on every reply path for every coin choice, without restricting local computation.

Sources: Bellare and Rogaway, *Introduction to Modern Cryptography*, §4.7, Definition 4.12,
https://web.cs.ucdavis.edu/~rogaway/classes/227/spring05/book/main.pdf;
Boneh and Shoup, *A Graduate Course in Applied Cryptography*, v0.6, §4.7.2, Attack Game 4.4,
https://toc.cryptobook.us/book.pdf, specialized to finite uniform coins. -/
def_wanted keyRecoverySuccessRate {K X R : Type*} [Fintype K] [Nonempty K]
    [Fintype X] [Nonempty X] [Fintype R] [Nonempty R]
    (A : R → OracleComp X X K) (F : K → Equiv.Perm X) :
    {p : ℝ // p = winProb (keyRecoveryGame A F)}

end Cslib.Crypto.KeyRecovery
