/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Games

/-!
# Multi-challenge left-or-right CPA security

An adaptive oracle interface and its random-index single-challenge CPA reduction.
-/

@[expose] public section

namespace Cslib.Crypto.Framework

/-- Adaptive access to ordinary encryption (`inl`) and left-or-right encryption (`inr`).
As in `CPAAdversary`, the message type represents messages of one fixed length. -/
structure MultiCPAAdversary (M C R : Type*) where
  coins : PMF R
  run : R → OracleComp (M ⊕ (M × M)) C Bool

/-- At most `Q` left-or-right queries on every answer path; ordinary queries are uncounted. -/
def IsChallengeBounded {M C α : Type*} :
    ℕ → OracleComp (M ⊕ (M × M)) C α → Prop
  | _, .pure _ => True
  | Q, .liftBind (.inl _) k => ∀ c, IsChallengeBounded Q (k c)
  | 0, .liftBind (.inr _) _ => False
  | Q + 1, .liftBind (.inr _) k => ∀ c, IsChallengeBounded Q (k c)
termination_by structural _ c => c

/-- The challenge bound holds for every choice of adversary coins. -/
def MultiCPAAdversary.ChallengeBounded {M C R : Type*} (Q : ℕ)
    (A : MultiCPAAdversary M C R) : Prop :=
  ∀ r, IsChallengeBounded Q (A.run r)

/-- Replace left-or-right queries by ordinary encryption queries with one common bit. -/
def multiCpaSimulate {M C : Type*} (b : Bool) :
    OracleComp (M ⊕ (M × M)) C Bool → OracleComp M C Bool
  | .pure g => .pure g
  | .liftBind (.inl m) k => .liftBind m fun c => multiCpaSimulate b (k c)
  | .liftBind (.inr ms) k => .liftBind (pick ms b) fun c => multiCpaSimulate b (k c)

/-- The fixed-bit experiment samples one key and fresh randomness for every encryption. -/
noncomputable def multiCpaExp {M K C R : Type*} (S : SymmEncScheme M K C)
    (A : MultiCPAAdversary M C R) (b : Bool) : PMF Bool :=
  S.gen.bind fun k => A.coins.bind fun r =>
    FreeM.evalPMF (S.enc k) (multiCpaSimulate b (A.run r))

/-- The multi-challenge guessing game, with a single fair challenge bit. -/
noncomputable def multiCpaGame {M K C R : Type*} (S : SymmEncScheme M K C)
    (A : MultiCPAAdversary M C R) : PMF Bool :=
  bitGame (multiCpaExp S A)

/-- Plant the single challenge after `j` left-or-right queries. Earlier pairs use the right
message and later pairs use the left. If the index is never reached, submit `(dummy, dummy)`
and preserve the adversary's guess independently of the unused challenge ciphertext. -/
def multiCpaPlant {M C : Type*} (dummy : M) :
    ℕ → OracleComp (M ⊕ (M × M)) C Bool →
      OracleComp M C ((M × M) × (C → OracleComp M C Bool))
  | _, .pure g => .pure ((dummy, dummy), fun _ => .pure g)
  | j, .liftBind (.inl m) k => .liftBind m fun c => multiCpaPlant dummy j (k c)
  | 0, .liftBind (.inr ms) k => .pure (ms, fun c => multiCpaSimulate false (k c))
  | j + 1, .liftBind (.inr ms) k =>
      .liftBind ms.2 fun c => multiCpaPlant dummy j (k c)
termination_by structural _ c => c

/-- A single-challenge CPA adversary selecting its challenge index uniformly and independently
of the original coins. For `Q = 0`, it uses index zero and an unused dummy challenge. -/
noncomputable def multiCpaReduction {M C R : Type*} (A : MultiCPAAdversary M C R)
    (Q : ℕ) (dummy : M) : CPAAdversary M C (R × ℕ) where
  coins := A.coins.bind fun r => match Q with
    | 0 => PMF.pure (r, 0)
    | n + 1 => (Cslib.Probability.PMF.uniformOfFintype (Fin (n + 1))).map
        fun j => (r, j.val)
  run := fun rj => multiCpaPlant dummy rj.2 (A.run rj.1)

/-- **Query-count bound on the multi-challenge left-or-right CPA advantage, as a statement.** For an
adversary making at most `Q` adaptive left-or-right queries, its guessing advantage is at most
`Q` times the CPA guessing advantage of `multiCpaReduction`. Thus any single-challenge security
bound applying to this reduction gives the corresponding multi-challenge bound.

The reduction uses only its encryption oracle and its one challenge, with no access to the key.
Both advantages use `|Pr[correct guess] - 1/2|`. The bound includes `Q = 0`; `dummy` supplies a
message for an unused equal-message challenge when the selected index is not reached.
Only oracle queries are modelled, with no running-time claim.

Bellare et al. (Theorem 4) state this for adversaries whose only oracle is the left-or-right
oracle, with every query counted toward `Q`, and `Q ≥ 1`.

Sources: M. Bellare, A. Desai, E. Jokipii and P. Rogaway, *A Concrete Security Treatment of
Symmetric Encryption*, FOCS 1997; D. Boneh and V. Shoup, *A Graduate Course in Applied
Cryptography*, version 0.6, 2023. -/
theorem_wanted multiCpaAdvantage_le {M K C R : Type*} (S : SymmEncScheme M K C)
    (A : MultiCPAAdversary M C R) (Q : ℕ) (dummy : M)
    (hQ : A.ChallengeBounded Q) :
    guessAdvantage (multiCpaGame S A) ≤ (Q : ℝ) * cpaAdvantage S (multiCpaReduction A Q dummy)

end Cslib.Crypto.Framework
