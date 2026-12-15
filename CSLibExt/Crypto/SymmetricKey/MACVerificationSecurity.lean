/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games

/-!
# MAC security with verification queries

The strong unforgeability experiment for MACs in which the adversary interleaves signing queries,
answered with fresh tags, and verification queries, answered with the verification bit. It wins
when some verification query accepts a message–tag pair that the signing oracle had not returned
before that query. A signing-only forger that submits its final candidate as one verification
query wins exactly the strong forgery experiment `macStrongGame`.

## Main definitions

* `Cslib.Crypto.Framework.MACVerificationOracle`: signing and verification queries.
* `Cslib.Crypto.Framework.MACVerificationForger`: adversaries with both oracles.
* `Cslib.Crypto.Framework.runMACVerification`: running such an adversary against a MAC.
* `Cslib.Crypto.Framework.macStrongVerificationGame`: the experiment.
* `Cslib.Crypto.Framework.signThenVerify`, `Cslib.Crypto.Framework.MACForger.toVerification`: a
  signing-only forger that submits its final candidate as a verification query.
* `Cslib.Crypto.Framework.macStrongVerificationSecure`: security with verification queries, the
  predicate its characterization specifies.

## Main results

* `Cslib.Crypto.Framework.macStrongVerificationGame_toVerification`: with one final verification
  query, the experiment is the strong forgery experiment.

## References

* [M. Bellare and C. Namprempre, *Authenticated encryption: relations among notions and analysis
  of the generic composition paradigm* (Section 2, game SUF-CMA of Figure 6,
  p. 11)][bellare2007authenticated]
-/

@[expose] public section

namespace Cslib.Crypto.Framework

/-- Signing queries return tags; verification queries return Boolean answers. -/
def MACVerificationOracle (M T : Type) : PFunctor :=
  ⟨M ⊕ (M × T), fun q => match q with
    | .inl _ => T
    | .inr _ => Bool⟩

/-- An adaptive adversary with both signing and verification access. -/
structure MACVerificationForger (M T R : Type) where
  coins : PMF R
  forge : R → (MACVerificationOracle M T).FreeM Unit

/-- Runs a verification forger's oracle tree against the MAC `S` under key `k`, starting from a
given list of message–tag pairs and a given success flag. A signing query `m` is answered by a
fresh tag `t ← S.tag k m`, and `(m, t)` is added to the list; a verification query `(m, t)` is
answered by `S.verify k m t`, and sets the flag when it accepts and `(m, t)` is not in the list.
The flag is never reset, and the run outputs it. -/
noncomputable def runMACVerification {M K T : Type} [DecidableEq M] [DecidableEq T]
    (S : MACScheme M K T) (k : K) :
    (MACVerificationOracle M T).FreeM Unit → List (M × T) → Bool → PMF Bool
  | .pure _, _, won => PMF.pure won
  | .liftBind (.inl m) cont, signed, won =>
      (S.tag k m).bind fun t => runMACVerification S k (cont t) ((m, t) :: signed) won
  | .liftBind (.inr p) cont, signed, won =>
      runMACVerification S k (cont (S.verify k p.1 p.2)) signed
        (won || (S.verify k p.1 p.2 && decide (p ∉ signed)))

/-- The strong MAC experiment with verification queries: sample `k ← S.gen` and coins
`r ← A.coins`, and run `A.forge r`, answering signing queries with tags sampled from `S.tag k`
and verification queries with `S.verify k`. The experiment outputs `true` when some
verification query accepts a message–tag pair that the signing oracle had not returned before
that query. -/
noncomputable def macStrongVerificationGame {M K T R : Type}
    [DecidableEq M] [DecidableEq T] (S : MACScheme M K T)
    (A : MACVerificationForger M T R) : PMF Bool :=
  S.gen.bind fun k => A.coins.bind fun r => runMACVerification S k (A.forge r) [] false

/-- Turn a signing-only computation's final candidate into a verification query. -/
def signThenVerify {M T : Type} :
    OracleComp M T (M × T) → (MACVerificationOracle M T).FreeM Unit
  | .pure p => .liftBind (.inr p) fun _ => .pure ()
  | .liftBind m cont => .liftBind (.inl m) fun t => signThenVerify (cont t)

/-- A signing-only forger can submit its final candidate to the verification oracle. -/
def MACForger.toVerification {M T R : Type} (A : MACForger M T R) :
    MACVerificationForger M T R where
  coins := A.coins
  forge r := signThenVerify (A.forge r)

private theorem runMACVerification_signThenVerify {M K T : Type}
    [DecidableEq M] [DecidableEq T] (S : MACScheme M K T) (k : K)
    (c : OracleComp M T (M × T)) (signed : List (M × T)) (won : Bool) :
    runMACVerification S k (signThenVerify c) signed won =
      (OracleComp.evalLog (S.tag k) c).map fun p =>
        won || (S.verify k p.1.1 p.1.2 && decide (p.1 ∉ signed ++ p.2)) := by
  induction c generalizing signed won with
  | pure p =>
      simp only [signThenVerify, runMACVerification, OracleComp.evalLog, PMF.pure_map,
        List.append_nil]
  | liftBind m cont ih =>
      simp only [signThenVerify, runMACVerification, OracleComp.evalLog, PMF.map_bind]
      congr 1
      funext t
      rw [ih, PMF.map_comp]
      congr 1
      funext p
      simp only [Function.comp_apply, List.mem_append, List.mem_cons,
        or_left_comm, or_comm]

/-- With one final verification query, this is the existing strong forgery experiment. -/
theorem macStrongVerificationGame_toVerification {M K T R : Type}
    [DecidableEq M] [DecidableEq T] (S : MACScheme M K T) (A : MACForger M T R) :
    macStrongVerificationGame S A.toVerification = macStrongGame S A := by
  simp only [macStrongVerificationGame, MACForger.toVerification,
    runMACVerification_signThenVerify, macStrongGame, List.nil_append, Bool.false_or]

/-- **SUF-CMA security with verification queries.** The wanted predicate on MAC families holds
exactly when every efficient adversary family has negligible probability of winning
`macStrongVerificationGame`. The key is sampled from `S.gen`; signing answers are sampled
freshly from `S.tag`, and verification answers are `S.verify`. A win occurs at any accepting
verification query whose message-tag pair was not previously returned by signing. Later
signing answers do not erase that win. The signing-only, final-verification case is
`macStrongGame`, as established by `macStrongVerificationGame_toVerification`.

`Efficient` must specify the intended probabilistic polynomial-time adversary families,
including efficient sampling of their coins.
Running time is not represented by the oracle trees, so it is an explicit parameter;
a polynomial query bound alone does not supply this condition. Negligibility is written as
an eventual inverse-power bound for every natural exponent. The wanted data include the
predicate and its exact characterization, rather than asserting that every MAC is secure.

Source: M. Bellare and C. Namprempre, "Authenticated Encryption: Relations among Notions
and Analysis of the Generic Composition Paradigm", Journal of Cryptology 21(4), 2008,
pp. 469–491, Section 2, game SUF-CMA. -/
def macStrongVerificationSecure (M K T R : ℕ → Type)
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (T n)]
    (Efficient : ((n : ℕ) → MACVerificationForger (M n) (T n) (R n)) → Prop) :
    { Secure : ((n : ℕ) → MACScheme (M n) (K n) (T n)) → Prop //
      ∀ S, Secure S ↔ ∀ A, Efficient A → ∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        winProb (macStrongVerificationGame (S n) (A n)) ≤ 1 / (n : ℝ) ^ c } :=
  ⟨_, fun _ => Iff.rfl⟩

end Cslib.Crypto.Framework

end
