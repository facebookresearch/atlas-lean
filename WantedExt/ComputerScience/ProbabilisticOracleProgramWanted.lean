/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Monadic
public import CSLibExt.Crypto.Framework.LazySampling

@[expose] public section

namespace Cslib.Crypto.Framework

/-- Private uniform sampling from every positive finite size. -/
noncomputable abbrev uniformSamples : SampleFam :=
  ⟨ℕ, fun n => Fin (n + 1), fun n => Cslib.Probability.PMF.uniformOfFintype (Fin (n + 1))⟩

/-- Oracle programs with dependent responses and private uniform sampling. -/
abbrev ProbOracleComp (Q : Type) (R : Q → Type) (X : Type) : Type :=
  (WithSample uniformSamples ⟨Q, R⟩).FreeM X

/-- **Probabilistic oracle programs and stateful semantics.** For queries `Q` and responses
`R q`, programs are the existing free-monad trees with return, `queryThen`, and `sampleThen`
constructors. Sequential composition is their existing lawful monad. A handler maps a state
and query to a distribution on the response and next state. Its interpreter returns a
distribution on the result and final state, obeys the three constructor equations, and threads
state through sequential composition. Private samples are uniform and leave the state unchanged.
The interpreter agrees with `LazySampling.runState` on embedded `OracleComp` programs, and its
singleton-state specialization agrees with the existing stateless probabilistic interpreter.

For the finite-tree model, every response type has a `Fintype` structure: the inductive trees
then have finite branching and finitely many nodes. Sampling uses `Fin (n + 1)`, covering every
positive finite size and excluding the empty set, on which no uniform probability law exists.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023;
M. Bellare and P. Rogaway, *The Security of Triple Encryption and a Framework for Code-Based
Game-Playing Proofs*, EUROCRYPT 2006, LNCS 4004. -/
def_wanted probabilisticOracleSemantics :
    { run : (Q : Type) → (R : Q → Type) → ((q : Q) → Fintype (R q)) →
        (X S : Type) → (S → (q : Q) → PMF (R q × S)) →
        ProbOracleComp Q R X → S → PMF (X × S) //
      (∀ (Q : Type) (R : Q → Type), LawfulMonad (ProbOracleComp Q R)) ∧
      (∀ (Q : Type) (R : Q → Type) (fR : (q : Q) → Fintype (R q)) (X S : Type)
          (h : S → (q : Q) → PMF (R q × S)) (x : X) (s : S),
        run Q R fR X S h (pure x) s = PMF.pure (x, s)) ∧
      (∀ (Q : Type) (R : Q → Type) (fR : (q : Q) → Fintype (R q)) (X S : Type)
          (h : S → (q : Q) → PMF (R q × S)) (q : Q)
          (k : R q → ProbOracleComp Q R X) (s : S),
        run Q R fR X S h (queryThen q k) s =
          (h s q).bind fun p => run Q R fR X S h (k p.1) p.2) ∧
      (∀ (Q : Type) (R : Q → Type) (fR : (q : Q) → Fintype (R q)) (X S : Type)
          (h : S → (q : Q) → PMF (R q × S)) (n : ℕ)
          (k : Fin (n + 1) → ProbOracleComp Q R X) (s : S),
        run Q R fR X S h (sampleThen n k) s =
          (Cslib.Probability.PMF.uniformOfFintype (Fin (n + 1))).bind
            fun i => run Q R fR X S h (k i) s) ∧
      (∀ (Q : Type) (R : Q → Type) (fR : (q : Q) → Fintype (R q)) (X Y S : Type)
          (h : S → (q : Q) → PMF (R q × S)) (c : ProbOracleComp Q R X)
          (k : X → ProbOracleComp Q R Y) (s : S),
        run Q R fR Y S h (c >>= k) s =
          (run Q R fR X S h c s).bind fun p => run Q R fR Y S h (k p.1) p.2) ∧
      (∀ (Q Y : Type) (fY : Fintype Y) (X S : Type)
          (h : S → Q → PMF (Y × S)) (c : OracleComp Q Y X) (s : S),
        run Q (fun _ => Y) (fun _ => fY) X S h (embed c) s =
          LazySampling.runState h c s) ∧
      (∀ (Q : Type) (R : Q → Type) (fR : (q : Q) → Fintype (R q)) (X : Type)
          (h : (q : Q) → PMF (R q)) (c : ProbOracleComp Q R X),
        run Q R fR X Unit (fun _ q => (h q).map fun r => (r, ())) c () =
          (FreeM.evalPMF (withSampleOracle uniformSamples h) c).map fun x => (x, ())) }

end Cslib.Crypto.Framework

end
