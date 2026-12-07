/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Oracle
public import CSLibExt.Crypto.Framework.Advantage
public import CSLibExt.Crypto.Framework.SSP.Package

/-!
# Packages in state-separating proofs

Typed probabilistic oracle programs and a specification of their package composition operations.
-/

@[expose] public section

namespace Cslib.Crypto.StatePackages

open Cslib.Crypto.Framework
open Cslib.Crypto.Framework.SSP (Sessions)

universe u v w

/-- An interface specifies the answer type of each oracle query. -/
abbrev Interface := PFunctor.{u, u}

/-- Imported oracle calls and internal sampling from arbitrary discrete distributions. -/
def effects (I : Interface.{u}) : PFunctor.{u + 1, u} :=
  ⟨I.A ⊕ (Σ T : Type u, PMF T), Sum.rec I.B (fun d => d.1)⟩

/-- Terminating adaptive programs with internal random sampling. -/
abbrev Program (I : Interface.{u}) (α : Type v) := (effects I).FreeM α

/-- Include the prerequisite's single-oracle computations without changing their queries. -/
def ofOracleComp {X Y : Type u} {α : Type v} :
    OracleComp X Y α → Program (OracleSig X Y) α
  | .pure a => .pure a
  | .liftBind x k => .liftBind (.inl x) fun y => ofOracleComp (k y)

/-- Evaluate sampling with fresh coins and thread the imported oracles' persistent state. -/
noncomputable def runProgram {I : Interface.{u}} {α : Type v} {R : Type w}
    (O : (q : I.A) → R → PMF (I.B q × R)) : Program I α → R → PMF (α × R)
  | .pure a, r => PMF.pure (a, r)
  | .liftBind (.inl q) k, r =>
      (O q r).bind fun z => runProgram O (k z.1) z.2
  | .liftBind (.inr d) k, r =>
      d.2.bind fun a => runProgram O (k a) r

/-- A package's local state is accessible only to its own exported oracle bodies. -/
/-- A package with state type `S`, exported interface `E` and imported interface `I`: an
initial distribution of its state, and, for every exported query `q` and state `s`, a
program that may call the oracles of `I` and draw random values and returns an answer to
`q` and the next state. -/
structure Package (S : Type u) (E I : Interface.{u}) where
  initial : PMF S
  body : (q : E.A) → S → Program I (E.B q × S)

/-- A closed package has an empty imported interface. -/
def IsClosed {S : Type u} {E I : Interface.{u}} (_P : Package S E I) : Prop :=
  IsEmpty I.A

/-- A game is a package together with the fact that it has no imports. -/
structure Game (S : Type u) (E : Interface.{u}) where
  imports : Interface.{u}
  package : Package S E imports
  closed : IsClosed package

/-- An adversary makes adaptive calls to the exported interface and outputs a bit. -/
abbrev Adversary (E : Interface.{u}) := Program E Bool

/-- Execute one exported call, retaining both the local and imported states. -/
noncomputable def runOracle {S R : Type u} {E I : Interface.{u}} (P : Package S E I)
    (O : (q : I.A) → R → PMF (I.B q × R)) (q : E.A) (st : S × R) :
    PMF (E.B q × (S × R)) :=
  (runProgram O (P.body q st.1) st.2).map fun z => (z.1.1, (z.1.2, z.2))

/-- For a game `G`, an exported query `q` and a state `s`, the distribution of the answer to
`q` and of the next state of `G` when `G` runs its code for `q` from `s`; a game calls no
oracle. -/
noncomputable def gameOracle {S : Type u} {E : Interface.{u}} (G : Game S E)
    (q : E.A) (s : S) : PMF (E.B q × S) :=
  (runProgram (fun q (_ : Unit) => (G.closed.false q).elim)
    (G.package.body q s) ()).map Prod.fst

/-- Sample the initial state once, then retain its updates throughout the adversary's run. -/
noncomputable def outputDistribution {S : Type u} {E : Interface.{u}} (G : Game S E)
    (A : Adversary E) : PMF Bool :=
  G.package.initial.bind fun s => (runProgram (gameOracle G) A s).map Prod.fst

/-- For an adversary `A` and games `G₀`, `G₁` with the same exported interface, `|Pr[A outputs
true against G₀] − Pr[A outputs true against G₁]|`. -/
noncomputable def distinguishingAdvantage {S T : Type u} {E : Interface.{u}}
    (A : Adversary E) (G₀ : Game S E) (G₁ : Game T E) : ℝ :=
  advantage (outputDistribution G₀ A) (outputDistribution G₁ A)

/-- The composition operations on packages, each specified by its behaviour against every
stateful import handler: sequential composition (the first package's imports answered by
the second's exports, both states retained), parallel composition (the interfaces tagged
by a sum, only the called component's state updated), and session replication (both
interfaces tagged by session, only the called session's state updated, the initial state
the product law); together with the advantage identity `distinguishingAdvantage A G₀ G₁ =
|Pr[true | G₀] − Pr[true | G₁]|`. -/
structure PackageComposition where
  sequential : {S T : Type u} → {E I J : Interface.{u}} →
    Package S E I → Package T I J → Package (S × T) E J
  sequential_initial : ∀ {S T : Type u} {E I J : Interface.{u}}
    (P : Package S E I) (Q : Package T I J),
    (sequential P Q).initial = P.initial.bind fun s => Q.initial.map fun t => (s, t)
  sequential_call : ∀ {S T R : Type u} {E I J : Interface.{u}}
    (P : Package S E I) (Q : Package T I J)
    (O : (q : J.A) → R → PMF (J.B q × R)) (q : E.A) (s : S) (t : T) (r : R),
    runOracle (sequential P Q) O q ((s, t), r) =
      (runOracle P (runOracle Q O) q (s, (t, r))).map
        fun z => (z.1, ((z.2.1, z.2.2.1), z.2.2.2))
  parallel : {S T : Type u} → {E F I J : Interface.{u}} →
    Package S E I → Package T F J → Package (S × T) (E + F) (I + J)
  parallel_initial : ∀ {S T : Type u} {E F I J : Interface.{u}}
    (P : Package S E I) (Q : Package T F J),
    (parallel P Q).initial = P.initial.bind fun s => Q.initial.map fun t => (s, t)
  parallel_left : ∀ {S T R : Type u} {E F I J : Interface.{u}}
    (P : Package S E I) (Q : Package T F J)
    (O : (q : (I + J).A) → R → PMF ((I + J).B q × R))
    (q : E.A) (s : S) (t : T) (r : R),
    runOracle (parallel P Q) O (.inl q) ((s, t), r) =
      (runOracle P (fun i => O (.inl i)) q (s, r)).map
        fun z => (z.1, ((z.2.1, t), z.2.2))
  parallel_right : ∀ {S T R : Type u} {E F I J : Interface.{u}}
    (P : Package S E I) (Q : Package T F J)
    (O : (q : (I + J).A) → R → PMF ((I + J).B q × R))
    (q : F.A) (s : S) (t : T) (r : R),
    runOracle (parallel P Q) O (.inr q) ((s, t), r) =
      (runOracle Q (fun j => O (.inr j)) q (t, r)).map
        fun z => (z.1, ((s, z.2.1), z.2.2))
  replicate : {S : Type u} → {E I : Interface.{u}} →
    (m : ℕ) → Package S E I →
      Package (Fin m → S) (Sessions m E) (Sessions m I)
  replicate_initial : ∀ {S : Type u} {E I : Interface.{u}} (m : ℕ)
    (P : Package S E I) (s : Fin m → S),
    (replicate m P).initial s = ∏ i, P.initial (s i)
  replicate_call : ∀ {S R : Type u} {E I : Interface.{u}} (m : ℕ) (P : Package S E I)
    (O : (q : (Sessions m I).A) → R → PMF ((Sessions m I).B q × R))
    (i : Fin m) (q : E.A) (s : Fin m → S) (r : R),
    runOracle (replicate m P) O (i, q) (s, r) =
      (runOracle P (fun j => O (i, j)) q (s i, r)).map
        fun z => (z.1, (Function.update s i z.2.1, z.2.2))
  advantage_eq : ∀ {S T : Type u} {E : Interface.{u}}
    (A : Adversary E) (G₀ : Game S E) (G₁ : Game T E),
    distinguishingAdvantage A G₀ G₁ =
      |(outputDistribution G₀ A true).toReal - (outputDistribution G₁ A true).toReal|

/-- **Packages and composition in state-separating proofs.** Packages are stateful
probabilistic oracle programs with typed exports and imports and an initial state law.
Sequential composition answers the first package's imports using the second package's
exports, retaining both states. Parallel composition tags the interfaces and updates only
the called component's state. Replication tags both interfaces by session, updates only
that session, and starts with the product joint law of the initial states.
Games have no imports; adversaries call their exports and output a bit. Their advantage
is the absolute difference of the two probabilities of outputting `true`.

Programs use terminating computation trees and discrete probability mass functions;
no running-time restriction is imposed. Session independence concerns local initial
states and fresh internal samples; connections to shared external packages are explicit
in the imported interface. These operations are requested as data, not a security theorem.

Source: Chris Brzuska et al., *State Separation for Code-Based Game-Playing Proofs*,
Advances in Cryptology – ASIACRYPT 2018, 2018. -/
def_wanted statePackages : PackageComposition.{u}

end Cslib.Crypto.StatePackages

end
