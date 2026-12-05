/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Deadlock avoidance control
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Games.LockSharing

@[expose] public section

namespace Cslib.LockSharingDeadlockAvoidanceWanted

/-!
# Deadlock avoidance control

The deadlock avoidance control problem asks whether a finite lock-sharing
system (`Cslib.Games.LockSharing.LockSharingSystem`) has a winning control
strategy: local strategies, one per process, under which no run respecting
them leads to a deadlock. Its answer proposition is pinned by an `Iff` to the
existence of such a strategy.
-/

open Cslib.Games.LockSharing

/-- The deadlock avoidance control problem: given a finite lock-sharing system, with finitely
many processes, each with finitely many states and actions, and finitely many locks, whether it
has a winning control strategy: local strategies, one per process, under which no run respecting
them leads to a deadlock. The declaration takes the system as an abstract finite instance, with
its transition functions and its partition of actions into controllable and uncontrollable ones;
it gives the semantic yes-condition of the problem, not an input encoding such as the tables of
the transition functions. The wanted data is the problem's answer proposition, pinned by the
accompanying `Iff` to hold exactly when a winning control strategy exists.

Source: H. Gimbert, C. Mascle, A. Muscholl and I. Walukiewicz, "Distributed
controller synthesis for deadlock avoidance", *Logical Methods in Computer
Science* 21(3), paper 24, 2025, doi:10.46298/lmcs-21(3:24)2025; the
Preliminaries section of arXiv:2204.12409v6 (processes, local configurations
and runs, lock-sharing systems, local and control strategies, and the
definition of the deadlock avoidance control problem). -/
public def_wanted deadlockAvoidanceControl {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) [DecidableEq P]
    (hP : Finite P) (hT : Finite T)
    (hS : ∀ p : P, Finite (S p)) (hA : ∀ p : P, Finite (Act p)) :
    { holds : Prop // holds ↔ ∃ σ : ControlStrategy Sys, Winning Sys σ }

end Cslib.LockSharingDeadlockAvoidanceWanted
