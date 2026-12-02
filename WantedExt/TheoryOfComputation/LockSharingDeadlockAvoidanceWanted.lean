/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Lock-sharing systems and deadlock avoidance control
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Basic
public import Mathlib.Basic.Finite.Defs

@[expose] public section

namespace Cslib.LockSharingDeadlockAvoidanceWanted

/-!
# Lock-sharing systems and deadlock avoidance control

A lock-sharing system is a parallel composition of processes that never
communicate but acquire and release locks from a shared pool; the deadlock
avoidance control problem asks for local strategies, one per process, that
never let the system deadlock.

A process (`Process`) is an automaton with states, actions, a set of locks,
a partial transition function to operation-state pairs, and an initial state.
Local configurations (`LocalConfig`) pair a state with the set of locks owned;
local steps (`LocalStep`) follow the transition function with the lock-update
rules, blocking on acquiring an owned lock or releasing an unowned one; local
runs (`LocalRun`) are finite step sequences from the initial configuration.

A lock-sharing system (`LockSharingSystem`) is a family of processes with
pairwise disjoint states and actions (enforced by dependent typing), a
partition of all actions into controllable and uncontrollable ones, and a
shared lock pool covered by the processes' lock sets. Global configurations
(`GlobalConfig`) combine one local configuration per process with pairwise
disjoint owned-lock sets; global steps (`GlobalStep`) advance one process;
global runs (`GlobalRun`) are finite step sequences from the initial
configuration.

A local strategy (`LocalStrategy`) maps each local run to a set of actions
possible after it, containing every possible uncontrollable action; a control
strategy (`ControlStrategy`) is one local strategy per process. A global run
respects (`Respects`) a control strategy when each step's action was allowed
from the acting process's strategy from its local run at that point (`GlobalRun.toLocal`). A run
leads to a deadlock (`LeadsToDeadlock`) when no single-step extension still
respects the strategy -- equivalently, since respected runs are prefix-closed,
when it cannot be prolonged to a longer respecting run -- and a strategy is
winning (`Winning`) when no run respecting it leads to a deadlock. The
deadlock avoidance control problem (`deadlockAvoidanceControl`) asks whether
a finite system, given by the tables of its transition functions and its
action partition, has a winning control strategy; its answer proposition is
pinned by an `Iff` to the existence of such a strategy.
-/

/-- Lock operations over a lock type `T`: acquiring a lock, releasing a lock,
or doing nothing. For a process using locks `T_p`, only operations mentioning
locks in `T_p` may occur in transitions (see `Process.delta_mem`). -/
inductive LockOp (T : Type) : Type where
  /-- Acquire the lock `t`. -/
  | acq : T → LockOp T
  /-- Release the lock `t`. -/
  | rel : T → LockOp T
  /-- Perform no lock operation. -/
  | nop : LockOp T

/-- The lock mentioned by an operation, if any. -/
def LockOp.lock? {T : Type} : LockOp T → Option T
  | .acq t => some t
  | .rel t => some t
  | .nop => none

/-- A process: an automaton with states `S`, actions `Act`, a set `uses` of
locks it may use, a partial transition function `delta` from state-action
pairs to operation-state pairs, and an initial state `init`. Transitions
mention only the process's own locks. -/
structure Process (S Act T : Type) where
  /-- The locks the process may acquire and release. -/
  uses : Set T
  /-- The partial transition function: `delta s a = some (op, s')` when action
  `a` in state `s` performs `op` and moves to `s'`, and `none` when `a` is
  impossible in `s`. -/
  delta : S → Act → Option (LockOp T × S)
  /-- The initial state. -/
  init : S
  /-- Transitions mention only the process's own locks. -/
  delta_mem : ∀ (s : S) (a : Act) (op : LockOp T) (s' : S),
    delta s a = some (op, s') → ∀ (t : T), op.lock? = some t → t ∈ uses

/-- A local configuration: a state and the set of locks the process owns. -/
structure LocalConfig {S Act T : Type} (A : Process S Act T) where
  /-- The current state. -/
  state : S
  /-- The locks the process currently owns. -/
  held : Set T
  /-- Owned locks are among the process's locks. -/
  held_subset : held ⊆ A.uses

/-- The initial local configuration: the initial state with no locks. -/
def initLocalConfig {S Act T : Type} (A : Process S Act T) : LocalConfig A where
  state := A.init
  held := ∅
  held_subset := Set.empty_subset _

/-- A local step `(s, B) →[(a, op)] (s', B')`: the transition function maps
`(s, a)` to `(op, s')`, and the owned locks update according to `op`:
unchanged for `nop`, gaining `t` for `acq t` (which requires `t ∉ B`), and
losing `t` for `rel t` (which requires `t ∈ B`). A process that tries to
acquire a lock it owns, or to release one it does not own, has no step:
it blocks. -/
def LocalStep {S Act T : Type} (A : Process S Act T)
    (c c' : LocalConfig A) (a : Act) (op : LockOp T) : Prop :=
  ∃ s' : S, A.delta c.state a = some (op, s') ∧ c'.state = s' ∧
    match op with
    | .nop => c'.held = c.held
    | .acq t => t ∈ A.uses ∧ t ∉ c.held ∧ c'.held = insert t c.held
    | .rel t => t ∈ A.uses ∧ t ∈ c.held ∧ c'.held = c.held \ {t}

/-- Finite local runs: sequences of local steps from the initial
configuration. -/
inductive LocalRun {S Act T : Type} (A : Process S Act T) :
    LocalConfig A → Type where
  /-- The empty run at the initial configuration. -/
  | nil : LocalRun A (initLocalConfig A)
  /-- Extend a run by one local step. -/
  | cons : ∀ {c c' : LocalConfig A}, LocalRun A c → (a : Act) →
      (op : LockOp T) → LocalStep A c c' a op → LocalRun A c'

/-- An action is possible after a local run's end configuration when some lock
operation continues the run with that action. -/
def PossibleAfter {S Act T : Type} (A : Process S Act T)
    (c : LocalConfig A) (a : Act) : Prop :=
  ∃ (op : LockOp T) (c' : LocalConfig A), LocalStep A c c' a op

/-- A lock-sharing system: a family of processes with pairwise disjoint states
and actions (enforced by the dependent typing `S p` and `Act p`, which keeps
each process's states and actions in its own type), a partition of all actions
into controllable actions (`control`) and uncontrollable ones (its complement),
and a shared pool `T` of locks, which processes may share: every lock is used
by some process, so `T` is the union of the processes' lock sets. -/
structure LockSharingSystem (P T : Type) (S Act : P → Type) where
  /-- The process of each index. -/
  proc : (p : P) → Process (S p) (Act p) T
  /-- The controllable actions; the uncontrollable (environment) actions are
  those with `¬ control p a`. -/
  control : (p : P) → Act p → Prop
  /-- Every lock is used by some process. -/
  locks_cover : ∀ t : T, ∃ p : P, t ∈ (proc p).uses

/-- A global configuration: a local configuration per process, with pairwise
disjoint owned-lock sets, so each lock is held by at most one process. -/
structure GlobalConfig {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) where
  /-- The local configuration of each process. -/
  configs : (p : P) → LocalConfig (Sys.proc p)
  /-- Owned-lock sets are pairwise disjoint. -/
  disjoint : ∀ (p q : P), p ≠ q → Disjoint (configs p).held (configs q).held

/-- The initial global configuration: every process in its initial local
configuration. The owned-lock sets are all empty, hence disjoint. -/
def initGlobalConfig {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) : GlobalConfig Sys where
  configs := fun p => initLocalConfig (Sys.proc p)
  disjoint := fun _ _ _ => by simp [initLocalConfig]

/-- A global step is a step of one process: process `p` takes a local step
with `(a, op)` while every other process keeps its local configuration. The
result is a global configuration, so its owned-lock sets are disjoint: in
particular, a process acquiring a lock held by another process has no global
step. -/
def GlobalStep {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act)
    (G G' : GlobalConfig Sys) (p : P) (a : Act p) (op : LockOp T) : Prop :=
  LocalStep (Sys.proc p) (G.configs p) (G'.configs p) a op ∧
    ∀ q : P, q ≠ p → G'.configs q = G.configs q

/-- Global runs: sequences of global steps from the initial configuration. -/
inductive GlobalRun {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) : GlobalConfig Sys → Type where
  /-- The empty run at the initial global configuration. -/
  | nil : GlobalRun Sys (initGlobalConfig Sys)
  /-- Extend a run by one global step. -/
  | cons : ∀ {G G' : GlobalConfig Sys}, GlobalRun Sys G → (p : P) →
      (a : Act p) → (op : LockOp T) → GlobalStep Sys G G' p a op →
      GlobalRun Sys G'

/-- The local run of one process within a global run: the subsequence of its
own steps. Needs decidable equality on processes to tell a process's own
steps from the others'. -/
noncomputable def GlobalRun.toLocal {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) [DecidableEq P]
    {G : GlobalConfig Sys} (r : GlobalRun Sys G) (p : P) :
    LocalRun (Sys.proc p) (G.configs p) := by
  induction r with
  | nil => exact LocalRun.nil
  | cons _r q a op hstep ih =>
    by_cases heq : q = p
    · subst heq
      exact LocalRun.cons ih a op hstep.1
    · have hqq := hstep.2 p (fun e => heq e.symm)
      rw [hqq]
      exact ih

/-- A local strategy: each local run maps to a set of actions possible after
it, containing every possible uncontrollable action. -/
structure LocalStrategy {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) (p : P) where
  /-- The actions allowed after each local run. -/
  act : (x : Σ c : LocalConfig (Sys.proc p), LocalRun (Sys.proc p) c) →
    Set (Act p)
  /-- Allowed actions are possible after the run. -/
  mem_possible : ∀ (x) (a : Act p), a ∈ act x →
    PossibleAfter (Sys.proc p) x.1 a
  /-- Every possible uncontrollable action is allowed. -/
  uncont_mem : ∀ (x) (a : Act p), ¬ Sys.control p a →
    PossibleAfter (Sys.proc p) x.1 a → a ∈ act x

/-- A control strategy: one local strategy per process, so each process
decides only from its own local run. -/
def ControlStrategy {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) : Type :=
  ∀ p : P, LocalStrategy Sys p

/-- A global run respects a control strategy when every step's action was
allowed by the acting process's strategy from its local run at that point. -/
inductive Respects {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) [DecidableEq P]
    (σ : ControlStrategy Sys) : (G : GlobalConfig Sys) →
    GlobalRun Sys G → Prop where
  /-- The empty run respects every strategy. -/
  | nil : Respects Sys σ (initGlobalConfig Sys) GlobalRun.nil
  /-- A step extends a respected run when its action is allowed. -/
  | cons : ∀ {G G' : GlobalConfig Sys} {r : GlobalRun Sys G},
      Respects Sys σ G r → ∀ {p : P} {a : Act p} {op : LockOp T}
      {h : GlobalStep Sys G G' p a op},
      a ∈ (σ p).act ⟨_, GlobalRun.toLocal Sys r p⟩ →
      Respects Sys σ G' (GlobalRun.cons r p a op h)

/-- A run leads to a deadlock when it cannot be prolonged by a single step
that still respects the strategy. Since respected runs are prefix-closed,
this is exactly when it cannot be prolonged to a longer respecting run. -/
def LeadsToDeadlock {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) [DecidableEq P]
    (σ : ControlStrategy Sys) {G : GlobalConfig Sys}
    (r : GlobalRun Sys G) : Prop :=
  ¬ ∃ (p : P) (a : Act p) (op : LockOp T) (G' : GlobalConfig Sys),
    GlobalStep Sys G G' p a op ∧
      a ∈ (σ p).act ⟨_, GlobalRun.toLocal Sys r p⟩

/-- A control strategy is winning when no run respecting it leads to a
deadlock. -/
def Winning {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) [DecidableEq P]
    (σ : ControlStrategy Sys) : Prop :=
  ∀ (G : GlobalConfig Sys) (r : GlobalRun Sys G),
    Respects Sys σ G r → ¬ LeadsToDeadlock Sys σ r

/-- The deadlock avoidance control problem: given a finite lock-sharing
system -- finitely many processes, each with finite states, actions and
locks, presented by the tables of its transition functions and the partition
of its actions into controllable and uncontrollable ones --, whether it has
a winning control strategy: local strategies, one per process, under which no
run leads to a deadlock. The wanted data is the problem's answer proposition,
pinned by the accompanying `Iff` to hold exactly when a winning control
strategy exists.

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
