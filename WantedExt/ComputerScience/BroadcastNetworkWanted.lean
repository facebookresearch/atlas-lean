/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Relation

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Broadcast protocols and their networks

A broadcast protocol is a finite-state machine whose transitions broadcast
(`!!a`) or receive (`?a`) messages. Its network runs any number of identical
copies: one process broadcasts, every other process that can receive the
message takes a reception transition, and the rest stay put. A protocol is
*Wait-Only* if no state has both an outgoing broadcast and an outgoing
reception.

The model below follows Definition 2.1 and Section 2.1 of Guillou, Sangnier
and Sznajder (numbering of arXiv:2506.22144v1). Broadcast protocols were
introduced by Emerson and Namjoshi; Esparza, Finkel and Mayr showed that
broadcasts simulate rendezvous and that liveness is undecidable, and
coverability is Ackermann-complete (Esparza, Finkel and Mayr; Schmitz and
Schnoebelen), as the first source cites them. The paper later assumes the
initial state is an action state for its Wait-Only analysis; that remark is
not part of the model stated here.

## References

- Lucie Guillou, Arnaud Sangnier and Nathalie Sznajder, "Wait-Only Broadcast
  Protocols Are Easier to Verify", 50th International Symposium on
  Mathematical Foundations of Computer Science (MFCS 2025), Leibniz
  International Proceedings in Informatics (LIPIcs) 345, pp. 53:1--53:17,
  2025, <https://doi.org/10.4230/LIPIcs.MFCS.2025.53>. Read in
  arXiv:2506.22144v1, <https://arxiv.org/abs/2506.22144v1>; Section 1,
  Definition 2.1 and Section 2.1.
- Javier Esparza, Alain Finkel and Richard Mayr, "On the Verification of
  Broadcast Protocols", Proceedings of the 14th Annual IEEE Symposium on
  Logic in Computer Science (LICS 1999), pp. 352--359, 1999,
  <https://doi.org/10.1109/LICS.1999.782630> (cited as in the first source).
- Sylvain Schmitz and Philippe Schnoebelen, "The power of well-structured
  systems", in *Concurrency Theory (CONCUR 2013)*, Lecture Notes in Computer
  Science 8052, Springer, 2013, pp. 5--24 (cited as in the first source).
-/

@[expose] public section

namespace Cslib.BroadcastNetworkWanted

/-- Operations over a message alphabet `Msg`: `bcast a` broadcasts the message
`a` (`!!a`) and `recv a` receives it (`?a`). Together they are `Op_Σ`. -/
inductive BroadcastOp (Msg : Type*) where
  /-- Broadcast of message `a` (`!!a`). -/
  | bcast (a : Msg) : BroadcastOp Msg
  /-- Reception of message `a` (`?a`). -/
  | recv (a : Msg) : BroadcastOp Msg

/-- A broadcast protocol `P = (Q, Σ, qin, T)`: a finite set `Q` of states, a
finite set `Msg` of messages, an initial state `qin`, and transitions
`trans ⊆ Q × Op_Σ × Q`. Finiteness of `Q` and `Msg` is required through
`Fintype` instances at use sites. -/
structure BroadcastProtocol (Q Msg : Type*) where
  /-- The initial state `qin ∈ Q`. -/
  qin : Q
  /-- The transition set `T ⊆ Q × Op_Σ × Q`. -/
  trans : Set (Q × BroadcastOp Msg × Q)

namespace BroadcastProtocol

/-- Messages receivable in `q`: `R(q) = {a | (q, ?a, q') ∈ T}`. -/
def receivable {Q Msg : Type*} (P : BroadcastProtocol Q Msg) (q : Q) :
    Set Msg :=
  {a | ∃ q', (q, .recv a, q') ∈ P.trans}

/-- A protocol is *Wait-Only* if no state has both an outgoing broadcast and
an outgoing reception. -/
def IsWaitOnly {Q Msg : Type*} (P : BroadcastProtocol Q Msg) : Prop :=
  ∀ q, (∀ (a : Msg) (q' : Q), (q, .recv a, q') ∈ P.trans → False) ∨
    (∀ (a : Msg) (q' : Q), (q, .bcast a, q') ∈ P.trans → False)

end BroadcastProtocol

/-- An `n`-process configuration `C ∈ Q^n`: `C e` is the state of process `e`.
The size `‖C‖` is the index `n`. -/
abbrev Config {Q Msg : Type*} (_P : BroadcastProtocol Q Msg) (n : ℕ) :=
  Fin n → Q

/-- A configuration is *initial* if every process is in `qin`. -/
def IsInitial {Q Msg : Type*} (P : BroadcastProtocol Q Msg) (n : ℕ)
    (C : Config P n) : Prop :=
  ∀ e, C e = P.qin

/-- The broadcast network semantics of a protocol with `n` processes:
configurations, labeled and unlabeled steps, reachability, and finite and
infinite executions, with the defining clause of each. -/
structure NetworkSemantics {Q Msg : Type*} (P : BroadcastProtocol Q Msg)
    (n : ℕ) where
  /-- The labeled step `C →^{e,t} C'`. -/
  labeledStep :
    Config P n → (Q × BroadcastOp Msg × Q) → Fin n → Config P n → Prop
  /-- The unlabeled step `C → C'`. -/
  step : Config P n → Config P n → Prop
  /-- Reachability `→*`. -/
  reachable : Config P n → Config P n → Prop
  /-- Finite executions `C_0 … C_ℓ`. -/
  finiteExec : (ℓ : ℕ) → (Fin (ℓ + 1) → Config P n) → Prop
  /-- Infinite executions `C_0 C_1 …`. -/
  infiniteExec : (ℕ → Config P n) → Prop
  /-- `C →^{e,t} C'` holds iff `t = (q, !!a, q') ∈ T`, process `e` moves from
  `q` to `q'`, and every other process either receives
  (`(C e', ?a, C' e') ∈ T`) or cannot receive `a` (`a ∉ R(C e')`, staying
  put). A broadcast is received by every process able to receive it, and a
  process able to receive it cannot ignore it. -/
  labeled_spec : ∀ C t e C', labeledStep C t e C' ↔
    (t ∈ P.trans ∧ ∃ q q' a, t = (q, .bcast a, q') ∧ C e = q ∧ C' e = q' ∧
      ∀ e', e' ≠ e → ((C e', .recv a, C' e') ∈ P.trans ∨
        (a ∉ P.receivable (C e') ∧ C' e' = C e')))
  /-- `C → C'` iff `C →^{e,t} C'` for some `e` and `t`. -/
  step_spec : ∀ C C', step C C' ↔ ∃ t e, labeledStep C t e C'
  /-- `→*` is the reflexive transitive closure of `→`. -/
  reachable_spec : reachable = Relation.ReflTransGen step
  /-- A finite execution has initial `C_0` and `C_{i-1} → C_i` for `i > 0`. -/
  finite_spec : ∀ ℓ ρ, finiteExec ℓ ρ ↔
    (IsInitial P n (ρ 0) ∧ ∀ i : Fin ℓ, step (ρ i.castSucc) (ρ i.succ))
  /-- An infinite execution has initial `C_0` and `C_{i-1} → C_i` for `i > 0`. -/
  infinite_spec : ∀ ρ, infiniteExec ρ ↔
    (IsInitial P n (ρ 0) ∧ ∀ i, step (ρ i) (ρ (i + 1)))

/-- **Broadcast network semantics.** The network of a protocol `P` over finite
`Q` and `Msg` with `n ≥ 1` processes: `n`-process configurations with initial
state `qin`, the labeled broadcast step (one process broadcasts, every other
process able to receive takes a reception transition, the rest stay put), the
step relation, its reflexive transitive closure, and finite and infinite
executions from initial configurations.

Source: Lucie Guillou, Arnaud Sangnier and Nathalie Sznajder, "Wait-Only
Broadcast Protocols Are Easier to Verify", MFCS 2025, LIPIcs 345,
pp. 53:1--53:17, Definition 2.1 and Section 2.1 (numbering of
arXiv:2506.22144v1). -/
public def_wanted broadcastNetwork (Q Msg : Type*) [Fintype Q] [Fintype Msg]
    (P : BroadcastProtocol Q Msg) (n : ℕ) (hn : 1 ≤ n) : NetworkSemantics P n

end Cslib.BroadcastNetworkWanted
