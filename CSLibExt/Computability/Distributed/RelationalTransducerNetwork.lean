/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.AsyncMessagePassing
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sigma

/-!
# Relational transducer networks

The model of distributed database querying of Ameloot, Neven and Van den Bussche. A copy of one
relational transducer runs at every node of a finite connected undirected network, the input
instance is distributed over the nodes, and the nodes exchange facts asynchronously. A transducer
distributedly computes a query when, on every network and every distribution of the input, every
fair run outputs the query's answer, and it is coordination-free when, for a suitable
distribution of the input, the answer can be output with no message received.

## Main definitions

* `TransducerSchema`: input, message and memory relation names with their arities, and an output
  arity; the system relations `Id` and `All` are fixed.
* `Network`, `IsHorizontalPartition`: networks and the distributions of an input instance over
  their nodes.
* `Transducer`, `Transducer.IsLTransducer`, `Transducer.IsOblivious`: abstract relational
  transducers, those whose queries belong to a local query language, and those that do not use
  the system relations.
* `Transducer.protocol`: the asynchronous message-passing protocol of a transducer network on a
  horizontal partition of an input instance.
* `Transducer.IsRun`, `Transducer.IsFairRun`, `Transducer.runOutput`: runs, fair runs and their
  output.
* `Transducer.IsConsistent`, `Transducer.DistributedlyComputes`,
  `Transducer.IsNetworkTopologyIndependent`, `Transducer.IsCoordinationFree`: consistency,
  distributed computation of a query, network-topology independence and coordination-freeness.

## Implementation notes

The transducer network is an asynchronous message-passing system in the sense of
`Cslib.Distributed.AsyncMessagePassing`: its processes are the nodes, with an edge each way
between adjacent nodes, and a run is an infinite execution of the system's protocol whose events
deliver at most one message each, a heartbeat transition delivering none and a delivery transition
one fact. The system records the messages in transit per sender, in the channel from the sender to
the receiver; the message buffer of a node is the sum of its incoming channels, and a transducer
never sees who sent a fact. A fair run is an admissible execution, in which every node takes
infinitely many heartbeat transitions and every message in transit is eventually delivered. The
output of a transition is not part of the state: the output of a run is the union of the outputs of
its transitions.

A fact `R(t)` over relation names with arities is a pair `⟨R, t⟩` of a relation name `R` and a
tuple `t` of data elements of the arity of `R`, and an instance is a finite set of facts. A fact of
the combined schema is an input fact, a fact `Id(a)` or `All(a)` with `a` a data element, a message
fact or a memory fact, as the four schemas are disjoint. A query of a transducer is any map from
finite instances of the combined schema to finite sets of tuples. Ameloot, Neven and Van den
Bussche define queries as partial maps that commute with the permutations of the data elements and
return tuples of elements of the active domain, and a transition then needs every query to be
defined; with total queries every transition is defined, as an asynchronous message-passing
protocol requires. They take schemas to be finite sets of relation names; here only the message
and memory relations need to be finite, so that a transition sends finitely many facts and stores
finitely many. A query to be computed is any map `Q` from finite input instances to sets of output
tuples.

A network is a simple graph, without loops: a node sends the facts it emits to its neighbours, not
to itself.

## References

* [T. Ameloot, F. Neven and J. Van den Bussche, *Relational transducers for declarative
  networking* (Sections 2–5)][ameloot2010transducers]
-/

@[expose] public section

namespace Cslib.Distributed.RelationalTransducer

open AsyncMessagePassing

universe u v

-- The facts over relation names `σ` with arities `ar`: a fact `⟨R, t⟩`, written `R(t)`, pairs a
-- relation name `R` with a tuple `t` of data elements of arity `ar R`.
abbrev FactOver {σ : Type*} (ar : σ → ℕ) (D : Type*) : Type _ := (R : σ) × (Fin (ar R) → D)

/-- **Transducer schema of a relational transducer network.** A transducer schema consists of a set
of input relation names, a set of message relation names and a set of memory relation names, each
relation name with an arity, a natural number, and of an output arity $k$, a natural number. With
the two unary system relations $\mathrm{Id}$ and $\mathrm{All}$, the input, message and memory
relations form four disjoint schemas $\mathcal S_{\mathrm{in}}$,
$\mathcal S_{\mathrm{sys}} = \{\mathrm{Id}, \mathrm{All}\}$, $\mathcal S_{\mathrm{msg}}$ and
$\mathcal S_{\mathrm{mem}}$.

Source: introduced here, for the transducer schemas of [T. Ameloot, F. Neven and J. Van den Bussche,
*Relational transducers for declarative networking* (§2.1, p. 2; §3, p. 3)][ameloot2010transducers],
whose schemas are finite sets of relation names (§2, p. 2) and whose system schema consists of
$\mathrm{Id}$ and $\mathrm{All}$ from §3 on (p. 3). -/
structure TransducerSchema where
  /-- The input relation names. -/
  In : Type u
  /-- The message relation names. -/
  Msg : Type u
  /-- The memory relation names. -/
  Mem : Type u
  /-- The arity of each input relation. -/
  inArity : In → ℕ
  /-- The arity of each message relation. -/
  msgArity : Msg → ℕ
  /-- The arity of each memory relation. -/
  memArity : Mem → ℕ
  /-- The output arity. -/
  outArity : ℕ

-- The two system relation names, `Id` and `All`, both unary.
inductive SysRel
  | id
  | all
  deriving DecidableEq

-- The facts of the combined schema of input, system, message and memory relations: an input
-- fact, a fact `Id(a)` or `All(a)` of a system relation with a data element `a`, a message fact or
-- a memory fact.
abbrev CombinedFact (S : TransducerSchema.{u}) (D : Type v) : Type (max u v) :=
  FactOver S.inArity D ⊕ (SysRel × D) ⊕ FactOver S.msgArity D ⊕ FactOver S.memArity D

-- Built in steps, as the instance problem for the whole sum exceeds the default size limit.
instance {S : TransducerSchema.{u}} {D : Type v} [DecidableEq D] [DecidableEq S.In]
    [DecidableEq S.Msg] [DecidableEq S.Mem] : DecidableEq (CombinedFact S D) :=
  letI : DecidableEq (FactOver S.msgArity D ⊕ FactOver S.memArity D) := inferInstance
  letI : DecidableEq ((SysRel × D) ⊕ FactOver S.msgArity D ⊕ FactOver S.memArity D) :=
    inferInstance
  inferInstanceAs (DecidableEq (FactOver S.inArity D ⊕ _))

variable {S : TransducerSchema.{u}} {D : Type v}

/-- **Abstract relational transducer.** Over a transducer schema with input, message and memory
relations and output arity $k$, an abstract relational transducer $\Pi$ consists of queries over the
combined schema of the input relations, the unary system relations $\mathrm{Id}$ and $\mathrm{All}$,
the message relations and the memory relations: a send query $Q^R_{\mathrm{snd}}$ for each message
relation $R$, an insertion query $Q^R_{\mathrm{ins}}$ and a deletion query $Q^R_{\mathrm{del}}$ for
each memory relation $R$, and an output query $Q_{\mathrm{out}}$. Each query maps every finite
instance of the combined schema, a finite set of facts $R(a_1, \dots, a_n)$ with $R$ a relation of
arity $n$ and $a_1, \dots, a_n$ data elements, to a finite set of tuples of data elements: tuples of
the arity of $R$ for $Q^R_{\mathrm{snd}}$, $Q^R_{\mathrm{ins}}$ and $Q^R_{\mathrm{del}}$, and
$k$-tuples for $Q_{\mathrm{out}}$.

Source: introduced here, for the abstract relational transducers of [T. Ameloot, F. Neven and J. Van
den Bussche, *Relational transducers for declarative networking* (§2.1,
pp. 2–3)][ameloot2010transducers], whose queries are defined there as partial maps that commute with
the permutations of the data elements and return tuples of elements of the instance's active domain
(§2, p. 2), a transition requiring every query to be defined (p. 3). -/
structure Transducer (S : TransducerSchema.{u}) (D : Type v) where
  /-- The send query of each message relation. -/
  snd : (R : S.Msg) → Finset (CombinedFact S D) → Finset (Fin (S.msgArity R) → D)
  /-- The insertion query of each memory relation. -/
  ins : (R : S.Mem) → Finset (CombinedFact S D) → Finset (Fin (S.memArity R) → D)
  /-- The deletion query of each memory relation. -/
  del : (R : S.Mem) → Finset (CombinedFact S D) → Finset (Fin (S.memArity R) → D)
  /-- The output query. -/
  out : Finset (CombinedFact S D) → Finset (Fin S.outArity → D)

namespace Transducer

/-- **Relational transducer over a local query language.** Over a transducer schema with input,
message and memory relations and output arity $k$, let a local query language $\mathcal L$ be given
by the queries it expresses: for each natural number $n$, a set $\mathcal L(n)$ of maps from the
finite instances of the combined schema of the input relations, the unary system relations
$\mathrm{Id}$ and $\mathrm{All}$, the message relations and the memory relations to finite sets of
$n$-tuples of data elements. An abstract relational transducer $\Pi$ is an $\mathcal L$-transducer
if its send query $Q^R_{\mathrm{snd}}$ and its insertion and deletion queries $Q^R_{\mathrm{ins}}$
and $Q^R_{\mathrm{del}}$ belong to $\mathcal L(n)$ for $n$ the arity of the relation $R$, and its
output query $Q_{\mathrm{out}}$ belongs to $\mathcal L(k)$.

Source: introduced here, for the $\mathcal L$-transducers of [T. Ameloot, F. Neven and J. Van den
Bussche, *Relational transducers for declarative networking* (§2.1, p. 3)][ameloot2010transducers],
whose queries are defined there as expressed in the query language $\mathcal L$. -/
def IsLTransducer (L : (n : ℕ) → Set (Finset (CombinedFact S D) → Finset (Fin n → D)))
    (T : Transducer S D) : Prop :=
  (∀ R, T.snd R ∈ L (S.msgArity R)) ∧ (∀ R, T.ins R ∈ L (S.memArity R)) ∧
    (∀ R, T.del R ∈ L (S.memArity R)) ∧ T.out ∈ L S.outArity

-- Whether a fact of the combined schema is a fact of a system relation.
def isSys : CombinedFact S D → Bool
  | Sum.inr (Sum.inl _) => true
  | _ => false

-- An instance of the combined schema without its facts over the system relations.
def dropSystem (J : Finset (CombinedFact S D)) : Finset (CombinedFact S D) :=
  J.filter fun f => isSys f = false

@[simp]
theorem isSys_input (f : FactOver S.inArity D) : isSys (Sum.inl f : CombinedFact S D) = false :=
  rfl

@[simp]
theorem isSys_sys (f : SysRel × D) : isSys (Sum.inr (Sum.inl f) : CombinedFact S D) = true :=
  rfl

@[simp]
theorem isSys_msg (f : FactOver S.msgArity D) :
    isSys (Sum.inr (Sum.inr (Sum.inl f)) : CombinedFact S D) = false :=
  rfl

@[simp]
theorem isSys_memory (f : FactOver S.memArity D) :
    isSys (Sum.inr (Sum.inr (Sum.inr f)) : CombinedFact S D) = false :=
  rfl

@[simp]
theorem mem_dropSystem {J : Finset (CombinedFact S D)} {f : CombinedFact S D} :
    f ∈ dropSystem J ↔ f ∈ J ∧ isSys f = false :=
  Finset.mem_filter

/-- **Oblivious relational transducer.** An abstract relational transducer, with send queries
$Q^R_{\mathrm{snd}}$, insertion and deletion queries $Q^R_{\mathrm{ins}}$ and $Q^R_{\mathrm{del}}$
and output query $Q_{\mathrm{out}}$ over the combined schema of the input relations, the unary
system relations $\mathrm{Id}$ and $\mathrm{All}$, the message relations and the memory relations,
is oblivious if it does not use $\mathrm{Id}$ and $\mathrm{All}$: each of its queries gives the same
result on every finite instance $J$ of the combined schema as on the instance obtained from $J$ by
removing its facts over $\mathrm{Id}$ and $\mathrm{All}$.

Source: introduced here, for the oblivious transducers of [T. Ameloot, F. Neven and J. Van den
Bussche, *Relational transducers for declarative networking* (§4, p. 5)][ameloot2010transducers],
which are defined there for queries that may be partial, commute with the permutations of the data
elements and return tuples of elements of the active domain. -/
def IsOblivious (T : Transducer S D) : Prop :=
  ∀ J, (∀ R, T.snd R J = T.snd R (dropSystem J)) ∧ (∀ R, T.ins R J = T.ins R (dropSystem J)) ∧
    (∀ R, T.del R J = T.del R (dropSystem J)) ∧ T.out J = T.out (dropSystem J)

end Transducer

/-- **Network of a relational transducer network.** A network is a finite, connected, undirected
graph whose nodes are data elements: a finite set $V$ of data elements, its nodes, together with a
simple graph on $V$, undirected and without loops, that is connected, so that $V$ is nonempty and
any two nodes are joined by a path.

Source: introduced here, for the networks of [T. Ameloot, F. Neven and J. Van den Bussche,
*Relational transducers for declarative networking* (§3, p. 3)][ameloot2010transducers], which are
defined there with nodes from an infinite universe of data elements. -/
structure Network (D : Type v) where
  /-- The nodes. -/
  nodes : Finset D
  /-- The undirected edges between nodes. -/
  graph : SimpleGraph nodes
  /-- The graph is connected. -/
  connected : graph.Connected

-- The directed graph on the nodes of a network, with an edge each way between adjacent nodes.
def Network.digraph (N : Network D) : Digraph N.nodes :=
  ⟨N.graph.Adj⟩

/-- **Horizontal partition of an input instance.** For a network with node set $V$ and a finite set
$I$ of facts, the input instance, a horizontal partition of $I$ on the network assigns to each node
$v \in V$ a set $H(v) \subseteq I$ of facts such that $\bigcup_{v \in V} H(v) = I$. The sets $H(v)$
may overlap, and some may be empty.

Source: introduced here, for the horizontal partitions of [T. Ameloot, F. Neven and J. Van den
Bussche, *Relational transducers for declarative networking* (§4, p. 4)][ameloot2010transducers],
which are defined there for instances of the finite input schema. -/
def IsHorizontalPartition {σ : Type*} {ar : σ → ℕ} (N : Network D) (I : Finset (FactOver ar D))
    (H : N.nodes → Finset (FactOver ar D)) : Prop :=
  (∀ v, H v ⊆ I) ∧ ∀ f ∈ I, ∃ v, f ∈ H v

-- The local state of a transducer at a node: its input facts and its memory facts. Its system facts
-- are given by the node and the network.
@[ext]
structure LocalState (S : TransducerSchema.{u}) (D : Type v) where
  /-- The input facts. -/
  input : Finset (FactOver S.inArity D)
  /-- The memory facts. -/
  memory : Finset (FactOver S.memArity D)

namespace Transducer

variable [DecidableEq D] [DecidableEq S.In] [DecidableEq S.Msg] [DecidableEq S.Mem]

-- The instance of the combined schema that the node `v` of a network with node set `V` sees in the
-- local state `q` after receiving the facts `rcv`: its input facts, the fact `Id(v)`, the facts
-- `All(u)` for the nodes `u ∈ V`, the facts received and its memory facts.
def localInstance (V : Finset D) (v : D) (q : LocalState S D)
    (rcv : Finset (FactOver S.msgArity D)) : Finset (CombinedFact S D) :=
  q.input.image Sum.inl ∪
    (insert (SysRel.id, v) (V.image fun u => (SysRel.all, u))).image (Sum.inr ∘ Sum.inl) ∪
    rcv.image (Sum.inr ∘ Sum.inr ∘ Sum.inl) ∪ q.memory.image (Sum.inr ∘ Sum.inr ∘ Sum.inr)

-- The memory after a transition with the facts `ins` to insert and `del` to delete: conflicting
-- insertions and deletions are ignored.
def updateMemory (ins del mem : Finset (FactOver S.memArity D)) : Finset (FactOver S.memArity D) :=
  (ins \ del) ∪ (ins ∩ del ∩ mem) ∪ (mem \ (ins ∪ del))

-- The input facts that a node sees are its own input facts.
@[simp]
theorem mem_localInstance_input {V : Finset D} {v : D} {q : LocalState S D}
    {rcv : Finset (FactOver S.msgArity D)} {f : FactOver S.inArity D} :
    (Sum.inl f : CombinedFact S D) ∈ localInstance V v q rcv ↔ f ∈ q.input := by
  simp [localInstance]

-- The fact `Id(a)` holds at the node `v` exactly when `a = v`.
@[simp]
theorem mem_localInstance_id {V : Finset D} {v : D} {q : LocalState S D}
    {rcv : Finset (FactOver S.msgArity D)} {a : D} :
    (Sum.inr (Sum.inl (SysRel.id, a)) : CombinedFact S D) ∈ localInstance V v q rcv ↔ a = v := by
  simp [localInstance]

-- The fact `All(a)` holds at every node exactly when `a` is a node.
@[simp]
theorem mem_localInstance_all {V : Finset D} {v : D} {q : LocalState S D}
    {rcv : Finset (FactOver S.msgArity D)} {a : D} :
    (Sum.inr (Sum.inl (SysRel.all, a)) : CombinedFact S D) ∈ localInstance V v q rcv ↔ a ∈ V := by
  simp [localInstance]

-- The message facts that a node sees are the facts it receives.
@[simp]
theorem mem_localInstance_msg {V : Finset D} {v : D} {q : LocalState S D}
    {rcv : Finset (FactOver S.msgArity D)} {f : FactOver S.msgArity D} :
    (Sum.inr (Sum.inr (Sum.inl f)) : CombinedFact S D) ∈ localInstance V v q rcv ↔ f ∈ rcv := by
  simp [localInstance]

-- The memory facts that a node sees are its own memory facts.
@[simp]
theorem mem_localInstance_memory {V : Finset D} {v : D} {q : LocalState S D}
    {rcv : Finset (FactOver S.msgArity D)} {f : FactOver S.memArity D} :
    (Sum.inr (Sum.inr (Sum.inr f)) : CombinedFact S D) ∈ localInstance V v q rcv ↔
      f ∈ q.memory := by
  simp [localInstance]

variable [Fintype S.Msg] [Fintype S.Mem]

-- The local transition of `T` at the node `v` of a network with node set `V`, in the local state
-- `q`, receiving the facts `rcv`: the new local state, the facts to send to every neighbour and
-- the output tuples.
def localStep (T : Transducer S D) (V : Finset D) (v : D) (q : LocalState S D)
    (rcv : Finset (FactOver S.msgArity D)) :
    LocalState S D × Finset (FactOver S.msgArity D) × Finset (Fin S.outArity → D) :=
  let J := localInstance V v q rcv
  (⟨q.input, updateMemory (Finset.univ.sigma fun R => T.ins R J)
      (Finset.univ.sigma fun R => T.del R J) q.memory⟩,
    Finset.univ.sigma fun R => T.snd R J, T.out J)

open Classical in
/-- **Asynchronous message-passing protocol of a relational transducer network.** Let $\Pi$ be an
abstract relational transducer, with send queries $Q^R_{\mathrm{snd}}$ for the message relations
$R$, insertion and deletion queries $Q^R_{\mathrm{ins}}$ and $Q^R_{\mathrm{del}}$ for the memory
relations $R$ and output query $Q_{\mathrm{out}}$, over a transducer schema whose sets of message
and memory relations are finite. Let $N$ be a network, with node set $V$, and $H$ a map from the
nodes to finite sets of input facts. The protocol of $(N, \Pi)$ on $H$ is the asynchronous
message-passing protocol whose processes are the nodes, with a channel each way between adjacent
nodes, whose messages are the facts over the message relations, and whose process states consist of
a finite set of input facts and a finite set of memory facts. The initial state of a node $v$ holds
the input facts $H(v)$ and no memory fact. When the node $v$, in a state with input facts $I_v$ and
memory facts $M$, receives a finite multiset of messages, let $J$ be the instance of the combined
schema made of $I_v$, the fact $\mathrm{Id}(v)$, the facts $\mathrm{All}(u)$ for the nodes
$u \in V$, the facts received and the facts of $M$. The node keeps $I_v$, replaces $M$ by
$(A \setminus B) \cup (A \cap B \cap M) \cup (M \setminus (A \cup B))$, where $A$ and $B$ are the
sets of the facts $R(t)$ with $R$ a memory relation and $t$ in $Q^R_{\mathrm{ins}}(J)$, respectively
in $Q^R_{\mathrm{del}}(J)$, and sends to each of its neighbours one copy of each fact $R(t)$ with
$R$ a message relation and $t \in Q^R_{\mathrm{snd}}(J)$. The tuples of $Q_{\mathrm{out}}(J)$ are
the output of the transition; they are not part of the state.

Source: introduced here, for the semantics of the transducer networks of [T. Ameloot, F. Neven and
J. Van den Bussche, *Relational transducers for declarative networking* (§2.1, p. 3; §3, pp. 3–4;
§4, p. 4)][ameloot2010transducers], where a configuration gives each node its state and a single
multiset of the facts sent to it, and where the queries may be partial. -/
noncomputable def protocol (T : Transducer S D) (N : Network D)
    (H : N.nodes → Finset (FactOver S.inArity D)) :
    Protocol N.digraph (LocalState S D) (FactOver S.msgArity D) where
  init v := {⟨H v, ∅⟩}
  trans v q A :=
    ((localStep T N.nodes v q (A.map Prod.snd).toFinset).1,
      (Finset.univ.filter (N.graph.Adj v) ×ˢ
        (localStep T N.nodes v q (A.map Prod.snd).toFinset).2.1).val)
  adj_of_mem_trans v q A x hx := by
    have hx' := Finset.mem_product.mp (Finset.mem_def.mpr hx)
    exact (Finset.mem_filter.mp hx'.1).2

/-- **Run of a relational transducer network.** Let $\Pi$ be an abstract relational transducer over
a transducer schema whose sets of message and memory relations are finite, $N$ a network and $H$ a
map from the nodes of $N$ to finite sets of input facts. A run of $(N, \Pi)$ on $H$ is an infinite
execution of the protocol of $(N, \Pi)$ on $H$, from its initial configuration, in which every event
delivers at most one message: a sequence of configurations $C_0, C_1, \dots$, each giving every node
a local state and every ordered pair of adjacent nodes a channel, the multiset of the facts sent
from the first to the second and not yet received, and a sequence of events $e_0, e_1, \dots$, each
of one node, such that in $C_0$ every node $v$ holds the input facts $H(v)$ and no memory fact and
every channel is empty, and each $C_{n+1}$ results from $C_n$ by the event $e_n$ of a node $v$:
either a heartbeat transition, in which $v$ receives no fact, or a delivery transition, in which $v$
receives one fact taken from one of its incoming channels. The node $v$ then updates its local state
and adds the facts it sends to the channels to its neighbours, as the protocol of $(N, \Pi)$ on $H$
prescribes, and the facts in transit may be delayed and reordered without loss or duplication.

Source: introduced here, for the runs on a horizontal partition of [T. Ameloot, F. Neven and J. Van
den Bussche, *Relational transducers for declarative networking* (§3, p. 4; §4,
p. 5)][ameloot2010transducers], where a configuration gives each node a single multiset of the facts
sent to it, and where the queries may be partial. -/
def IsRun (T : Transducer S D) (N : Network D) (H : N.nodes → Finset (FactOver S.inArity D))
    (Cs : ωSequence (Config N.nodes (LocalState S D) (FactOver S.msgArity D)))
    (φs : ωSequence (Event N.nodes (FactOver S.msgArity D))) : Prop :=
  (T.protocol N H).IsInfiniteExecution Cs φs ∧ ∀ n, Multiset.card (φs n).delivered ≤ 1

/-- **Fair run of a relational transducer network.** Let $\Pi$ be an abstract relational transducer
over a transducer schema whose sets of message and memory relations are finite, $N$ a network and
$H$ a map from the nodes of $N$ to finite sets of input facts. A fair run of $(N, \Pi)$ on $H$ is a
run of $(N, \Pi)$ on $H$, an infinite execution of the protocol of $(N, \Pi)$ on $H$ from its
initial configuration in which each event is a heartbeat transition of a node, receiving no fact, or
a delivery transition, receiving one fact from one of its incoming channels, such that every node
takes infinitely many heartbeat transitions and every fact sent is eventually received: whenever a
fact is in the channel from a node $u$ to a node $v$ in a configuration of the run, a later event of
$v$ receives that fact from $u$.

Source: introduced here, for the fair runs of [T. Ameloot, F. Neven and J. Van den Bussche,
*Relational transducers for declarative networking* (§4, p. 5)][ameloot2010transducers], where a
configuration gives each node a single multiset of the facts sent to it, every fact in which a fair
run eventually delivers, and where the queries may be partial. -/
def IsFairRun (T : Transducer S D) (N : Network D) (H : N.nodes → Finset (FactOver S.inArity D))
    (Cs : ωSequence (Config N.nodes (LocalState S D) (FactOver S.msgArity D)))
    (φs : ωSequence (Event N.nodes (FactOver S.msgArity D))) : Prop :=
  (T.protocol N H).IsAdmissible Cs φs ∧ ∀ n, Multiset.card (φs n).delivered ≤ 1

-- The output of the transition at step `n` of the sequences `Cs` of configurations and `φs` of
-- events: the output query applied to what the active node sees.
def stepOutput (T : Transducer S D) (N : Network D)
    (Cs : ωSequence (Config N.nodes (LocalState S D) (FactOver S.msgArity D)))
    (φs : ωSequence (Event N.nodes (FactOver S.msgArity D))) (n : ℕ) :
    Finset (Fin S.outArity → D) :=
  (localStep T N.nodes (φs n).proc ((Cs n).state (φs n).proc)
    ((φs n).delivered.map Prod.snd).toFinset).2.2

/-- **Output of a run of a relational transducer network.** Let $\Pi$ be an abstract relational
transducer with output query $Q_{\mathrm{out}}$ over a transducer schema whose sets of message and
memory relations are finite, and $N$ a network with node set $V$. For sequences of configurations
$C_0, C_1, \dots$ and of events $e_0, e_1, \dots$ of the protocol of $(N, \Pi)$, such as a run, the
output is the union over all steps $n$ of the output of the transition at step $n$: the set
$Q_{\mathrm{out}}(J_n)$, where $J_n$ is the instance made of the input facts and the memory facts of
the node $v$ of $e_n$ in $C_n$, the fact $\mathrm{Id}(v)$, the facts $\mathrm{All}(u)$ for the nodes
$u \in V$ and the facts that $e_n$ delivers. Output tuples are never retracted.

Source: introduced here, for the output of a run of [T. Ameloot, F. Neven and J. Van den Bussche,
*Relational transducers for declarative networking* (§3, p. 4)][ameloot2010transducers], which is
defined there for runs. -/
def runOutput (T : Transducer S D) (N : Network D)
    (Cs : ωSequence (Config N.nodes (LocalState S D) (FactOver S.msgArity D)))
    (φs : ωSequence (Event N.nodes (FactOver S.msgArity D))) : Set (Fin S.outArity → D) :=
  ⋃ n, (T.stepOutput N Cs φs n : Set (Fin S.outArity → D))

/-- **Consistent relational transducer network.** Let $\Pi$ be an abstract relational transducer
over a transducer schema whose sets of message and memory relations are finite, and $N$ a network.
The transducer network $(N, \Pi)$ is consistent if, for every finite set $I$ of input facts, all
fair runs on all horizontal partitions of $I$ on $N$ have the same output. A horizontal partition
assigns each node a subset of $I$, the subsets covering $I$; a fair run is a run, an execution in
which each step is a heartbeat transition of a node, receiving no fact, or a delivery transition,
receiving one fact sent to it, in which every node takes infinitely many heartbeat transitions and
every fact sent is eventually received; its output is the union of the outputs $Q_{\mathrm{out}}(J)$
of its transitions, for the instance $J$ that the active node sees.

Source: introduced here, for the consistent transducer networks of [T. Ameloot, F. Neven and J. Van
den Bussche, *Relational transducers for declarative networking* (§4,
p. 5)][ameloot2010transducers], where the queries may be partial. -/
def IsConsistent (T : Transducer S D) (N : Network D) : Prop :=
  ∀ (I : Finset (FactOver S.inArity D)) (H H' : N.nodes → Finset (FactOver S.inArity D))
    (Cs Cs' : ωSequence (Config N.nodes (LocalState S D) (FactOver S.msgArity D)))
    (φs φs' : ωSequence (Event N.nodes (FactOver S.msgArity D))),
    IsHorizontalPartition N I H → IsHorizontalPartition N I H' →
      T.IsFairRun N H Cs φs → T.IsFairRun N H' Cs' φs' →
        T.runOutput N Cs φs = T.runOutput N Cs' φs'

/-- **Distributed computation of a query by a relational transducer.** Let $\Pi$ be an abstract
relational transducer over a transducer schema whose sets of message and memory relations are
finite, with output arity $k$, and $Q$ a map from finite sets of input facts to sets of $k$-tuples
of data elements. The transducer $\Pi$ distributedly computes $Q$ if, for every network $N$, every
finite set $I$ of input facts, every horizontal partition $H$ of $I$ on $N$ and every fair run of
$(N, \Pi)$ on $H$, the output of the run is $Q(I)$. Here a network is a finite connected undirected
graph on data elements; a horizontal partition assigns each node a subset of $I$, the subsets
covering $I$; a fair run is a run, an execution in which each step is a heartbeat transition of a
node, receiving no fact, or a delivery transition, receiving one fact sent to it, in which every
node takes infinitely many heartbeat transitions and every fact sent is eventually received; and its
output is the union of the outputs $Q_{\mathrm{out}}(J)$ of its transitions, for the instance $J$
that the active node sees. Such a transducer is consistent on every network, and its output does not
depend on the network.

Source: introduced here, for the queries distributedly computed by a network-topology independent
transducer in [T. Ameloot, F. Neven and J. Van den Bussche, *Relational transducers for declarative
networking* (§4, p. 5)][ameloot2010transducers], where the queries may be partial and the condition
is asked only for the input instances on which the query is defined. -/
def DistributedlyComputes (T : Transducer S D)
    (Q : Finset (FactOver S.inArity D) → Set (Fin S.outArity → D)) : Prop :=
  ∀ (N : Network D) (I : Finset (FactOver S.inArity D))
    (H : N.nodes → Finset (FactOver S.inArity D))
    (Cs : ωSequence (Config N.nodes (LocalState S D) (FactOver S.msgArity D)))
    (φs : ωSequence (Event N.nodes (FactOver S.msgArity D))),
    IsHorizontalPartition N I H → T.IsFairRun N H Cs φs → T.runOutput N Cs φs = Q I

/-- **Network-topology independent relational transducer.** An abstract relational transducer $\Pi$
over a transducer schema whose sets of message and memory relations are finite, with output arity
$k$, is network-topology independent if it distributedly computes some map $Q$ from finite sets of
input facts to sets of $k$-tuples of data elements: for every network $N$, every finite set $I$ of
input facts, every horizontal partition of $I$ on $N$ and every fair run of $(N, \Pi)$ on it, the
output of the run is $Q(I)$. Here a network is a finite connected undirected graph on data elements;
a horizontal partition assigns each node a subset of $I$, the subsets covering $I$; a fair run is a
run, an execution in which each step is a heartbeat transition of a node, receiving no fact, or a
delivery transition, receiving one fact sent to it, in which every node takes infinitely many
heartbeat transitions and every fact sent is eventually received; and its output is the union of the
outputs $Q_{\mathrm{out}}(J)$ of its transitions, for the instance $J$ that the active node sees.

Source: introduced here, for the network-topology independent transducers of [T. Ameloot, F. Neven
and J. Van den Bussche, *Relational transducers for declarative networking* (§4,
p. 5)][ameloot2010transducers], defined there as transducers that are consistent on every network
and compute the same query on every network, where the queries may be partial. -/
def IsNetworkTopologyIndependent (T : Transducer S D) : Prop :=
  ∃ Q, T.DistributedlyComputes Q

/-- **Coordination-free relational transducer.** Let $\Pi$ be an abstract relational transducer over
a transducer schema whose sets of message and memory relations are finite, with output arity $k$.
The transducer $\Pi$ is coordination-free if it distributedly computes some map $Q$ from finite sets
of input facts to sets of $k$-tuples of data elements and, for every network $N$ and every finite
set $I$ of input facts, there are a horizontal partition $H$ of $I$ on $N$, a run of $(N, \Pi)$ on
$H$ and a step $m$ such that the transitions at steps $0, \dots, m$ are heartbeat transitions, which
receive no fact, and the outputs of these transitions already make up the output of the run, which
is $Q(I)$: the output of the run is a union of outputs reached at step $m$ without any message
received. Here a network is a finite connected undirected graph on data elements; a horizontal
partition assigns each node a subset of $I$, the subsets covering $I$; a run is an execution in
which each step is a heartbeat transition or a delivery transition, receiving one fact sent to the
active node; the output of a transition is $Q_{\mathrm{out}}(J)$, for the output query
$Q_{\mathrm{out}}$ and the instance $J$ that the active node sees, and the output of a run is the
union of the outputs of its transitions; and distributedly computing $Q$ means that every fair run,
in which every node takes infinitely many heartbeat transitions and every fact sent is eventually
received, on every horizontal partition of every finite set $I$ of input facts on every network,
outputs $Q(I)$.

Source: introduced here, for the coordination-free transducers of [T. Ameloot, F. Neven and J. Van
den Bussche, *Relational transducers for declarative networking* (§5,
p. 7)][ameloot2010transducers], which are defined there for network-topology independent
transducers, possibly with partial queries, by a run in which a quiescence point, a step after which
no new output tuple appears (§3, p. 4), is reached by heartbeat transitions alone, with no condition
stated there on the output of that run. -/
def IsCoordinationFree (T : Transducer S D) : Prop :=
  ∃ Q, T.DistributedlyComputes Q ∧
    ∀ (N : Network D) (I : Finset (FactOver S.inArity D)),
      ∃ (H : N.nodes → Finset (FactOver S.inArity D))
        (Cs : ωSequence (Config N.nodes (LocalState S D) (FactOver S.msgArity D)))
        (φs : ωSequence (Event N.nodes (FactOver S.msgArity D))) (m : ℕ),
        IsHorizontalPartition N I H ∧ T.IsRun N H Cs φs ∧ (∀ n ≤ m, (φs n).delivered = 0) ∧
          T.runOutput N Cs φs = (⋃ n, ⋃ (_ : n ≤ m), (T.stepOutput N Cs φs n : Set _)) ∧
          T.runOutput N Cs φs = Q I

end Transducer

end Cslib.Distributed.RelationalTransducer
