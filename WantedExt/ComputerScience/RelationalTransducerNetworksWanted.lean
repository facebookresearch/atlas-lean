/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Distributed.AsyncMessagePassing
public import CSLibExt.Foundations.Semantics.LTS.Fairness
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sigma

public section

namespace Cslib.Distributed.RelationalTransducer

open AsyncMessagePassing

/-- A finite collection of relation symbols with positional arities. -/
structure Schema where
  size : ℕ
  arity : Fin size → ℕ

abbrev Fact (S : Schema) (D : Type) := Σ r : Fin S.size, Fin (S.arity r) → D

abbrev Instance (S : Schema) (D : Type) := Finset (Fact S D)

structure Schemas where
  input : Schema
  message : Schema
  memory : Schema
  outputArity : ℕ

inductive SystemRelation
  | Id
  | All
  deriving DecidableEq

structure Network (D : Type) where
  nodes : Finset D
  graph : SimpleGraph ↥nodes
  connected : graph.Connected

abbrev Network.Node {D : Type} (N : Network D) := ↥N.nodes

def Network.digraph {D : Type} (N : Network D) : Digraph N.Node := ⟨N.graph.Adj⟩

/-- Local sub-instances cover the input; they may overlap. -/
def HorizontalPartition {S : Schema} {D : Type} (N : Network D) (I : Instance S D)
    (H : N.Node → Instance S D) : Prop :=
  (∀ v, H v ⊆ I) ∧ ∀ f, f ∈ I ↔ ∃ v, f ∈ H v

structure LocalView (S : Schemas) (D : Type) where
  input : Instance S.input D
  message : Instance S.message D
  memory : Instance S.memory D
  system : SystemRelation → Finset D

/-- Syntax, deterministic evaluation, and the system relations read by a local query. -/
structure QueryLanguage (S : Schemas) (D : Type) where
  Query : ℕ → Type
  eval : {n : ℕ} → Query n → LocalView S D → Finset (Fin n → D)
  reads : {n : ℕ} → Query n → Finset SystemRelation
  eval_congr : ∀ {n : ℕ} (q : Query n) (a b : LocalView S D),
    a.input = b.input → a.message = b.message → a.memory = b.memory →
    (∀ r ∈ reads q, a.system r = b.system r) → eval q a = eval q b

/-- Queries return the next memory relations, sent facts, and newly emitted tuples. -/
structure Transducer {S : Schemas} {D : Type} (L : QueryLanguage S D) where
  memory : (r : Fin S.memory.size) → L.Query (S.memory.arity r)
  send : (r : Fin S.message.size) → L.Query (S.message.arity r)
  output : L.Query S.outputArity

def Transducer.IsOblivious {S : Schemas} {D : Type} {L : QueryLanguage S D}
    (T : Transducer L) : Prop :=
  (∀ r, L.reads (T.memory r) = ∅) ∧ (∀ r, L.reads (T.send r) = ∅) ∧
    L.reads T.output = ∅

structure LocalState (S : Schemas) (D : Type) where
  memory : Instance S.memory D
  output : Finset (Fin S.outputArity → D)

/-- Each query result is tagged with its relation symbol. -/
def queryInstance {S : Schemas} {D : Type} (L : QueryLanguage S D) (R : Schema)
    (queries : (r : Fin R.size) → L.Query (R.arity r)) (view : LocalView S D) :
    Instance R D :=
  Finset.univ.sigma fun r => L.eval (queries r) view

/-- The same local queries are evaluated at every node, with only local input and system data. -/
noncomputable def transition {S : Schemas} {D : Type} [DecidableEq D]
    {L : QueryLanguage S D} (T : Transducer L) (N : Network D)
    (H : N.Node → Instance S.input D) (v : N.Node) (q : LocalState S D)
    (A : Multiset (N.Node × Fact S.message D)) :
    LocalState S D × Multiset (N.Node × Fact S.message D) := by
  classical
  let view : LocalView S D :=
    { input := H v
      message := (A.map Prod.snd).toFinset
      memory := q.memory
      system := fun r => match r with
        | .Id => {v.val}
        | .All => N.nodes }
  let next : LocalState S D :=
    { memory := queryInstance L S.memory T.memory view
      output := q.output ∪ L.eval T.output view }
  let recipients := Finset.univ.filter fun w : N.Node => N.graph.Adj v w
  exact (next, (recipients.product (queryInstance L S.message T.send view)).val)

def configurationOutput {S : Schemas} {D : Type} (N : Network D)
    (C : Config N.Node (LocalState S D) (Fact S.message D)) : Set (Fin S.outputArity → D) :=
  {t | ∃ v, t ∈ (C.state v).output}

def runOutput {S : Schemas} {D : Type} (N : Network D)
    (Cs : Cslib.ωSequence (Config N.Node (LocalState S D) (Fact S.message D))) :
    Set (Fin S.outputArity → D) :=
  {t | ∃ n, t ∈ configurationOutput N (Cs n)}

/-- A fair relational run delivers at most one fact per event. -/
def FairRun {S : Schemas} {D : Type} [DecidableEq D] (N : Network D)
    (π : Protocol N.digraph (LocalState S D) (Fact S.message D))
    (Cs : Cslib.ωSequence (Config N.Node (LocalState S D) (Fact S.message D)))
    (es : Cslib.ωSequence (Event N.Node (Fact S.message D))) : Prop :=
  π.IsAdmissible Cs es ∧ ∀ n, (es n).delivered.card ≤ 1

/-- Protocol semantics and the two querying predicates, specified for one common transducer. -/
structure NetworkSemantics (S : Schemas) (D : Type) [DecidableEq D]
    (L : QueryLanguage S D) (T : Transducer L) where
  protocol : (N : Network D) → (N.Node → Instance S.input D) →
    Protocol N.digraph (LocalState S D) (Fact S.message D)
  initial_iff : ∀ N H v q, q ∈ (protocol N H).init v ↔ q.memory = ∅ ∧ q.output = ∅
  transition_eq : ∀ N H v q A, (protocol N H).trans v q A = transition T N H v q A
  distributedlyComputes : (Instance S.input D → Finset (Fin S.outputArity → D)) → Prop
  distributedlyComputes_iff : ∀ Q, distributedlyComputes Q ↔
    ∀ (N : Network D) (I : Instance S.input D) (H : N.Node → Instance S.input D),
      HorizontalPartition N I H → ∀ Cs es,
        FairRun N (protocol N H) Cs es → runOutput N Cs = (Q I : Set (Fin S.outputArity → D))
  coordinationFree : (Instance S.input D → Finset (Fin S.outputArity → D)) → Prop
  coordinationFree_iff : ∀ Q, coordinationFree Q ↔ distributedlyComputes Q ∧
    ∀ (N : Network D) (I : Instance S.input D),
      ∃ (H : N.Node → Instance S.input D)
        (C₀ : Config N.Node (LocalState S D) (Fact S.message D))
        (es : List (Event N.Node (Fact S.message D)))
        (C : Config N.Node (LocalState S D) (Fact S.message D))
        (Cs : List (Config N.Node (LocalState S D) (Fact S.message D))),
        HorizontalPartition N I H ∧ (protocol N H).IsExecution C₀ es C Cs ∧
          (∀ e ∈ es, e.delivered = 0) ∧
          configurationOutput N C = (Q I : Set (Fin S.outputArity → D))

/-- **Relational transducer networks and coordination-free computability.** Supply the
asynchronous semantics of a common deterministic program in a local query language, for finite
input, message and memory schemas and any output arity, including zero. Networks are finite,
connected, undirected and nonempty (as required by `SimpleGraph.Connected`), with domain-valued
nodes. Local input sub-instances may overlap and cover the input. Each step reads the delivered
fact or no fact, with `Id = {v}` and `All = V`, updates memory, broadcasts facts to neighbors,
and appends output. `Transducer.IsOblivious` means no query reads either system relation.

Fair runs use singleton deliveries or heartbeats, infinitely many heartbeats at every node,
and reliable eventual delivery. Distributed computation requires output equal to the query on
every network, input, horizontal partition and fair run. Coordination freedom additionally
requires, for every network and input, some partition and finite heartbeat-only execution with
complete output; its final buffers need not be empty and it need not terminate.

Ameloot, Neven and Van den Bussche, *Relational Transducers for Declarative Networking*,
J. ACM 60(2), Article 15 (2013), Sections 2, 3 and 5,
https://doi.org/10.1145/2450142.2450151; see also Hellerstein and Alvaro, *Keeping CALM*,
Communications of the ACM 63(9) (2020), https://doi.org/10.1145/3369736. -/
def_wanted relationalTransducerNetworkSemantics (S : Schemas) (D : Type) [DecidableEq D]
    (L : QueryLanguage S D) (T : Transducer L) : NetworkSemantics S D L T

end Cslib.Distributed.RelationalTransducer
