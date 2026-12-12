/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.JoinSets

/-!
# Dominance and static single assignment form

This module gives a block-level model of static single assignment (SSA) programs. Definitions
are occurrences, so the SSA condition really says that every static variable has exactly one
definition occurrence. A φ-definition records one source variable for every possible predecessor;
only sources on incoming control-flow edges are uses. `ParallelPhiStep` reads every source from the
same pre-state, so all φ-functions at a block execute simultaneously.

Ordinary uses occur in blocks, while a φ-source is used on its incoming edge and is therefore
located at that edge's predecessor. This convention makes strictness equivalent to the usual
dominance property. Pruned and minimal SSA are expressed using transitive φ-users and the join-set
characterization of necessary φ-functions, respectively.

## References

* Fabrice Rastello and Florent Bouchez Tichadou (eds.), *SSA-based Compiler Design*, Springer,
  2022; public draft of 8 June 2018, Sections 1.2 and 2.3.
* Matthias Braun, Sebastian Buchwald, Sebastian Hack, Roland Leißa, Christoph Mallon, and
  Andreas Zwinkau, "Simple and Efficient Construction of Static Single Assignment Form",
  CC 2013, Section 4, Definitions 1 and 2.
* Ron Cytron, Jeanne Ferrante, Barry K. Rosen, Mark N. Wegman, and F. Kenneth Zadeck,
  "Efficiently Computing Static Single Assignment Form and the Control Dependence Graph",
  ACM TOPLAS 13(4), 1991.
-/

@[expose] public section

namespace Cslib.StaticAnalysis.SSA

universe u v w x

/-- The kind of one static definition. An ordinary definition has no incoming operands. A
φ-definition chooses `source predecessor` when control arrives along the edge from `predecessor`.
Values of `source` away from actual predecessors are ignored. -/
inductive DefinitionKind (Block : Type u) (Variable : Type v) where
  | ordinary
  | phi (source : Block → Variable)

/-- One definition occurrence's target variable and kind. Its block is supplied by the program's
list in which the occurrence appears. -/
structure DefinitionData (Block : Type u) (Variable : Type v) where
  target : Variable
  kind : DefinitionKind Block Variable

/-- A block-level control-flow graph with static definitions and ordinary (non-φ) uses.
`sourceName` forgets an SSA version, so the assignments relevant to a φ-function can be collected
by their original program variable. Every block is reachable from `entry`. -/
structure Program (Block : Type u) (Name : Type v) (Variable : Type w) where
  graph : Digraph Block
  entry : Block
  reachable : ∀ block, Relation.ReflTransGen graph.Adj entry block
  sourceName : Variable → Name
  definitions : Block → List (DefinitionData Block Variable)
  uses : Block → List Variable

namespace Program

variable {Block : Type u} {Name : Type v} {Variable : Type w}

/-- A static definition occurrence, identified by its block and its position in that block. -/
abbrev Definition (P : Program Block Name Variable) :=
  Σ block, Fin (P.definitions block).length

/-- An ordinary, non-φ use occurrence, identified by its block and its position in that block. -/
abbrev Use (P : Program Block Name Variable) := Σ block, Fin (P.uses block).length

namespace Definition

variable {P : Program Block Name Variable}

/-- The block containing a definition occurrence. -/
def block (d : P.Definition) : Block := d.1

/-- The data stored at a definition occurrence. -/
def data (d : P.Definition) : DefinitionData Block Variable :=
  (P.definitions d.1).get d.2

/-- The static variable defined by an occurrence. -/
def staticVar (d : P.Definition) : Variable := d.data.target

/-- Whether a definition occurrence is a φ-function. -/
def IsPhi (d : P.Definition) : Prop :=
  ∃ source, d.data.kind = DefinitionKind.phi source

end Definition

namespace Use

variable {P : Program Block Name Variable}

/-- The block containing an ordinary use occurrence. -/
def block (use : P.Use) : Block := use.1

/-- The static variable read by an ordinary use occurrence. -/
def staticVar (use : P.Use) : Variable := (P.uses use.1).get use.2

end Use

/-- **Dominance.** `P.Dominates first second` says that every finite control-flow path from the
entry to `second` contains `first`. -/
def Dominates (P : Program Block Name Variable) (first second : Block) : Prop :=
  ∀ path : List Block, path.IsChainFromTo P.graph.Adj P.entry second → first ∈ path

/-- **Strict dominance.** `first` strictly dominates `second` when it dominates it and the two
blocks are different. -/
def StrictlyDominates (P : Program Block Name Variable) (first second : Block) : Prop :=
  P.Dominates first second ∧ first ≠ second

/-- **Immediate dominance.** `first` immediately dominates `second` when it strictly dominates
`second` and every other strict dominator of `second` dominates `first`. -/
def ImmediatelyDominates (P : Program Block Name Variable) (first second : Block) : Prop :=
  P.StrictlyDominates first second ∧
    ∀ other, P.StrictlyDominates other second → P.Dominates other first

/-- **Parallel φ-function execution.** Along the edge `predecessor → block`, every φ-target in
`block` receives its selected source's value from the same state `before`; variables not targeted
by a φ-function keep their old value. Thus a target of one φ-function may safely be the source of
another without making the functions execute sequentially. -/
def ParallelPhiStep (P : Program Block Name Variable) {Value : Type x}
    (block predecessor : Block) (before after : Variable → Value) : Prop :=
  P.graph.Adj predecessor block ∧
    (∀ (d : P.Definition) (source : Block → Variable), d.block = block →
      d.data.kind = DefinitionKind.phi source →
        after d.staticVar = before (source predecessor)) ∧
    (∀ staticVar, (¬∃ (d : P.Definition) (source : Block → Variable),
      d.block = block ∧ d.data.kind = DefinitionKind.phi source ∧ d.staticVar = staticVar) →
      after staticVar = before staticVar)

/-- **Static single assignment form.** A program is in SSA form exactly when the map from static
definition occurrences to static variables is bijective: every static variable has one and only
one definition occurrence. -/
def IsSSA (P : Program Block Name Variable) : Prop :=
  Function.Bijective (fun d : P.Definition => d.staticVar)

/-- The block of some definition of `staticVar` occurs on `path`. -/
def DefinedOnPath (P : Program Block Name Variable) (staticVar : Variable)
    (path : List Block) : Prop :=
  ∃ d : P.Definition, d.staticVar = staticVar ∧ d.block ∈ path

/-- **Strict SSA.** Every ordinary use has a definition before it on every path from the entry to
its block. A φ-source is used on its incoming edge, so its definition must occur on every path to
the corresponding predecessor. -/
def Strict (P : Program Block Name Variable) : Prop :=
  (∀ (use : P.Use) (path : List Block),
    path.IsChainFromTo P.graph.Adj P.entry use.block →
      P.DefinedOnPath use.staticVar path) ∧
  (∀ (phi : P.Definition) (source : Block → Variable),
    phi.data.kind = DefinitionKind.phi source →
      ∀ predecessor, P.graph.Adj predecessor phi.block → ∀ path : List Block,
        path.IsChainFromTo P.graph.Adj P.entry predecessor →
          P.DefinedOnPath (source predecessor) path)

/-- **The dominance property of SSA.** The unique definition of every ordinary use dominates the
use's block. The unique definition of a φ-source dominates the predecessor on whose incoming edge
the source is used. -/
def DominanceProperty (P : Program Block Name Variable) : Prop :=
  (∀ (definition : P.Definition) (use : P.Use),
    definition.staticVar = use.staticVar →
      P.Dominates definition.block use.block) ∧
  (∀ (definition phi : P.Definition) (source : Block → Variable),
    phi.data.kind = DefinitionKind.phi source →
      ∀ predecessor, P.graph.Adj predecessor phi.block →
        definition.staticVar = source predecessor →
          P.Dominates definition.block predecessor)

/-- **Strictness is the dominance property in SSA form.** When every static variable has exactly
one definition, it is defined before every use on every entry path if and only if its definition
dominates each ordinary use and each incoming-edge φ-use. -/
theorem strict_iff_dominanceProperty (P : Program Block Name Variable) (hSSA : P.IsSSA) :
    P.Strict ↔ P.DominanceProperty := by
  rcases hSSA with ⟨hinjective, hsurjective⟩
  constructor
  · rintro ⟨hordinary, hphi⟩
    constructor
    · intro definition use hstaticVar path hpath
      obtain ⟨other, hotherVar, hotherBlock⟩ := hordinary use path hpath
      have heq : other = definition := hinjective (hotherVar.trans hstaticVar.symm)
      simpa [heq] using hotherBlock
    · intro definition phi source hsource predecessor hedge hstaticVar path hpath
      obtain ⟨other, hotherVar, hotherBlock⟩ :=
        hphi phi source hsource predecessor hedge path hpath
      have heq : other = definition := hinjective (hotherVar.trans hstaticVar.symm)
      simpa [heq] using hotherBlock
  · rintro ⟨hordinary, hphi⟩
    constructor
    · intro use path hpath
      obtain ⟨definition, hdefinition⟩ := hsurjective use.staticVar
      exact ⟨definition, hdefinition, hordinary definition use hdefinition path hpath⟩
    · intro phi source hsource predecessor hedge path hpath
      obtain ⟨definition, hdefinition⟩ := hsurjective (source predecessor)
      exact ⟨definition, hdefinition,
        hphi definition phi source hsource predecessor hedge hdefinition path hpath⟩

/-- A definition's result is used by a φ-definition when it is one of that φ-function's sources
on an actual incoming edge. -/
def PhiUses (P : Program Block Name Variable) (definition phi : P.Definition) : Prop :=
  ∃ (source : Block → Variable), phi.data.kind = DefinitionKind.phi source ∧
    ∃ predecessor, P.graph.Adj predecessor phi.block ∧
      source predecessor = definition.staticVar

/-- A definition's result has an ordinary user. -/
def HasOrdinaryUser (P : Program Block Name Variable) (definition : P.Definition) : Prop :=
  ∃ use : P.Use, use.staticVar = definition.staticVar

/-- **Pruned SSA form.** Every φ-function has, transitively through zero or more φ-users, a user
that is not a φ-function. -/
def Pruned (P : Program Block Name Variable) : Prop :=
  ∀ definition : P.Definition, definition.IsPhi →
    ∃ user, Relation.ReflTransGen P.PhiUses definition user ∧ P.HasOrdinaryUser user

/-- The blocks containing ordinary assignments to versions of the original variable `name`. -/
def AssignmentBlocks (P : Program Block Name Variable) (name : Name) : Set Block :=
  {block | ∃ d : P.Definition, d.block = block ∧
    d.data.kind = DefinitionKind.ordinary ∧ P.sourceName d.staticVar = name}

/-- **Necessary φ-function.** A φ-definition is necessary when its block is the first convergence
point of two nonempty paths from distinct ordinary assignments to versions of its original
variable. `joinSets` expresses exactly that first-convergence condition. -/
def NecessaryPhi (P : Program Block Name Variable) (definition : P.Definition) : Prop :=
  definition.IsPhi ∧
    definition.block ∈
      (Cslib.Algorithms.Lean.joinSets P.graph
        (P.AssignmentBlocks (P.sourceName definition.staticVar))).1

/-- **Minimal SSA form.** Every φ-function in the program is necessary. -/
def Minimal (P : Program Block Name Variable) : Prop :=
  ∀ definition : P.Definition, definition.IsPhi → P.NecessaryPhi definition

end Program

end Cslib.StaticAnalysis.SSA
