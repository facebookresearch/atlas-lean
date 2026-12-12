/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.JoinSets
public import MathlibExt.Combinatorics.Digraph.WalkCoverSafeSequences

/-!
# Dominance and static single assignment form

This module gives an ordered, block-level model of static single assignment (SSA) programs.
Definition and use occurrences retain their instruction positions, so strictness distinguishes a
use before a definition from a use after it in the same block. A φ-definition records one source
variable for each predecessor; φ-functions occupy an initial segment of each block and their
sources are used at the ends of incoming edges. `ParallelPhiStep` reads all φ-sources from the same
pre-state.

Pruned SSA follows transitive φ-users. Minimal SSA uses join sets to express first convergence of
nonempty paths from distinct assignment blocks.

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

/-- One ordered instruction of an SSA program. A φ-instruction defines `target` and selects
`source predecessor` on an incoming edge. An ordinary instruction first reads its `uses` and then
creates its `definitions`; this order models assignments whose right-hand side is evaluated before
their target is written. -/
inductive Instruction (Block : Type u) (Variable : Type v) where
  | phi (target : Variable) (source : Block → Variable)
  | ordinary (uses definitions : List Variable)

namespace Instruction

variable {Block : Type u} {Variable : Type v}

/-- The static variables defined by an instruction. -/
def definitions : Instruction Block Variable → List Variable
  | .phi target _ => [target]
  | .ordinary _ definitions => definitions

/-- The ordinary, non-φ uses made by an instruction. φ-sources are edge uses instead. -/
def ordinaryUses : Instruction Block Variable → List Variable
  | .phi _ _ => []
  | .ordinary uses _ => uses

/-- Whether an instruction is a φ-function. -/
def IsPhi : Instruction Block Variable → Prop
  | .phi _ _ => True
  | .ordinary _ _ => False

end Instruction

/-- A control-flow graph with ordered instructions. Every block has a simple path from `entry`,
and all φ-instructions form an initial segment of their block. `sourceName` forgets an SSA version
so assignments relevant to a φ-function can be collected by their original program variable. -/
structure Program (Block : Type u) (Name : Type v) (Variable : Type w) where
  graph : Digraph Block
  entry : Block
  reachable : ∀ block, ∃ path, graph.IsPathBetween entry block path
  sourceName : Variable → Name
  instructions : Block → List (Instruction Block Variable)
  phisAtHead : ∀ block (i j : Fin (instructions block).length),
    i < j → ((instructions block).get j).IsPhi → ((instructions block).get i).IsPhi

namespace Program

variable {Block : Type u} {Name : Type v} {Variable : Type w}

/-- An instruction occurrence, identified by its block and position. -/
abbrev InstructionOccurrence (P : Program Block Name Variable) :=
  Σ block, Fin (P.instructions block).length

namespace InstructionOccurrence

variable {P : Program Block Name Variable}

/-- The block containing an instruction occurrence. -/
def block (instruction : P.InstructionOccurrence) : Block := instruction.1

/-- The instruction's position within its block. -/
def index (instruction : P.InstructionOccurrence) : Nat := instruction.2.val

/-- The instruction at an occurrence. -/
def data (instruction : P.InstructionOccurrence) : Instruction Block Variable :=
  (P.instructions instruction.1).get instruction.2

end InstructionOccurrence

/-- A static definition occurrence: an instruction occurrence and one target of that instruction. -/
abbrev Definition (P : Program Block Name Variable) :=
  Σ instruction : P.InstructionOccurrence, Fin instruction.data.definitions.length

/-- An ordinary use occurrence: an instruction occurrence and one of its non-φ uses. -/
abbrev Use (P : Program Block Name Variable) :=
  Σ instruction : P.InstructionOccurrence, Fin instruction.data.ordinaryUses.length

namespace Definition

variable {P : Program Block Name Variable}

/-- The block containing a definition occurrence. -/
def block (definition : P.Definition) : Block := definition.1.block

/-- The defining instruction's position within its block. -/
def instructionIndex (definition : P.Definition) : Nat := definition.1.index

/-- The static variable defined by an occurrence. -/
def staticVar (definition : P.Definition) : Variable :=
  definition.1.data.definitions.get definition.2

/-- Whether a definition occurrence is a φ-function. -/
def IsPhi (definition : P.Definition) : Prop := definition.1.data.IsPhi

end Definition

namespace Use

variable {P : Program Block Name Variable}

/-- The block containing an ordinary use occurrence. -/
def block (use : P.Use) : Block := use.1.block

/-- The using instruction's position within its block. -/
def instructionIndex (use : P.Use) : Nat := use.1.index

/-- The static variable read by an ordinary use occurrence. -/
def staticVar (use : P.Use) : Variable := use.1.data.ordinaryUses.get use.2

end Use

/-- **Dominance.** `P.Dominates first second` says every control-flow path from the entry to
`second` contains `first`.

Source: F. Rastello and F. Bouchez Tichadou (eds.), *SSA-based Compiler Design*, Springer, 2022,
Section 2.3; M. Braun, S. Buchwald, S. Hack, R. Leißa, C. Mallon and A. Zwinkau, "Simple and
efficient construction of static single assignment form", CC 2013, LNCS 7791, Section 4. -/
def Dominates (P : Program Block Name Variable) (first second : Block) : Prop :=
  P.graph.SDominates P.entry first second

/-- **Strict dominance.** `first` strictly dominates `second` when it dominates it and the two
blocks are different.

Source: F. Rastello and F. Bouchez Tichadou (eds.), *SSA-based Compiler Design*, Springer, 2022,
Section 2.3; M. Braun, S. Buchwald, S. Hack, R. Leißa, C. Mallon and A. Zwinkau, "Simple and
efficient construction of static single assignment form", CC 2013, LNCS 7791, Section 4. -/
def StrictlyDominates (P : Program Block Name Variable) (first second : Block) : Prop :=
  P.Dominates first second ∧ first ≠ second

/-- **Immediate dominance.** `first` immediately dominates `second` when it strictly dominates
`second` and does not dominate any other strict dominator of `second`.

Source: F. Rastello and F. Bouchez Tichadou (eds.), *SSA-based Compiler Design*, Springer, 2022,
Section 2.3; M. Braun, S. Buchwald, S. Hack, R. Leißa, C. Mallon and A. Zwinkau, "Simple and
efficient construction of static single assignment form", CC 2013, LNCS 7791, Section 4. -/
def ImmediatelyDominates (P : Program Block Name Variable) (first second : Block) : Prop :=
  P.StrictlyDominates first second ∧
    ∀ other, P.StrictlyDominates other second → other ≠ first → ¬P.Dominates first other

/-- Every block dominates itself.

Source: F. Rastello and F. Bouchez Tichadou (eds.), *SSA-based Compiler Design*, Springer, 2022,
Section 2.3. -/
theorem dominates_refl (P : Program Block Name Variable) (block : Block) :
    P.Dominates block block := by
  intro path hpath
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.1 hpath.1.2.2
  simp

/-- The entry block dominates every block.

Source: F. Rastello and F. Bouchez Tichadou (eds.), *SSA-based Compiler Design*, Springer, 2022,
Section 2.3. -/
theorem entry_dominates (P : Program Block Name Variable) (block : Block) :
    P.Dominates P.entry block := by
  intro path hpath
  obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.1 hpath.1.2.1
  simp

/-- The entry block has no immediate dominator.

Source: F. Rastello and F. Bouchez Tichadou (eds.), *SSA-based Compiler Design*, Springer, 2022,
Section 2.3. -/
theorem not_immediatelyDominates_entry (P : Program Block Name Variable) (first : Block) :
    ¬P.ImmediatelyDominates first P.entry := by
  rintro ⟨⟨hdom, hne⟩, -⟩
  have hmem := hdom [P.entry] (by simp [Digraph.IsPathBetween, Digraph.IsWalkBetween])
  exact hne (by simpa using hmem)

/-- **Parallel φ-function execution.** Along `predecessor → block`, every φ-target in `block`
receives its selected source's value from the same state `before`; variables not targeted by a
φ-function keep their old value. Thus φ-functions execute simultaneously, not sequentially.

Source: F. Rastello and F. Bouchez Tichadou (eds.), *SSA-based Compiler Design*, Springer, 2022,
Section 1.2. -/
def ParallelPhiStep (P : Program Block Name Variable) {Value : Type x}
    (block predecessor : Block) (before after : Variable → Value) : Prop :=
  P.graph.Adj predecessor block ∧
    (∀ (instruction : P.InstructionOccurrence) (target : Variable)
      (source : Block → Variable), instruction.block = block →
      instruction.data = Instruction.phi target source →
        after target = before (source predecessor)) ∧
    (∀ staticVar, (¬∃ (instruction : P.InstructionOccurrence) (source : Block → Variable),
      instruction.block = block ∧
        instruction.data = Instruction.phi staticVar source) →
      after staticVar = before staticVar)

/-- **Static single assignment form.** A program is in SSA form exactly when the map from static
definition occurrences to static variables is bijective: every static variable has one and only
one definition occurrence.

Source: F. Rastello and F. Bouchez Tichadou (eds.), *SSA-based Compiler Design*, Springer, 2022,
Section 1.2. -/
def IsSSA (P : Program Block Name Variable) : Prop :=
  Function.Bijective (fun definition : P.Definition => definition.staticVar)

/-- A definition of `staticVar` occurs on `path`. This is the end-of-predecessor rule used for a
φ-source on an incoming edge. -/
def DefinedOnPath (P : Program Block Name Variable) (staticVar : Variable)
    (path : List Block) : Prop :=
  ∃ definition : P.Definition,
    definition.staticVar = staticVar ∧ definition.block ∈ path

/-- A definition of an ordinary use's variable occurs in an earlier block on the path, or in an
earlier instruction of the use's own block. -/
def DefinedBeforeOrdinaryUse (P : Program Block Name Variable) (use : P.Use)
    (path : List Block) : Prop :=
  ∃ definition : P.Definition, definition.staticVar = use.staticVar ∧
    (definition.block ∈ path.dropLast ∨
      definition.block = use.block ∧ definition.instructionIndex < use.instructionIndex)

/-- **Strict SSA.** Along every entry path, each variable is defined before an ordinary use. A
φ-source is used at the end of its incoming predecessor, so its definition may occur anywhere on
a path to that predecessor.

Source: F. Rastello and F. Bouchez Tichadou (eds.), *SSA-based Compiler Design*, Springer, 2022,
Section 2.3. -/
def Strict (P : Program Block Name Variable) : Prop :=
  (∀ (use : P.Use) (path : List Block),
    P.graph.IsPathBetween P.entry use.block path → P.DefinedBeforeOrdinaryUse use path) ∧
  (∀ (instruction : P.InstructionOccurrence) (target : Variable)
    (source : Block → Variable), instruction.data = Instruction.phi target source →
      ∀ predecessor, P.graph.Adj predecessor instruction.block → ∀ path : List Block,
        P.graph.IsPathBetween P.entry predecessor path →
          P.DefinedOnPath (source predecessor) path)

/-- **The dominance property of SSA.** Every definition of a variable read by an ordinary use
strictly dominates the use's block or occurs earlier in that block. Every definition of a φ-source
dominates the predecessor on whose incoming edge the source is used.

Source: F. Rastello and F. Bouchez Tichadou (eds.), *SSA-based Compiler Design*, Springer, 2022,
Section 2.3. -/
def DominanceProperty (P : Program Block Name Variable) : Prop :=
  (∀ (definition : P.Definition) (use : P.Use),
    definition.staticVar = use.staticVar →
      P.StrictlyDominates definition.block use.block ∨
        definition.block = use.block ∧
          definition.instructionIndex < use.instructionIndex) ∧
  (∀ (definition : P.Definition) (instruction : P.InstructionOccurrence)
    (target : Variable) (source : Block → Variable),
      instruction.data = Instruction.phi target source →
        ∀ predecessor, P.graph.Adj predecessor instruction.block →
          definition.staticVar = source predecessor →
            P.Dominates definition.block predecessor)

private theorem end_not_mem_dropLast {P : Program Block Name Variable} {block : Block}
    {path : List Block} (hpath : P.graph.IsPathBetween P.entry block path) :
    block ∉ path.dropLast := by
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.1 hpath.1.2.2
  simp only [List.dropLast_concat]
  intro hmem
  exact (List.nodup_append.1 hpath.2).2.2 block hmem block (by simp) rfl

private theorem mem_dropLast_of_mem_of_ne_end {P : Program Block Name Variable}
    {block first : Block} {path : List Block}
    (hpath : P.graph.IsPathBetween P.entry block path) (hmem : first ∈ path)
    (hne : first ≠ block) : first ∈ path.dropLast := by
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.1 hpath.1.2.2
  simp only [List.mem_append, List.mem_singleton] at hmem
  simp only [List.dropLast_concat]
  exact hmem.resolve_right hne

/-- **Strictness is the dominance property in SSA form.** When every static variable has exactly
one definition, definition-before-use on every entry path is equivalent to block dominance plus
within-block instruction order.

Source: F. Rastello and F. Bouchez Tichadou (eds.), *SSA-based Compiler Design*, Springer, 2022,
Section 2.3. -/
theorem strict_iff_dominanceProperty (P : Program Block Name Variable) (hSSA : P.IsSSA) :
    P.Strict ↔ P.DominanceProperty := by
  rcases hSSA with ⟨hinjective, hsurjective⟩
  constructor
  · rintro ⟨hordinary, hphi⟩
    constructor
    · intro definition use hstaticVar
      obtain ⟨path, hpath⟩ := P.reachable use.block
      obtain ⟨other, hotherVar, hbefore⟩ := hordinary use path hpath
      have heq : other = definition := hinjective (hotherVar.trans hstaticVar.symm)
      subst other
      rcases hbefore with hbefore | hbefore
      · have hne : definition.block ≠ use.block := fun h =>
          end_not_mem_dropLast hpath (h ▸ hbefore)
        left
        refine ⟨?_, hne⟩
        intro otherPath hotherPath
        obtain ⟨other, hotherVar, hotherBefore⟩ := hordinary use otherPath hotherPath
        have heq : other = definition := hinjective (hotherVar.trans hstaticVar.symm)
        subst other
        rcases hotherBefore with hmem | hsame
        · exact List.mem_of_mem_dropLast hmem
        · exact absurd hsame.1 hne
      · exact Or.inr hbefore
    · intro definition instruction target source hsource predecessor hedge hstaticVar path hpath
      obtain ⟨other, hotherVar, hotherBlock⟩ :=
        hphi instruction target source hsource predecessor hedge path hpath
      have heq : other = definition := hinjective (hotherVar.trans hstaticVar.symm)
      simpa [heq] using hotherBlock
  · rintro ⟨hordinary, hphi⟩
    constructor
    · intro use path hpath
      obtain ⟨definition, hdefinition⟩ := hsurjective use.staticVar
      refine ⟨definition, hdefinition, ?_⟩
      rcases hordinary definition use hdefinition with hstrict | hsame
      · exact Or.inl (mem_dropLast_of_mem_of_ne_end hpath
          (hstrict.1 path hpath) hstrict.2)
      · exact Or.inr hsame
    · intro instruction target source hsource predecessor hedge path hpath
      obtain ⟨definition, hdefinition⟩ := hsurjective (source predecessor)
      exact ⟨definition, hdefinition,
        hphi definition instruction target source hsource predecessor hedge hdefinition path hpath⟩

/-- A definition's result is used by a φ-definition when it is one of that φ-function's sources
on an actual incoming edge. -/
def PhiUses (P : Program Block Name Variable) (definition phi : P.Definition) : Prop :=
  ∃ (target : Variable) (source : Block → Variable),
    phi.1.data = Instruction.phi target source ∧
      ∃ predecessor, P.graph.Adj predecessor phi.block ∧
        source predecessor = definition.staticVar

/-- A definition's result has an ordinary user. -/
def HasOrdinaryUser (P : Program Block Name Variable) (definition : P.Definition) : Prop :=
  ∃ use : P.Use, use.staticVar = definition.staticVar

/-- **Pruned SSA form.** Every φ-function has, transitively through zero or more φ-users, a user
that is not a φ-function.

Source: M. Braun, S. Buchwald, S. Hack, R. Leißa, C. Mallon and A. Zwinkau, "Simple and efficient
construction of static single assignment form", CC 2013, LNCS 7791, Section 4. -/
def Pruned (P : Program Block Name Variable) : Prop :=
  ∀ definition : P.Definition, definition.IsPhi →
    ∃ user, Relation.ReflTransGen P.PhiUses definition user ∧ P.HasOrdinaryUser user

/-- The blocks containing ordinary assignments to versions of the original variable `name`. -/
def assignmentBlocks (P : Program Block Name Variable) (name : Name) : Set Block :=
  {block | ∃ definition : P.Definition, definition.block = block ∧ ¬definition.IsPhi ∧
    P.sourceName definition.staticVar = name}

/-- **Necessary φ-function.** A φ-definition is necessary when its block is the first convergence
point of nonempty paths from two distinct blocks containing ordinary assignments to versions of
its original variable. `joinSets` expresses exactly that first-convergence condition.

Source: M. Braun, S. Buchwald, S. Hack, R. Leißa, C. Mallon and A. Zwinkau, "Simple and efficient
construction of static single assignment form", CC 2013, LNCS 7791, Section 4, Definitions 1 and
2. -/
def NecessaryPhi (P : Program Block Name Variable) (definition : P.Definition) : Prop :=
  definition.IsPhi ∧
    definition.block ∈
      (Cslib.Algorithms.Lean.joinSets P.graph
        (P.assignmentBlocks (P.sourceName definition.staticVar))).1

/-- **Minimal SSA form.** Every φ-function in the program is necessary.

Source: M. Braun, S. Buchwald, S. Hack, R. Leißa, C. Mallon and A. Zwinkau, "Simple and efficient
construction of static single assignment form", CC 2013, LNCS 7791, Section 4. -/
def Minimal (P : Program Block Name Variable) : Prop :=
  ∀ definition : P.Definition, definition.IsPhi → P.NecessaryPhi definition

end Program

end Cslib.StaticAnalysis.SSA
