/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section

namespace Cslib.ArenasStrategiesMemoryWanted

universe u

/-- Edges retain their endpoints and their identity, including parallel edges. -/
def Edge (V : Type u) [Quiver.{u} V] := Σ a b : V, a ⟶ b

/-- A serial directed multigraph and its ownership partition: `true` is Eve,
`false` is Adam. The two fibers of `owner` partition the vertices. -/
structure Arena (V : Type u) [Quiver.{u} V] where
  serial : ∀ a : V, Nonempty (Σ b : V, a ⟶ b)
  owner : V → Bool

/-- An infinite legal play, recording the chosen edge at every step. -/
structure InfinitePlay (V : Type u) [Quiver.{u} V] where
  vertex : ℕ → V
  edge : ∀ n : ℕ, vertex n ⟶ vertex (n + 1)

def InfinitePlay.prefix {V : Type u} [Quiver.{u} V] (π : InfinitePlay V) :
    (n : ℕ) → Quiver.Path (π.vertex 0) (π.vertex n)
  | 0 => .nil
  | n + 1 => (π.prefix n).cons (π.edge n)

/-- A legal edge choice after each finite play ending at a vertex of player `p`.
`Quiver.Path.nil` includes the initial, zero-edge history. -/
def Strategy {V : Type u} [Quiver.{u} V] (A : Arena V) (p : Bool) :=
  (a b : V) → Quiver.Path a b → A.owner b = p → Σ c : V, b ⟶ c

def Consistent {V : Type u} [Quiver.{u} V] {A : Arena V} {p : Bool}
    (σ : Strategy A p) (π : InfinitePlay V) : Prop :=
  ∀ (n : ℕ) (h : A.owner (π.vertex n) = p),
    σ (π.vertex 0) (π.vertex n) (π.prefix n) h = ⟨π.vertex (n + 1), π.edge n⟩

/-- Eve wins the legal plays in `condition`; Adam wins its complement. -/
structure QualitativeGame (V : Type u) [Quiver.{u} V] where
  arena : Arena V
  condition : Set (InfinitePlay V)

def WonBy {V : Type u} [Quiver.{u} V] (G : QualitativeGame V)
    (p : Bool) (π : InfinitePlay V) : Prop :=
  if p then π ∈ G.condition else π ∉ G.condition

def WinningFrom {V : Type u} [Quiver.{u} V] (G : QualitativeGame V)
    {p : Bool} (σ : Strategy G.arena p) (v : V) : Prop :=
  ∀ π : InfinitePlay V, π.vertex 0 = v → Consistent σ π → WonBy G p π

def WinningRegion {V : Type u} [Quiver.{u} V] (G : QualitativeGame V)
    (p : Bool) : Set V :=
  {v | ∃ σ : Strategy G.arena p, WinningFrom G σ v}

def Determined {V : Type u} [Quiver.{u} V] (G : QualitativeGame V) : Prop :=
  ∀ v : V, v ∈ WinningRegion G true ∨ v ∈ WinningRegion G false

/-- An initialized memory with an update for each edge. -/
structure MemoryStructure (V M : Type u) [Quiver.{u} V] where
  initial : M
  update : M → Edge V → M

def MemoryStructure.size {V M : Type u} [Quiver.{u} V]
    (_μ : MemoryStructure V M) : Cardinal := Cardinal.mk M

def MemoryStructure.updateStar {V M : Type u} [Quiver.{u} V]
    (μ : MemoryStructure V M) (es : List (Edge V)) : M :=
  es.foldl μ.update μ.initial

def pathEdges {V : Type u} [Quiver.{u} V] {a : V} :
    {b : V} → Quiver.Path a b → List (Edge V)
  | _, .nil => []
  | _, @Quiver.Path.cons _ _ _ b c π e => pathEdges π ++ [⟨b, c, e⟩]

def MemoryStrategy {V M : Type u} [Quiver.{u} V] (A : Arena V)
    (p : Bool) (_μ : MemoryStructure V M) :=
  (v : V) → A.owner v = p → M → Σ w : V, v ⟶ w

def InducedStrategy {V M : Type u} [Quiver.{u} V] {A : Arena V} {p : Bool}
    {μ : MemoryStructure V M} (τ : MemoryStrategy A p μ) : Strategy A p :=
  fun _ b π h => τ b h (μ.updateStar (pathEdges π))

def UsesMemory {V M : Type u} [Quiver.{u} V] {A : Arena V} {p : Bool}
    (σ : Strategy A p) (μ : MemoryStructure V M) : Prop :=
  ∃ τ : MemoryStrategy A p μ, σ = InducedStrategy τ

def FiniteMemory {V : Type u} [Quiver.{u} V] {A : Arena V} {p : Bool}
    (σ : Strategy A p) : Prop :=
  ∃ (M : Type u) (μ : MemoryStructure V M), Finite M ∧ UsesMemory σ μ

/-- A positional strategy depends only on its current vertex. -/
def Positional {V : Type u} [Quiver.{u} V] {A : Arena V} {p : Bool}
    (σ : Strategy A p) : Prop :=
  ∃ f : (v : V) → A.owner v = p → Σ w : V, v ⟶ w,
    ∀ (a b : V) (π : Quiver.Path a b) (h : A.owner b = p), σ a b π h = f b h

def PositionalWinningFrom {V : Type u} [Quiver.{u} V] (G : QualitativeGame V)
    (p : Bool) (v : V) : Prop :=
  ∃ σ : Strategy G.arena p, Positional σ ∧ WinningFrom G σ v

def MemoryWinningFrom {V : Type u} [Quiver.{u} V] (G : QualitativeGame V)
    (p : Bool) (m : Cardinal.{u}) (v : V) : Prop :=
  ∃ (M : Type u) (μ : MemoryStructure V M) (τ : MemoryStrategy G.arena p μ),
    μ.size ≤ m ∧ WinningFrom G (InducedStrategy τ) v

/-- A condition across graphs is supplied as a graph-indexed family of sets of
legal infinite plays. It is independent of the ownership partition. -/
def Condition := (V : Type u) → [Quiver.{u} V] → Set (InfinitePlay V)

def GameWithCondition (W : Condition.{u}) {V : Type u} [Quiver.{u} V]
    (A : Arena V) : QualitativeGame V := ⟨A, W V⟩

/-- Specifications of the condition-level refinements and the equivalent
one-state characterization of positional strategies. -/
structure ConditionDefinitions (W : Condition.{u}) where
  positional : Prop
  positionallyDetermined : Prop
  biPositionallyDetermined : Prop
  determinedWithMemory : Cardinal.{u} → Prop
  positional_iff : positional ↔
    ∀ (V : Type u) [Quiver.{u} V] (A : Arena V) (v : V),
      v ∈ WinningRegion (GameWithCondition W A) true →
        PositionalWinningFrom (GameWithCondition W A) true v
  positionallyDetermined_iff : positionallyDetermined ↔ positional ∧
    ∀ (V : Type u) [Quiver.{u} V] (A : Arena V), Determined (GameWithCondition W A)
  biPositionallyDetermined_iff : biPositionallyDetermined ↔
    (∀ (V : Type u) [Quiver.{u} V] (A : Arena V), Determined (GameWithCondition W A)) ∧
    ∀ (V : Type u) [Quiver.{u} V] (A : Arena V) (p : Bool) (v : V),
      v ∈ WinningRegion (GameWithCondition W A) p →
        PositionalWinningFrom (GameWithCondition W A) p v
  determinedWithMemory_iff : ∀ m : Cardinal.{u}, determinedWithMemory m ↔
    ∀ (V : Type u) [Quiver.{u} V] (A : Arena V) (v : V),
      MemoryWinningFrom (GameWithCondition W A) true m v ∨
        v ∈ WinningRegion (GameWithCondition W A) false
  positional_iff_oneState :
    ∀ (V : Type u) [Quiver.{u} V] (A : Arena V) (p : Bool) (σ : Strategy A p),
      Positional σ ↔
        ∃ (M : Type u) (μ : MemoryStructure V M), Subsingleton M ∧ UsesMemory σ μ

/-- Arenas, legal plays, strategies, qualitative winning and determinacy, and
initialized edge-updated memory, with the condition-level positional and
bounded-memory refinements specified by `ConditionDefinitions`. The supporting
definitions impose no finiteness assumption on the arena. The condition family
`W` supplies the same condition on each graph for every ownership partition;
`true` denotes Eve and `false` denotes Adam. Memory bounds are cardinalities,
so natural-number bounds are included by their cardinal casts.

Source: N. Fijalkow, "Introduction", Chapter 1 of N. Fijalkow (ed.),
*Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University
Press (2026), doi:10.1017/9781009500678; numbering of arXiv:2305.10546v2 (2025),
Definitions 1.1–1.7, the paragraphs on plays and strategies, and Section 1.8. -/
public def_wanted arenas_strategies_memory_wanted (W : Condition.{u}) :
    ConditionDefinitions W

end Cslib.ArenasStrategiesMemoryWanted
