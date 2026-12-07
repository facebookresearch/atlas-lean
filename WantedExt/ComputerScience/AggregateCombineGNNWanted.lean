/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Matrix.Mul

/-!
# Aggregate-combine graph neural networks

An `n`-graph is a directed graph (self-loops allowed) on a nonempty finite vertex type with `n`
vertex colors. An `n`-GNN with `L ≥ 1` layers has positive dimensions `d₀ = n, d₁, …, d_L`,
an activation function and rational matrices `C_ℓ, A_{ℓ,out}, A_{ℓ,in}, R_ℓ` and a bias `b_ℓ`
per layer. Starting from the 0/1 color indicator vectors, each layer combines a vertex's own
feature with sums over its out-neighbors, its in-neighbors and all vertices (global readout),
and applies the activation entrywise. The GNN accepts `(G, v)` when the first final feature
of `v` is at least `1/2`.

The syntax (`NGraph`, `GNN`) is given by structures; the semantics (undirectedness, features,
acceptance, the local and outgoing-only flavors, satisfiability and universal satisfiability)
is the wanted data `aggregateCombineSemantics`, a bundle `Semantics α σ` whose fields are
characterized by the defining equations of the source.

Layer `ℓ` of the source (`1 ≤ ℓ ≤ L`) is the index `ℓ - 1 : Fin L` here, so it maps
dimension `dim ℓ.castSucc = d_{ℓ-1}` to `dim ℓ.succ = d_ℓ`. Activations are drawn from a type
`α` through an evaluation map `σ : α → ℚ → ℚ`: the source's `n`-GNNs, with computable
activations, take `α = ComputableActivation` and `σ = Subtype.val`, while a GNN given as an
input to an algorithm takes `α` a fixed family of activation names, such as `StdActivation`
(truncated ReLU and ReLU) with `σ = StdActivation.eval`.

Source: M. Benedikt, C.-H. Lu, B. Motik and T. Tan, *Decidability of Graph Neural Networks via
Logical Characterizations*, ICALP 2024, LIPIcs 297, Art. 127; M. Benedikt, C.-H. Lu and T. Tan,
ACM Trans. Comput. Logic 27(2) (2026); arXiv:2404.18151v4, Section 3 (Preliminaries).
-/

@[expose] public section

namespace Cslib.MachineLearning.AggregateCombineGNN

open Matrix

/-- An `n`-graph on the vertex type `V`: a directed graph, self-loops allowed, together with `n`
vertex colors `U_c ⊆ V`. The source's vertex set is nonempty and finite; this is imposed by
`[Fintype V]` and `[Nonempty V]` where it is used. -/
structure NGraph (n : ℕ) (V : Type*) extends Digraph V where
  /-- The vertices of color `c`. -/
  color : Fin n → Set V

/-- A function `σ : ℚ → ℚ` is computable if some computable function on (numerator,
denominator) pairs maps the reduced form of each `q` to the reduced form of `σ q`. -/
def IsComputableRat (σ : ℚ → ℚ) : Prop :=
  ∃ f : ℤ × ℕ → ℤ × ℕ, Computable f ∧ ∀ q : ℚ, f (q.num, q.den) = ((σ q).num, (σ q).den)

/-- Computable activation functions `ℚ → ℚ`, the activations of the source's `n`-GNNs. -/
abbrev ComputableActivation : Type := {σ : ℚ → ℚ // IsComputableRat σ}

/-- The truncated ReLU `x ↦ min (max x 0) 1`, an eventually constant activation. -/
def truncatedReLU (x : ℚ) : ℚ :=
  min (max x 0) 1

/-- The (unbounded) ReLU `x ↦ max x 0`. -/
def relu (x : ℚ) : ℚ :=
  max x 0

/-- The two names `truncatedReLU` (truncated ReLU) and `relu` (ReLU) of the activation functions
of interest, a fixed family from which the activations of a GNN given as an input to an
algorithm are taken. -/
inductive StdActivation : Type
  /-- The truncated ReLU. -/
  | truncatedReLU
  /-- The ReLU. -/
  | relu
  deriving DecidableEq

/-- The activation function named by a `StdActivation`. -/
def StdActivation.eval : StdActivation → ℚ → ℚ
  | .truncatedReLU => AggregateCombineGNN.truncatedReLU
  | .relu => AggregateCombineGNN.relu

/-- An `n`-GNN whose activations are named by elements of `α`: `L ≥ 1` layers, dimensions
`dim 0 = n` and `dim ℓ > 0` (so `n ≥ 1`), and for each layer an activation name and rational
matrices `C`, `Aout`, `Ain`, `R` of size `d_ℓ × d_{ℓ-1}` and a bias `b ∈ ℚ^{d_ℓ}`. With `α` a
fixed family of names, this is the data of a GNN given as an input to an algorithm. -/
structure GNN (α : Type*) (n : ℕ) where
  /-- The number of layers. -/
  L : ℕ
  /-- There is at least one layer. -/
  one_le_L : 1 ≤ L
  /-- The dimensions `d₀, …, d_L`. -/
  dim : Fin (L + 1) → ℕ
  /-- The input dimension is the number of colors, `d₀ = n`. -/
  dim_zero : dim 0 = n
  /-- All dimensions are positive. -/
  dim_pos : ∀ k, 0 < dim k
  /-- The activation of each layer. -/
  act : Fin L → α
  /-- The self matrices `C_ℓ`. -/
  C : (ℓ : Fin L) → Matrix (Fin (dim ℓ.succ)) (Fin (dim ℓ.castSucc)) ℚ
  /-- The out-neighbor aggregation matrices `A_{ℓ,out}`. -/
  Aout : (ℓ : Fin L) → Matrix (Fin (dim ℓ.succ)) (Fin (dim ℓ.castSucc)) ℚ
  /-- The in-neighbor aggregation matrices `A_{ℓ,in}`. -/
  Ain : (ℓ : Fin L) → Matrix (Fin (dim ℓ.succ)) (Fin (dim ℓ.castSucc)) ℚ
  /-- The global readout matrices `R_ℓ`. -/
  R : (ℓ : Fin L) → Matrix (Fin (dim ℓ.succ)) (Fin (dim ℓ.castSucc)) ℚ
  /-- The bias vectors `b_ℓ`. -/
  b : (ℓ : Fin L) → Fin (dim ℓ.succ) → ℚ

/-- Rename the activations of a GNN along `f`; for instance, a GNN over a fixed family of
activation names determines a source `n`-GNN along a map sending each name to its
(computable) activation in `ComputableActivation`. -/
def GNN.mapAct {α β : Type*} {n : ℕ} (f : α → β) (N : GNN α n) : GNN β n :=
  { N with act := f ∘ N.act }

open scoped Classical in
/-- The semantics of aggregate-combine `n`-GNNs whose activations are named by `α` and
evaluated by `σ : α → ℚ → ℚ`, as data with its defining equations: an `n`-graph is undirected
iff its edges are symmetric; `ξ^{(0)}(v)` is the 0/1 color indicator vector of `v`;
`ξ^{(ℓ)}(v) = σ_ℓ(C_ℓ ξ^{(ℓ-1)}(v) + A_{ℓ,out} ∑_{(v,u) ∈ E} ξ^{(ℓ-1)}(u) +
A_{ℓ,in} ∑_{(u,v) ∈ E} ξ^{(ℓ-1)}(u) + R_ℓ ∑_{u ∈ V} ξ^{(ℓ-1)}(u) + b_ℓ)`, where `σ_ℓ` is `σ` of
the activation name of layer `ℓ`, applied entrywise; `N` accepts `(G, v)` iff the first entry of
`ξ^{(L)}(v)` is at least `1/2`; `N` is local iff all `R_ℓ = 0`, outgoing-only iff all
`A_{ℓ,in} = 0`, satisfiable iff it accepts some `(G, v)`, and universally satisfiable iff for
some `G` it accepts every `(G, v)`. Graphs range over `n`-graphs on finite vertex types
`V : Type`; (universal) satisfiability ranges over nonempty finite ones.
An empty sum (no out- or in-neighbors) is the zero vector. -/
structure Semantics (α : Type*) (σ : α → ℚ → ℚ) where
  /-- Undirectedness of an `n`-graph. -/
  isUndirected : ∀ {n : ℕ} {V : Type}, NGraph n V → Prop
  /-- An `n`-graph is undirected iff its edge relation is symmetric. -/
  isUndirected_iff : ∀ {n : ℕ} {V : Type} (G : NGraph n V),
    isUndirected G ↔ ∀ u v, G.Adj u v → G.Adj v u
  /-- The features `ξ^{(k)}(v) ∈ ℚ^{d_k}`, `0 ≤ k ≤ L`, of `N` on `G`. -/
  features : ∀ {n : ℕ} (N : GNN α n) {V : Type} [Fintype V], NGraph n V →
    (k : Fin (N.L + 1)) → V → Fin (N.dim k) → ℚ
  /-- `ξ^{(0)}(v)` is the 0/1 indicator vector of the colors of `v`. -/
  features_zero : ∀ {n : ℕ} (N : GNN α n) {V : Type} [Fintype V] (G : NGraph n V) (v : V)
    (c : Fin (N.dim 0)),
    features N G 0 v c = if v ∈ G.color (Fin.cast N.dim_zero c) then 1 else 0
  /-- `ξ^{(ℓ)}(v) = σ_ℓ(C_ℓ ξ^{(ℓ-1)}(v) + A_{ℓ,out} ∑_{(v,u) ∈ E} ξ^{(ℓ-1)}(u)
  + A_{ℓ,in} ∑_{(u,v) ∈ E} ξ^{(ℓ-1)}(u) + R_ℓ ∑_{u ∈ V} ξ^{(ℓ-1)}(u) + b_ℓ)`, with `σ_ℓ`
  applied entrywise. -/
  features_succ : ∀ {n : ℕ} (N : GNN α n) {V : Type} [Fintype V] (G : NGraph n V)
    (ℓ : Fin N.L) (v : V) (i : Fin (N.dim ℓ.succ)),
    features N G ℓ.succ v i = σ (N.act ℓ)
      ((N.C ℓ *ᵥ features N G ℓ.castSucc v +
        N.Aout ℓ *ᵥ (∑ u with G.Adj v u, features N G ℓ.castSucc u) +
        N.Ain ℓ *ᵥ (∑ u with G.Adj u v, features N G ℓ.castSucc u) +
        N.R ℓ *ᵥ (∑ u, features N G ℓ.castSucc u) + N.b ℓ) i)
  /-- Acceptance of `(G, v)` by `N`. -/
  accepts : ∀ {n : ℕ}, GNN α n → ∀ {V : Type} [Fintype V], NGraph n V → V → Prop
  /-- `N` accepts `(G, v)` iff the first entry of `ξ^{(L)}(v)` is at least `1/2`. -/
  accepts_iff : ∀ {n : ℕ} (N : GNN α n) {V : Type} [Fintype V] (G : NGraph n V) (v : V),
    accepts N G v ↔ (1 / 2 : ℚ) ≤ features N G (Fin.last N.L) v ⟨0, N.dim_pos _⟩
  /-- Locality of a GNN. -/
  isLocal : ∀ {n : ℕ}, GNN α n → Prop
  /-- A GNN is local iff every `R_ℓ` is zero (no global readout). -/
  isLocal_iff : ∀ {n : ℕ} (N : GNN α n), isLocal N ↔ ∀ ℓ, N.R ℓ = 0
  /-- Being outgoing-only. -/
  isOutgoingOnly : ∀ {n : ℕ}, GNN α n → Prop
  /-- A GNN is outgoing-only iff every `A_{ℓ,in}` is zero. -/
  isOutgoingOnly_iff : ∀ {n : ℕ} (N : GNN α n), isOutgoingOnly N ↔ ∀ ℓ, N.Ain ℓ = 0
  /-- Satisfiability of a GNN. -/
  satisfiable : ∀ {n : ℕ}, GNN α n → Prop
  /-- `N` is satisfiable iff it accepts `(G, v)` for some `n`-graph `G` on a nonempty finite
  vertex type and some vertex `v`. -/
  satisfiable_iff : ∀ {n : ℕ} (N : GNN α n), satisfiable N ↔
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : NGraph n W) (v : W), accepts N G v
  /-- Universal satisfiability of a GNN. -/
  universallySatisfiable : ∀ {n : ℕ}, GNN α n → Prop
  /-- `N` is universally satisfiable iff for some `n`-graph `G` on a nonempty finite vertex
  type it accepts `(G, v)` for every vertex `v`. -/
  universallySatisfiable_iff : ∀ {n : ℕ} (N : GNN α n), universallySatisfiable N ↔
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : NGraph n W), ∀ v, accepts N G v

/-- A rational number as its (numerator, denominator) pair. -/
def ratCode (q : ℚ) : ℤ × ℕ :=
  (q.num, q.den)

/-- The entries of a rational matrix, row by row. -/
def matrixCode {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℚ) : List (ℤ × ℕ) :=
  (List.ofFn fun i => List.ofFn fun j => ratCode (M i j)).flatten

/-- The description of a GNN over activation names `ι` as an input to an algorithm: `n`, `L`,
the dimensions, the activation names, and for each layer the entries of `C_ℓ`, `A_{ℓ,out}`,
`A_{ℓ,in}`, `R_ℓ` and `b_ℓ` as (numerator, denominator) pairs. -/
def description {ι : Type*} (N : Σ n, GNN ι n) :
    ℕ × ℕ × List ℕ × List ι × List (ℤ × ℕ) :=
  (N.1, N.2.L, List.ofFn N.2.dim, List.ofFn N.2.act,
    (List.ofFn fun ℓ => matrixCode (N.2.C ℓ) ++ matrixCode (N.2.Aout ℓ) ++
      matrixCode (N.2.Ain ℓ) ++ matrixCode (N.2.R ℓ) ++ List.ofFn (fun i => ratCode (N.2.b ℓ i))
      ).flatten)

/-- **Aggregate-combine graph neural networks** (Benedikt, Lu, Motik and Tan, *Decidability of
Graph Neural Networks via Logical Characterizations*, ICALP 2024; Benedikt, Lu and Tan, ACM TOCL
27(2), 2026; arXiv:2404.18151v4, Section 3). Wanted: the semantics of `n`-GNNs (`GNN α n`)
with activations named by `α` and evaluated by `σ`, on `n`-graphs (`NGraph n V`, directed with
self-loops, `n` vertex colors, finite vertex type, nonempty for satisfiability): an `n`-graph is
undirected iff its edges are symmetric; `ξ^{(0)}(v)` is the 0/1 color indicator vector of `v`;
`ξ^{(ℓ)}(v) = σ_ℓ(C_ℓ ξ^{(ℓ-1)}(v) + A_{ℓ,out} ∑_{(v,u) ∈ E} ξ^{(ℓ-1)}(u) +
A_{ℓ,in} ∑_{(u,v) ∈ E} ξ^{(ℓ-1)}(u) + R_ℓ ∑_{u ∈ V} ξ^{(ℓ-1)}(u) + b_ℓ)` entrywise, with empty
sums zero; `N` accepts `(G, v)` iff the first entry of `ξ^{(L)}(v)` is at least `1/2`; `N` is
local iff all `R_ℓ = 0`, outgoing-only iff all `A_{ℓ,in} = 0`, satisfiable iff it accepts some
`(G, v)`, and universally satisfiable iff for some `G` it accepts every `(G, v)`.

The source's `n`-GNNs, with computable activations, are the instance
`aggregateCombineSemantics ComputableActivation Subtype.val`; GNNs given as inputs to an
algorithm with truncated ReLU or ReLU activations are the instance
`aggregateCombineSemantics StdActivation StdActivation.eval`. -/
def_wanted aggregateCombineSemantics (α : Type*) (σ : α → ℚ → ℚ) : Semantics α σ

end Cslib.MachineLearning.AggregateCombineGNN
