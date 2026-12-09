/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace MathlibExt.Logic.DadushTiwariSerializationWanted

/-- The real linear form associated with an integer direction. -/
def directionValue {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℝ) : ℝ :=
  dotProduct (fun i ↦ (a i : ℝ)) x

/-- The Chvátal–Gomory cut in direction `a`, with the support supremum rounded down.
Intersecting with `K` also makes the cut of an empty relaxation empty. This is the
applied cut for bounded-above directional support; on unbounded support the formula
uses Lean's default `sSup` value rather than a valid cut. -/
noncomputable def cgCut {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℤ) :
    Set (Fin n → ℝ) :=
  {x ∈ K | directionValue a x ≤ (Int.floor (sSup (directionValue a '' K)) : ℝ)}

/-- Apply the directions in list order, recomputing the cut on each current relaxation. -/
noncomputable def cgSequence {n : ℕ} (K : Set (Fin n → ℝ))
    (L : List (Fin n → ℤ)) : Set (Fin n → ℝ) :=
  L.foldl cgCut K

/-- A finite rooted enumerative branching proof. Nodes are paths of integer child labels;
`[]` is the root and `v ++ [b]` is the unique possible child of `v` labelled by `b`.
The defining rules are: the root carries `K`; at each nonempty node the branching
direction is nonzero and the rational bounds enclose every value of the branching linear
form; at every node, the child labels are exactly the integers between its rational
bounds, inclusive; each actual child carries the corresponding integer hyperplane slice of
its parent; a leaf is empty or has an integer-free branching interval. At an empty leaf the
interval contains no integer, and its direction is unused. -/
structure EnumerativeBranchingProof (n : ℕ) (K : Set (Fin n → ℝ)) where
  /-- All nodes, including leaves. -/
  nodes : Finset (List ℤ)
  /-- The root belongs to the tree. -/
  root_mem : [] ∈ nodes
  /-- Every nonroot node has its parent in the tree. -/
  parent_mem : ∀ (v : List ℤ) (b : ℤ), v ++ [b] ∈ nodes → v ∈ nodes
  /-- The relaxation carried by each node. -/
  relaxation : List ℤ → Set (Fin n → ℝ)
  /-- The root carries the initial relaxation. -/
  root_relaxation : relaxation [] = K
  /-- The integer branching direction at each node. -/
  direction : List ℤ → (Fin n → ℤ)
  /-- Rational lower bounds on the branching linear forms. -/
  lower : List ℤ → ℚ
  /-- Rational upper bounds on the branching linear forms. -/
  upper : List ℤ → ℚ
  /-- Branching directions at nonempty nodes are nonzero. -/
  direction_ne_zero : ∀ v ∈ nodes, (relaxation v).Nonempty → direction v ≠ 0
  /-- The rational bounds enclose every value of the branching linear form. -/
  bounds : ∀ v ∈ nodes, (relaxation v).Nonempty → ∀ x ∈ relaxation v,
    (lower v : ℝ) ≤ directionValue (direction v) x ∧
      directionValue (direction v) x ≤ (upper v : ℝ)
  /-- At every node, the child labels are exactly the integers between its rational bounds,
  inclusive. -/
  children : ∀ v ∈ nodes, ∀ b : ℤ,
    v ++ [b] ∈ nodes ↔ lower v ≤ (b : ℚ) ∧ (b : ℚ) ≤ upper v
  /-- Each actual child carries the corresponding integer hyperplane slice of its
  parent, even when the parent relaxation is empty. -/
  child_relaxation : ∀ v ∈ nodes, ∀ b : ℤ, v ++ [b] ∈ nodes →
      relaxation (v ++ [b]) = {x ∈ relaxation v | directionValue (direction v) x = (b : ℝ)}
  /-- A leaf is empty or its branching interval contains no integer. -/
  leaves : ∀ v ∈ nodes, (∀ b : ℤ, v ++ [b] ∉ nodes) →
    relaxation v = ∅ ∨ ¬ ∃ b : ℤ, lower v ≤ (b : ℚ) ∧ (b : ℚ) ≤ upper v

end MathlibExt.Logic.DadushTiwariSerializationWanted
