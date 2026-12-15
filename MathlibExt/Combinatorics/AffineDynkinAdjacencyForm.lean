/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Simply laced affine Dynkin diagrams via the adjacency form

A finite connected loopless undirected multigraph on `s` vertices is recorded by its adjacency
matrix `R : Matrix (Fin s) (Fin s) ℕ`: `R` is symmetric, has zero diagonal, and `R i j` counts
the edges between `i` and `j`. Its integral quadratic form is `q(x) = ½ xᵀ (2 I - R) x` on `ℤ^s`.
In the affine `A, D, E` convention, the graph is an affine Dynkin diagram precisely when `q` is
nonnegative on `ℤ^s` and vanishes at some nonzero integer vector.
-/

@[expose] public section

namespace Matrix

variable {s : ℕ}

/-- The integral quadratic form `q(x) = ½ xᵀ (2 I - R) x` of a multigraph with adjacency matrix
`R`, evaluated at an integer vector `x` and valued in `ℚ`. -/
def adjacencyQuadraticForm (R : Matrix (Fin s) (Fin s) ℕ) (x : Fin s → ℤ) : ℚ :=
  (1 / 2 : ℚ) * ((x ⬝ᵥ ((2 • (1 : Matrix (Fin s) (Fin s) ℤ) - R.map (↑)) *ᵥ x) : ℤ) : ℚ)

/-- The simple graph underlying a multigraph with adjacency matrix `R`: distinct vertices `i` and
`j` are adjacent when there is at least one edge between them. -/
def underlyingSimpleGraph (R : Matrix (Fin s) (Fin s) ℕ) : SimpleGraph (Fin s) :=
  SimpleGraph.fromRel fun i j => R i j ≠ 0

/-- **Simply laced affine Dynkin diagram via the adjacency form.** A matrix
`R : Matrix (Fin s) (Fin s) ℕ` is the adjacency matrix of a simply laced affine Dynkin diagram (in
the affine `A, D, E` convention, parallel edges allowed) if it is the adjacency matrix of a finite
connected loopless undirected multigraph, meaning `R` is symmetric with zero diagonal and the
underlying simple graph is connected, and its quadratic form `q(x) = ½ xᵀ (2 I - R) x` is
nonnegative for every `x : Fin s → ℤ` and is zero for some nonzero `x`. Connectedness forces
`s ≥ 1`.

Source: [W. Crawley-Boevey, *Lectures on Representations of Quivers* (§4, Definitions, p. 15, and
Classification, cases (1)–(3), p. 16)][crawley-boevey-quivers]. -/
def IsSimplyLacedAffineDynkin (R : Matrix (Fin s) (Fin s) ℕ) : Prop :=
  R.IsSymm ∧ (∀ i, R i i = 0) ∧ (underlyingSimpleGraph R).Connected ∧
    (∀ x : Fin s → ℤ, 0 ≤ adjacencyQuadraticForm R x) ∧
    ∃ x : Fin s → ℤ, x ≠ 0 ∧ adjacencyQuadraticForm R x = 0

end Matrix
