/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReverseMinkowski.DetFinite
import MathlibExt.NumberTheory.ReverseMinkowski.LatticeMass
import MathlibExt.NumberTheory.ReverseMinkowski.Voronoi

open MathlibExt.GeometryOfNumbers Module
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- The Gaussian mass of a discrete subgroup is finite and at least one.
example (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ} (hs : 0 < s) :
    Summable fun y : L ↦ gaussWeight s (y : E) :=
  summable_gaussWeight L hs

example (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ} (hs : 0 < s) :
    1 ≤ latticeMass s L :=
  one_le_latticeMass L hs

-- Splitting along a primitive sublattice can only increase the Gaussian mass.
example {L L' : Submodule ℤ E} [DiscreteTopology L] (hp : IsPrimitive L L') {s : ℝ}
    (hs : 0 < s) :
    latticeMass s L ≤ latticeMass s L' * latticeMass s (quotLattice L L') :=
  latticeMass_le_mul_quotLattice hp hs

-- Only finitely many determinants of sublattices lie below a bound.
example (L : Submodule ℤ E) [DiscreteTopology L] (D : ℝ) :
    ((fun L' : Submodule ℤ E ↦ latticeDet L') '' {L' | L' ≤ L ∧ latticeDet L' ≤ D}).Finite :=
  finite_latticeDet_le L D

-- Nonzero vectors of a stable lattice have norm at least one.
example {L : Submodule ℤ E} (hL : IsStable L) {y : E} (hyL : y ∈ L) (hy : y ≠ 0) :
    1 ≤ ‖y‖ :=
  one_le_norm_of_isStable hL hyL hy

variable [MeasurableSpace E] [BorelSpace E]

-- The Chung–Dadush–Liu–Peikert bound.
example (L : Submodule ℤ E) {s : ℝ} (hs : 0 < s) :
    latticeMass s L * gaussMass s (voronoiCell L) ≤ 1 :=
  latticeMass_mul_gaussMass_voronoiCell_le L hs

-- The Voronoi cell has the largest Gaussian mass among bodies whose lattice translates pack.
example (L : Submodule ℤ E) [DiscreteTopology L] {K : Set E}
    (hK : MeasureTheory.NullMeasurableSet K)
    (hpack : ∀ y ∈ L, y ≠ 0 → MeasureTheory.volume (K ∩ (y +ᵥ K)) = 0) {s : ℝ} (hs : 0 < s) :
    gaussMass s K ≤ gaussMass s (voronoiCell L) :=
  gaussMass_le_gaussMass_voronoiCell L hK hpack hs
