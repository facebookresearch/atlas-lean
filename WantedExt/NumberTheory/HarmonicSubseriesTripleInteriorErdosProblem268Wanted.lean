/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Open sets of harmonic subseries triples (Erdős Problem 268)

Erdős Problem 268: let `X ⊆ ℝ³` be the set of points `(∑_{n ∈ A} 1/n, ∑_{n ∈ A} 1/(n + 1), ∑_{n ∈ A}
1/(n + 2))` as `A ⊆ ℕ` ranges over the infinite sets with `∑_{n ∈ A} 1/n < ∞`. Does `X` contain an
open set?
-/

module

public import MathlibExt.NumberTheory.HarmonicSubseriesTriple
public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! This module re-exports the original declarations from the proved module. -/
