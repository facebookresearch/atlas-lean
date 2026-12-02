/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Subset sums in every progression without completeness (Erdős Problem 253)

Erdős Problem 253: let `1 ≤ a₁ < a₂ < ⋯` be integers with `aᵢ₊₁ / aᵢ → 1`. If every infinite
arithmetic progression contains infinitely many sums of distinct `aᵢ`, then every sufficiently large
integer is a sum of distinct `aᵢ`.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.NumberTheory.SubsetSumsProgressionsCounterexample

/-!
The two definitions and the proof refuting Erdős Problem 253 are in the publicly imported
`MathlibExt.NumberTheory.SubsetSumsProgressionsCounterexample` module. Their names and
statements are unchanged.
-/
