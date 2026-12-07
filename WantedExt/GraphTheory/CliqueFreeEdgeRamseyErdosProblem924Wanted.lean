/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Graphs without K_{l+1} that are edge-Ramsey for K_l (Erdős Problem 924)

Erdős Problem 924: let `k ≥ 2` and `l ≥ 3`. Is there a graph `G` which contains no `K_{l+1}` such
that every `k`-colouring of the edges of `G` contains a monochromatic copy of `K_l`?

This module re-exports the proved statement, and any definitions that moved with it, from
`MathlibExt.GraphTheory.CliqueFreeEdgeRamseyErdosProblem924`, along with its other import
`Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GraphTheory.CliqueFreeEdgeRamseyErdosProblem924
