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

This module re-exports the proved statement from
`MathlibExt.GraphTheory.CliqueFreeEdgeRamseyErdosProblem924`, along with its other import
`Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GraphTheory.CliqueFreeEdgeRamseyErdosProblem924

/-!
Source: T. F. Bloom, Erdős Problems, Problem #924, https://www.erdosproblems.com/924 (status
PROVED). UnsolvedMath record UM-30007091 (`EP-924`), dataset ulamai/UnsolvedMath v1.8.0.

Finite graphs, on `Fin N`. A `k`-colouring of the edges is a function `Sym2 (Fin N) → Fin k` (its
values off the edge set are irrelevant), and a monochromatic `K_l` is an `l`-clique of `G` all of
whose edges have one colour. formal-conjectures has no statement of this problem.
-/
