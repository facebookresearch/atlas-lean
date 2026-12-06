/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Size Ramsey numbers of bounded-degree graphs (Erdős Problem 559)

Erdős Problem 559 (Beck): let `R̂(G)` be the size Ramsey number, the minimal number of edges `m`
such that there is a graph `H` with `m` edges that is Ramsey for `G`. If `G` has `n` vertices and
maximum degree `d`, is `R̂(G) ≪_d n`?

This module re-exports the proved statement from
`MathlibExt.GraphTheory.SizeRamseyBoundedDegreeErdosProblem559`, along with its other import
`Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GraphTheory.SizeRamseyBoundedDegreeErdosProblem559

/-!
Source: T. F. Bloom, Erdős Problems, Problem #559, https://www.erdosproblems.com/559 (status
DISPROVED). UnsolvedMath record UM-30006933 (`EP-559`), dataset ulamai/UnsolvedMath v1.8.0.

`H` is Ramsey for `G` when every red/blue colouring of its edges (red `R ≤ H`, blue `H \ R`) has a
monochromatic copy of `G` (a subgraph, not necessarily induced); hosts are finite graphs on `Fin N`.
`R̂(G) ≪_d n` is `∀ d, ∃ C, R̂(G) ≤ C n` for every graph `G` on `Fin n` of maximum degree at most
`d`. Compared with the formal-conjectures statement `ErdosProblems/559.lean` (equivalent; no code
imported).
-/
