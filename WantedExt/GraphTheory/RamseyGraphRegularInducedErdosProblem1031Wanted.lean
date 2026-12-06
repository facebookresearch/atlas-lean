/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Regular induced subgraphs of Ramsey graphs (Erdős Problem 1031)

Erdős Problem 1031 (Erdős, Fajtlowicz and Staton): if `G` is a graph on `n` vertices with no trivial
(empty or complete) induced subgraph on `≥ 10 log n` vertices, must `G` contain an induced
non-trivial regular subgraph on `≫ log n` vertices?

This module re-exports the proved statement from
`MathlibExt.GraphTheory.RamseyGraphRegularInducedErdosProblem1031`, along with its other import
`Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GraphTheory.RamseyGraphRegularInducedErdosProblem1031

/-!
Source: T. F. Bloom, Erdős Problems, Problem #1031, https://www.erdosproblems.com/1031 (status
PROVED). UnsolvedMath record UM-30007136 (`EP-1031`), dataset ulamai/UnsolvedMath v1.8.0.

`log` is the natural logarithm (another base only rescales the constants). The statement is for all
large `n`: for small `n` every graph satisfies the hypothesis while graphs on at most `3` vertices
have no non-trivial regular induced subgraph. Regular means every vertex of the induced subgraph has
the same number of neighbours in it.
-/
