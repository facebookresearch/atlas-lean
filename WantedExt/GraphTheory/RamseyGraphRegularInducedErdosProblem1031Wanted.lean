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

This module re-exports the proved statement, and any definitions that moved with it, from
`MathlibExt.GraphTheory.RamseyGraphRegularInducedErdosProblem1031`, along with its other import
`Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GraphTheory.RamseyGraphRegularInducedErdosProblem1031
