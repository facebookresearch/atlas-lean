/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Cliques in balanced multipartite graphs of large minimum degree (Erdős Problem 1078)

Erdős Problem 1078 (Bollobás, Erdős and Szemerédi): let `G` be an `r`-partite graph with `n`
vertices in each part. If `G` has minimum degree `≥ (r - 3/2 - o(1)) n` then `G` must contain a
`K_r`.

This module re-exports the proved statement, and any definitions that moved with it, from the
module `MultipartiteMinDegreeCliqueErdosProblem1078MultipartiteMinDegreeCliqueWithSlackHolds` of
`MathlibExt.GraphTheory`, along with its other imports `Batteries.Util.ProofWanted` and
`MathlibExt.GraphTheory.MultipartiteMinDegreeCliqueErdosProblem1078`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GraphTheory.MultipartiteMinDegreeCliqueErdosProblem1078
public import MathlibExt.GraphTheory.MultipartiteMinDegreeCliqueErdosProblem1078MultipartiteMinDegreeCliqueWithSlackHolds
