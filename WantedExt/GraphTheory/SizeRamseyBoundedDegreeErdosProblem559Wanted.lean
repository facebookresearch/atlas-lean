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

This module re-exports the proved statement, and the definitions that moved with it, from
`MathlibExt.GraphTheory.SizeRamseyBoundedDegreeErdosProblem559`, along with its other import
`Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GraphTheory.SizeRamseyBoundedDegreeErdosProblem559
