/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# N lines in R³ have Θ(N^{3/2}) joints at most (AIM additive combinatorics, Problem 3.13)

AIM workshop Recent trends in additive combinatorics, Problem 3.13 (T. Tao): take `n` lines in `ℝ³`.
Define a joint to be a point with three lines passing through it that are not coplanar. How many
joints can there be? Remark: it is known that there are at least `n^{3/2}`, and a trivial upper
bound is `n²`.

This module re-exports the proved statement, and the definitions that moved with it, from
`MathlibExt.Geometry.JointsThreeHalvesAIMCombinatoricsProblem250`, along with its other import
`Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.JointsThreeHalvesAIMCombinatoricsProblem250
