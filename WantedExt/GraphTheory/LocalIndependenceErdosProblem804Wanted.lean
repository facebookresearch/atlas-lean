/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Local versus global independence number (Erdős Problem 804)

Erdős Problem 804 (Erdős and Hajnal): let `f(m, n)` be maximal such that any graph on `n` vertices
in which every induced subgraph on `m` vertices has an independent set of size at least `log n`
contains an independent set of size at least `f(m, n)`. Is `f((log n)², n) ≥ n^{1/2 - o(1)}`? Is
`f((log n)³, n) ≫ (log n)³`?
-/

module

public import MathlibExt.GraphTheory.SquareLogLocalIndependence
