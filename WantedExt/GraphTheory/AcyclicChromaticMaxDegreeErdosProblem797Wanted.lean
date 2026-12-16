/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Acyclic chromatic number and maximum degree (Erdős Problem 797)

Erdős Problem 797: let `f(d)` be the maximal acyclic chromatic number of a graph with maximum degree
`d` (the least number of colors of a proper coloring with no cycle using only two colors). Estimate
`f(d)`. In particular, is `f(d) = o(d²)`?
-/

module

public import MathlibExt.GraphTheory.AcyclicColoringSubquadratic
