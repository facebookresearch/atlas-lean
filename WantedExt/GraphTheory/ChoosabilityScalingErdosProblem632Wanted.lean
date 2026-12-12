/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Scaling `(a, b)`-choosability (Erdős Problem 632)

Erdős Problem 632 (Erdős, Rubin and Taylor): a graph is `(a, b)`-choosable if for any assignment of
a list of `a` colours to each of its vertices there is a subset of `b` colours from each list such
that the subsets of adjacent vertices are disjoint. If `G` is `(a, b)`-choosable, is `G` `(am,
bm)`-choosable for every integer `m ≥ 1`?
-/

module

public import MathlibExt.GraphTheory.ListScalingCounterexample
