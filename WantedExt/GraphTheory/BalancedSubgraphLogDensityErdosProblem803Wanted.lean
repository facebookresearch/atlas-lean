/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Balanced subgraphs of graphs with `n log n` edges (Erdős Problem 803)

For the prescribed-order question of Erdős Problem 803, call `H` `D`-balanced if its maximum
degree is at most `D`
times its minimum degree. Is it true that for every `m ≥ 1`, if `n` is sufficiently large, any graph
on `n` vertices with at least `n log n` edges contains an `O(1)`-balanced subgraph with `m` vertices
and `≫ m log m` edges (the implied constants absolute)?
-/

module

public import MathlibExt.GraphTheory.BalancedDenseSubgraphs
