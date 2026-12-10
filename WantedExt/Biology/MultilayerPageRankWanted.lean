/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.MultilayerPageRank

/-!
# Local and global PageRank centralities of multilayer networks

This module re-exports, from `Domains.Biology.MultilayerPageRank` along with
its other imports, the MultiCens centrality measures on a multi-tissue gene
network, viewed as a multilayer network with `L` layers (tissues) over `n`
genes, and their proved convergence theorem: each fixed-point equation has a
unique solution, reached by its defining iteration from any starting vector.
-/
