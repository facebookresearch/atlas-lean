/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OrthogonalRootPairsInTheTwoRankSixteenLattices
meta import MathlibExt.NumberTheory.OrthogonalRootPairsInTheTwoRankSixteenLattices

open MetaMathlibExt.ZagierRoots

#guard vector false 0 = sparse 0 1 false false
#guard dot true 0 0 = 8
#guard dot false 0 1 = 0
#guard common false 0 1 = 12
#guard (neighbors true 0).card = 56
#guard row true 0 28 = 2
#guard atSparse true 0 1 true true = 3

#print axioms MetaMathlibExt.orthogonal_root_pairs_distinguish_the_two_rank_sixteen_lattices
