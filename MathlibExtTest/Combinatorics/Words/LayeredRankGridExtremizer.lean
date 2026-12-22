/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.LayeredRankGridExtremizer
public meta import MathlibExt.Combinatorics.Words.LayeredRankGridExtremizer

open RankGrid
example : earlier ((0,0):Fin 3 × Fin 2) (0,1) := Or.inr ⟨rfl,by decide⟩
example : smaller ((0,1):Fin 3 × Fin 2) (0,0) := Or.inr ⟨rfl,by decide⟩
example := extremal 3 2 (by decide) (by decide)
