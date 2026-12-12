/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.SubsequenceDeckThinningIdentity
public meta import MathlibExt.Combinatorics.Words.SubsequenceDeckThinningIdentity

open DeckThin
private def w (i : Fin 4) := decide (i.val=3)
#guard mult w Finset.univ 2 [false,false] == 3
#guard mult w Finset.univ 1 [true] == 1
#guard mult w Finset.univ 0 [] == 1
#guard (∑ K ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,mult w K 1 [false]) == 9
