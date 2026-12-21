/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KatoPolynomialsForTwentySixGTwoWeights
meta import MathlibExt.NumberTheory.KatoPolynomialsForTwentySixGTwoWeights

#print axioms MetaMathlibExt.satake_polynomials_on_twenty_six_dominant_weights_of_type_g2

open MetaMathlibExt.GrossKato

-- Coroots and the generators.
#guard roots 5 == (3, 2) && root 7 == (0, 1)
#guard mul r1 r1 == one && mul r2 r2 == one && sign r1 == -1 && sign r2 == -1
#guard words 8 == one && mul (words 8) r1 == words 5
-- Dominant weights and comparable pairs in the box.
#guard weights.card == 26 && pairs.card == 345
#guard decide (dom ((15 : Fin 16), (9 : Fin 10))) && !decide (dom ((1 : Fin 16), (0 : Fin 10)))
-- The pair (0,0) ≤ (15,9), its degree bound and the identity term of its argument.
#guard pairAt 25 == (((0 : Fin 16), (0 : Fin 10)), ((15 : Fin 16), (9 : Fin 10)))
#guard height (pairAt 25) == 24 && arg (pairAt 25) one == (15, 9)
#guard extremes 9 == 6 && extremes 18 == 1
