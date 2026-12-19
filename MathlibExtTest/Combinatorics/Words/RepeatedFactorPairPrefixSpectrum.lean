/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.RepeatedFactorPairPrefixSpectrum
public meta import MathlibExt.Combinatorics.Words.RepeatedFactorPairPrefixSpectrum

open FactorPairs
private def t (i : Fin 3) : List Bool := if i=0 then [true,false] else [true]
#guard level Finset.univ t 0 == 3
#guard level Finset.univ t 1 == 3
#guard level Finset.univ t 2 == 0
#guard level (∅ : Finset (Fin 3)) t 0 == 0
#guard level ({0,1} : Finset (Fin 3)) t 1 == 1
