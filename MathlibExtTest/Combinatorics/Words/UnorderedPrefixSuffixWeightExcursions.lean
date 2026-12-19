/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.UnorderedPrefixSuffixWeightExcursions
public meta import MathlibExt.Combinatorics.Words.UnorderedPrefixSuffixWeightExcursions

open EndWeights
#guard leaves 0 0 [(true,false),(false,true),(true,false),(false,true)] == 2
#guard read 0 0 [(true,false),(false,true)] == read 0 0 [(false,true),(true,false)]
#guard (family 0 0 [(true,false),(false,true),(true,false),(false,true)]).card == 4
