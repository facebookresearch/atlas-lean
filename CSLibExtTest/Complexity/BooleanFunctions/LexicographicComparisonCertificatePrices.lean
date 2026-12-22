/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.LexicographicComparisonCertificatePrices
public meta import CSLibExt.Complexity.BooleanFunctions.LexicographicComparisonCertificatePrices

open LexPins
#guard prices [((false,true),(9,1)),((false,true),(1,1))] == [10,3]
#guard prices [((true,false),(0,0)),((false,true),(1,1))] == []
