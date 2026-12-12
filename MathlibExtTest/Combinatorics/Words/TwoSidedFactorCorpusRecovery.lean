/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.TwoSidedFactorCorpusRecovery
public meta import MathlibExt.Combinatorics.Words.TwoSidedFactorCorpusRecovery

open FactorCorpus
private def C : List (List Bool) := [[],[true,true],[true]]
#guard total C [true] == 3
#guard total C [] == 6
#guard total C [true,true] == 1
#guard total [[false,true],[false,true]] [true] == 2
#guard total [[false,true],[false,true]] [true,false] == 0
