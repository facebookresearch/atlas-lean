/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.DistinctSeedOneSidedAmplification
public meta import MathlibExt.Complexity.DistinctSeedOneSidedAmplification

open DistinctTrials
#guard (missed {1,3,4} 2 (Finset.range 5)).card == 3
#guard missed {0} 2 (Finset.range 5) == ∅
#guard (missed (∅ : Finset Nat) 0 (Finset.range 0)).card == 1
