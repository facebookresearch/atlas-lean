/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.MonotoneCompletionRankSplit
public meta import MathlibExt.Complexity.MonotoneCompletionRankSplit

open UpsetSplit
#guard count ({0,1,2} : Finset Nat) {2} {0} 1 == 1
#guard count ({0,1,2} : Finset Nat) {0} {2} 1 == 0
#guard count (∅ : Finset Nat) ∅ ∅ 0 == 1
