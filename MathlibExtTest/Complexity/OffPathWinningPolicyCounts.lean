/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.OffPathWinningPolicyCounts
public meta import MathlibExt.Complexity.OffPathWinningPolicyCounts

open PolicyCensus Game
#guard stats (pick (leaf true) (pick (leaf false) (leaf false))) == (4,2,true)
#guard stats (test (leaf false) (pick (leaf true) (leaf true))) == (2,0,false)
