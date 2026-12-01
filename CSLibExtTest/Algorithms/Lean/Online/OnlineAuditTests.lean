/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.OnlineAudit
public meta import CSLibExt.Algorithms.Lean.Online.OnlineAudit

/-!
# Tests for the index of classic competitive results
-/

@[expose] public section

set_option autoImplicit false

#check @Cslib.Algorithms.Lean.Online.CompetitiveFramework.pagingProblem
#check @Cslib.Algorithms.Lean.Online.CompetitiveFramework.lruStrategy
#check @Cslib.Algorithms.Lean.Online.CompetitiveFramework.run_lruStrategy
#check @Cslib.Algorithms.Lean.Online.CompetitiveFramework.algCost_lruStrategy
#check @Cslib.Algorithms.Lean.Online.CompetitiveFramework.lruStrategy_feasible
#check @Cslib.Algorithms.Lean.Online.CompetitiveFramework.paging_optCost
#check @Cslib.Algorithms.Lean.Online.CompetitiveFramework.lruStrategy_competitive
