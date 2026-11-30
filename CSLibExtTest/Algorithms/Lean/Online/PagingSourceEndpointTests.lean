/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.PagingSourceEndpoint

/-!
# Paging source endpoint tests

Checks for the paging source endpoint clauses.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Online.PagingSourceEndpoint

open Cslib.Algorithms.Lean.OfflineCaching Cslib.Algorithms.Lean.Online.Paging
  Cslib.Algorithms.Lean.Online.FifoPaging Cslib.Algorithms.Lean.Online.PagingMissAPI

#check @offline_optimum
#check @lru_competitive
#check @fifo_competitive
#check @deterministic_lower_bound
#check @legal_lower_bound
#check @capacity_one

end Cslib.Algorithms.Lean.Online.PagingSourceEndpoint
