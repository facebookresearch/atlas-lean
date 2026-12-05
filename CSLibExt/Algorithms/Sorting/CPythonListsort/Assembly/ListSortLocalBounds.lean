/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Algorithms.Sorting.CPythonListsort.Assembly.ListSortTermination

namespace CPythonListsort

universe u v

variable {κ : Type u} {ν : Type v}

/-- Memory-safety projection for the raw top-level evaluator: if
`input.entries.size ≤ PY_LIST_MAX` and every entry's payload agrees with the
`hasKeyfunc` values mode (`SortSlice.ValuesModeInvariant hasKeyfunc input`), then every
ordinary access recorded in the trace of `listSortImplTraced?` is within the extent
stored on that access event (`allAccessesInBounds`). -/
theorem listSortImplTraced_allAccessesInBounds
    (lt : BoolComparator κ) (reverse hasKeyfunc : Bool)
    (input : SortSlice κ ν) (hSize : input.entries.size ≤ PY_LIST_MAX)
    (hMode : SortSlice.ValuesModeInvariant hasKeyfunc input) :
    (listSortImplTraced? lt reverse hasKeyfunc input).trace.allAccessesInBounds := by
  rcases listSortImplTraced_safe lt reverse hasKeyfunc input hSize hMode with
    ⟨result, hSafe⟩
  exact hSafe.traceSafety.accessesInBounds

/-- Public access-bounds projection: if `input.slice.entries.size ≤ PY_LIST_MAX`, every
ordinary access recorded in the trace of `listSortTraced?` is within the extent stored
on that access event. `ListSortInput` itself carries the values-mode invariant required
by `listSortImplTraced_allAccessesInBounds`. -/
theorem listSortTraced_allAccessesInBounds
    (lt : BoolComparator κ) (reverse : Bool) (input : ListSortInput κ ν)
    (hSize : input.slice.entries.size ≤ PY_LIST_MAX) :
    (listSortTraced? lt reverse input).trace.allAccessesInBounds := by
  rcases listSortTraced_safe lt reverse input hSize with ⟨result, hSafe⟩
  exact hSafe.traceSafety.accessesInBounds

end CPythonListsort
