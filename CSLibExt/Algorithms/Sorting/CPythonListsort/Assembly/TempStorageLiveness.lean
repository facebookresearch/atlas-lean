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

/-- For an input slice with at most `PY_LIST_MAX` entries, all of which agree with the
`hasKeyfunc` values mode (`SortSlice.ValuesModeInvariant hasKeyfunc input`), every
temporary-payload access recorded in the trace of the raw top-level evaluator
`listSortImplTraced?` observes live (unreleased) temporary storage, for every comparator and
`reverse` flag. The explicit mode premise is required at this raw boundary. -/
theorem listSortImplTraced_tempPayloadAccessesLive
    (lt : BoolComparator κ) (reverse hasKeyfunc : Bool)
    (input : SortSlice κ ν) (hSize : input.entries.size ≤ PY_LIST_MAX)
    (hMode : SortSlice.ValuesModeInvariant hasKeyfunc input) :
    (listSortImplTraced? lt reverse hasKeyfunc input).trace.tempPayloadAccessesLive := by
  rcases listSortImplTraced_safe lt reverse hasKeyfunc input hSize hMode with
    ⟨result, hSafe⟩
  exact hSafe.traceSafety.tempAccessesLive

/-- For a public input whose slice has at most `PY_LIST_MAX` entries, every temporary-payload
access recorded in the trace of `listSortTraced?` observes live (unreleased) temporary
storage, for every comparator and `reverse` flag. The proof-carrying `ListSortInput` supplies
the values-mode premise of `listSortImplTraced_tempPayloadAccessesLive`. -/
theorem listSortTraced_tempPayloadAccessesLive
    (lt : BoolComparator κ) (reverse : Bool) (input : ListSortInput κ ν)
    (hSize : input.slice.entries.size ≤ PY_LIST_MAX) :
    (listSortTraced? lt reverse input).trace.tempPayloadAccessesLive := by
  rcases listSortTraced_safe lt reverse input hSize with ⟨result, hSafe⟩
  exact hSafe.traceSafety.tempAccessesLive

end CPythonListsort
