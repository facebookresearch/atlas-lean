/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.Occurrences

/-!
# Tests for the string-matching occurrences specification
-/

@[expose] public section

set_option autoImplicit false

#check @Cslib.Algorithms.Lean.StringMatching.occurrences
#check @Cslib.Algorithms.Lean.StringMatching.mem_occurrences_iff
#check @Cslib.Algorithms.Lean.StringMatching.mem_occurrences_iff_take_drop
#check @Cslib.Algorithms.Lean.StringMatching.occurrences_pairwise_lt
#check @Cslib.Algorithms.Lean.StringMatching.eq_occurrences_iff
#check @Cslib.Algorithms.Lean.StringMatching.occurrences_nil
#check @Cslib.Algorithms.Lean.StringMatching.occurrences_eq_nil_of_length_lt
#check @Cslib.Algorithms.Lean.StringMatching.head?_occurrences_eq_some_iff
#check @Cslib.Algorithms.Lean.StringMatching.head?_occurrences_eq_none_iff
#check @Cslib.Algorithms.Lean.TimeM.kmpSearch_ret_eq_head?_occurrences
#check @Cslib.Algorithms.Lean.TimeM.kmpSearch_ret_eq_head?_occurrences_and_time_le
#check @Cslib.Algorithms.Lean.TimeM.naiveMatches_ret_eq_occurrences
#check @Cslib.Algorithms.Lean.TimeM.rabinKarpMatches_ret_eq_occurrences
#check @Cslib.Algorithms.Lean.TimeM.boyerMooreMatches_ret_eq_occurrences
#check @Cslib.Algorithms.Lean.StringMatching.finiteAutomatonMatches_ret_eq_occurrences
#check @Cslib.Algorithms.Lean.StringMatching.matchAt_iff_length_le_computeZ
