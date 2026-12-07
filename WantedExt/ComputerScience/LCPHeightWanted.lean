/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SuffixArray

/-- **Height lemma for LCP arrays.** Let `w` be a finite word over a linearly ordered alphabet.
If the suffixes starting at text positions `i` and `i + 1` have positive suffix-array ranks
`r` and `r'`, respectively, their predecessor LCP heights satisfy `h(i) - 1 ≤ h(i + 1)`.
The rank bounds ensure both text positions are valid. Since `lcpArray` records adjacent pairs,
the predecessor height at rank `r` is its entry `r - 1`. Subtraction is in `ℕ`, so the statement
also includes the case `h(i) = 0`.

Source: T. Kasai, G. Lee, H. Arimura, S. Arikawa and K. Park,
*Linear-Time Longest-Common-Prefix Computation in Suffix Arrays and Its Applications*,
Combinatorial Pattern Matching (CPM 2001), LNCS 2089, Springer, 2001. -/
theorem_wanted predecessor_lcp_sub_one_le {α : Type*} [LinearOrder α] (w : List α)
    (i r r' : ℕ) (hr : r < w.length) (hr' : r' < w.length)
    (hr_pos : 0 < r) (hr'_pos : 0 < r')
    (h_rank : (suffixArray w).getD r 0 = i)
    (h_rank_next : (suffixArray w).getD r' 0 = i + 1) :
    (lcpArray w).getD (r - 1) 0 - 1 ≤ (lcpArray w).getD (r' - 1) 0

end Cslib.Algorithms.Lean.SuffixArray
