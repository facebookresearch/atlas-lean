/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPalindrome.Alignment

/-! Distinct equal values do not justify reusing their positions. -/

namespace Cslib.Algorithms.Lean.CommonPalindrome.TestsAlignment

example (x y : List ℕ) (p : Pos x.length y.length) : ¬Good x y none [p,p] := by
  intro h; have lt := (List.pairwise_cons.mp h.2.1).1 p (.head _)
  exact (lt_irrefl p.1) lt.1

end Cslib.Algorithms.Lean.CommonPalindrome.TestsAlignment
