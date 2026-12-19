/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Poset.JumpNumber
meta import MathlibExt.Combinatorics.Poset.JumpNumber

/-! Cuts at jumps are cuts of a list, not arbitrary color classes or a chain cover. -/

namespace FinPoset.JumpNumber.Tests

private abbrev a : Finset ℕ := {0}
private abbrev b : Finset ℕ := {1}
private abbrev c : Finset ℕ := {0,1,2}
private abbrev d : Finset ℕ := {0,1,3}

example : jumps [a,b,c,d] = 2 := by decide
example : jumps [b,a,d,c] = 2 := by decide
example : jumps ([3,2,1] : List ℕ) = 0 := by decide

private def check : IO Unit := do
  unless runs [a,b,c,d] == [[a],[b,c],[d]] do throw (IO.userError "wrong cuts in the extension")
  -- The middle set is comparable to both neighbors, but the ends are incomparable.
  -- Without a linear extension, a raw run need not itself be a chain.
  let zigzag : List (Finset ℕ) := [{0},{0,1},{1}]
  unless runs zigzag == [zigzag] && !(decide (zigzag.Pairwise (· < ·))) do
    throw (IO.userError "an unchecked run is only adjacent-comparable")
  unless runs ([] : List ℕ) == [] && runs ([5] : List ℕ) == [[5]] do
    throw (IO.userError "empty and singleton runs")

#eval check

end FinPoset.JumpNumber.Tests
