/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.PosetJumps
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.PosetJumps
import Mathlib.Data.List.Permutation

/-! The ready greedy choice can lose, and the width-minus-one bound can be strict. -/

namespace Cslib.Algorithms.Lean.PosetJumps.Tests

open FinPoset.JumpNumber

private abbrev a : Finset ℕ := {0}
private abbrev b : Finset ℕ := {1}
private abbrev c : Finset ℕ := {0,1,2}
private abbrev d : Finset ℕ := {1,3}
private abbrev e : Finset ℕ := {0,1,3}

-- The two bottom elements must appear first, and the two top elements must appear last.
-- Each pair is an antichain; all extensions have two jumps even though width is two.
example : ∀ l ∈ [a,b,c,e].permutations', l.Pairwise (fun x y => ¬ y < x) → jumps l = 2 := by
  decide

example : jumps [a,b,c,d] = 2 ∧ jumps [b,d,a,c] = 1 := by decide

-- The chain induced on {1,3} skips the ambient intermediate element 2.
example : ¬((1 : ℕ) ⋖ 3) := fun h => h.2 (show 1 < 2 by decide) (show 2 < 3 by decide)

private def check : IO Unit := do
  unless certificate ([3,1] : List ℕ) == (0,[1,3],[[1,3]]) do
    throw (IO.userError "a cover on the supplied elements need not be an ambient cover")
  let (k,l,blocks) := certificate [a,b,c,d]
  unless k == 1 && jumps l == k && blocks.flatten == l && blocks.length == 2 &&
      l.toFinset == {a,b,c,d} do
    throw (IO.userError "the two-chain concatenation beats the greedy list")
  unless (solve [a,b,c,e]).1 == 2 && (solve [a,b,c,e,a]).1 == 2 do
    throw (IO.userError "strict width bound or duplicated input enumeration")
  unless solve ([] : List ℕ) == (0,[]) && solve ([9,0,3] : List ℕ) == (0,[0,3,9]) do
    throw (IO.userError "empty order or chain")
  let A : List (Finset ℕ) := [{0},{1},{2},{3}]
  unless (solve A).1 == 3 do throw (IO.userError "four-element antichain")

#eval check

end Cslib.Algorithms.Lean.PosetJumps.Tests
