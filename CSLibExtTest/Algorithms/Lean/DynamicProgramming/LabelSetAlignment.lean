/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.LabelSetAlignment
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.LabelSetAlignment

/-! # Tests for common ordered label refinements -/

namespace Cslib.Algorithms.Lean.LabelSetAlignment.Tests

private def tied : List (Finset Bool) := [{false, true}]
private def splitBlocks : List (Finset Bool) := [{false}, {true}]

-- One tied block versus two singletons: both labels fit the weak refinement.
#guard traceback tied splitBlocks 1 2 == ({false, true} : Finset Bool).val
private theorem tiedPairFeasible : Feasible tied splitBlocks 1 2 {false, true} := by
  unfold Feasible
  decide +kernel

-- On precisely the same blocks, the boxed rule admits a singleton, but no larger set.
private theorem boxedOptimumOne :
    (∃ A : Finset Bool, Feasible tied splitBlocks 1 2 A ∧
    PreservesTies tied splitBlocks A ∧ A.card = 1) ∧
    ∀ A : Finset Bool, PreservesTies tied splitBlocks A → A.card ≤ 1 := by
  constructor
  · refine ⟨{false}, ?_⟩
    unfold Feasible PreservesTies
    decide +kernel
  · intro A hA
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have bad : ¬ position splitBlocks true ≤ position splitBlocks false := by decide +kernel
    cases a <;> cases b <;> try rfl
    · exact (bad ((hA true hb false ha).mp (by decide +kernel))).elim
    · exact (bad ((hA true ha false hb).mp (by decide +kernel))).elim

-- Reversed singleton blocks: the two predecessors tie, and traceback goes north.
#guard traceback splitBlocks splitBlocks.reverse 2 2 == {false}
#guard scoreTable splitBlocks splitBlocks.reverse == [[0,0,0],[0,0,1],[0,1,1]]

-- All IDs in one cell have their full multiplicity, with no repeated output ID.
#guard (traceback tied tied 1 1).Nodup ∧ (traceback tied tied 1 1).card = 2

-- Empty block between matches and labels present on only one side.
#guard traceback ([{0,2}, ∅, {1,3}] : List (Finset ℕ)) [∅,{0},{1,4}] 3 3 ==
  ({0,1} : Finset ℕ).val

-- Empty support, and zero-length prefixes of nonempty inputs.
#guard scoreTable ([∅] : List (Finset Empty)) [∅,∅] == [[0,0,0],[0,0,0]]
example : traceback ([] : List (Finset Empty)) [] 0 0 = 0 := by decide +kernel
example : traceback tied splitBlocks 0 2 = 0 ∧ traceback tied splitBlocks 1 0 = 0 := by
  decide +kernel

-- Column zero uses the default score even beyond the last table row.
example : ((scoreTable tied splitBlocks).getD 7 []).getD 0 0 = 0 :=
  scoreTable_zero_col tied splitBlocks 7
#guard ((scoreTable tied splitBlocks).getD 7 []).getD 0 0 == 0

-- Both support conditions matter even when all within-set comparisons agree.
example : Feasible tied splitBlocks 1 1 {false} := by
  apply PreservesTies.feasible
  · unfold PreservesTies
    decide +kernel
  · decide +kernel

-- A singleton preserves all ties even when its label is absent from the right prefix.
example : PreservesTies tied splitBlocks {true} ∧ ¬ Feasible tied splitBlocks 1 1 {true} := by
  unfold PreservesTies Feasible
  decide +kernel

-- A greatest element is attained, not merely an upper bound on feasible cardinalities.
example : IsGreatest (Finset.card '' {A | Feasible tied splitBlocks 1 2 A}) 2 := by
  have h := isGreatest_feasible_card (S := tied) (P := splitBlocks)
    (by decide +kernel) (by decide +kernel) 1 2 (by decide) (by decide)
  have ht : (((scoreTable tied splitBlocks).getD 1 []).getD 2 0) = 2 := by
    rw [scoreTable_succ tied splitBlocks (i := 0) (j := 1) (by decide) (by decide),
      scoreTable_succ tied splitBlocks (i := 0) (j := 0) (by decide) (by decide),
      scoreTable_zero_row, scoreTable_zero_row, scoreTable_zero_col]
    decide +kernel
  rwa [ht] at h

-- For three labels, digit 0 or 1 is a block index; digit 2 means absent. Generate the
-- blocks from the codes but check order directly on digits, independently of `position`.
private def digit (code a : ℕ) : ℕ := code / 3^a % 3

private def family (code : ℕ) : List (Finset ℕ) :=
  [0,1].map fun k => (Finset.range 3).filter fun a => digit code a = k

private def agreesWithSubsets (x y : ℕ) : Bool := Id.run do
  let S := family x
  let P := family y
  let T := scoreTable S P
  for i in [:3] do
    for j in [:3] do
      let candidates := ([0,1,2] : List ℕ).sublists.filter fun A =>
        A.all fun a => digit x a < i && digit y a < j && A.all fun b =>
          !(digit x a < digit x b && digit y b < digit y a)
      let best := candidates.foldl (fun n A => max n A.length) 0
      let w := traceback S P i j
      unless (T.getD i []).getD j 0 == best && candidates.any (fun A =>
          A.length == best && A.toFinset.val == w) do return false
  return true

-- Every prefix for all 27 × 27 pairs. Equality with an optimal candidate checks actual
-- IDs and multiplicities, not just the reported cardinality.
#guard (List.range 27).all fun x => (List.range 27).all (agreesWithSubsets x)

end Cslib.Algorithms.Lean.LabelSetAlignment.Tests
