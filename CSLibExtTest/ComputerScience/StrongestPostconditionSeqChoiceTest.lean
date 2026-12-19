/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.StrongestPostconditionSeqChoiceTest

/-!
# Concrete forward-rule tests

## Main results

Examples use `Cslib.StrongestPostcondition.sp_seq_choice_test` to compute the outputs
of increment followed by doubling, their nondeterministic choice, and a test that
accepts one initial state and rejects another.

`CSLibExtTest.ComputerScience.StrongestPostconditionSeqChoiceTest.increment` and
`CSLibExtTest.ComputerScience.StrongestPostconditionSeqChoiceTest.double` are the
transition relations used in these examples.

Source: F. Pfenning, *Weakest Preconditions and Strongest Postconditions*, CMU 15-414,
lecture 11 (2022), §5, "Sequential composition", "Nondeterministic choice" and "Guard",
pp. L11.6–L11.7, <https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf>.
-/

namespace CSLibExtTest.ComputerScience.StrongestPostconditionSeqChoiceTest

open scoped SetRel

private def increment : SetRel Nat Nat := {st | st.2 = st.1 + 1}

private def double : SetRel Nat Nat := {st | st.2 = 2 * st.1}

example : SetRel.image (increment ○ double) {1, 2} = {4, 6} := by
  rw [(Cslib.StrongestPostcondition.sp_seq_choice_test
    increment double {2, 3} {1, 2}).1]
  ext t
  simp [SetRel.mem_image, increment, double]

example : SetRel.image (double ○ increment) {1, 2} = {3, 5} := by
  rw [(Cslib.StrongestPostcondition.sp_seq_choice_test
    double increment {2, 3} {1, 2}).1]
  ext t
  simp [SetRel.mem_image, increment, double]

example : SetRel.image (increment ∪ double) {1, 2} = {2, 3, 4} := by
  rw [(Cslib.StrongestPostcondition.sp_seq_choice_test
    increment double {2, 3} {1, 2}).2.1]
  ext t
  simp [SetRel.mem_image, increment, double, or_assoc, or_left_comm]

example : SetRel.image (Cslib.RelationAlgebra.testSet {2, 3}) {1, 2} = {2} := by
  rw [(Cslib.StrongestPostcondition.sp_seq_choice_test
    increment double {2, 3} {1, 2}).2.2]
  ext t
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | h, hB⟩
    · simp at hB
    · exact h
  · intro h
    exact ⟨Or.inr h, Or.inl h⟩

end CSLibExtTest.ComputerScience.StrongestPostconditionSeqChoiceTest
