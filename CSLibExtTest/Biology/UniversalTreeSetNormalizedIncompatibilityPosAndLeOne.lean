/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Biology.UniversalTreeSetNormalizedIncompatibilityPosAndLeOne

/-! # Tests for normalized incompatibility bounds

Concrete instances of `normalizedIncompatibility_pos_and_le_one` on four taxa:
positivity and the upper bound on a non-degenerate split system, and the full
conjunction on the empty system.
-/

namespace CSLibExtTest.Biology.UniversalTreeSetNormalizedIncompatibilityPosAndLeOne

open WantedExt.Biology.UniversalTreeSetWanted

/-- A non-degenerate split on four taxa: `{0, 1}`, whose complement `{2, 3}` is nonempty. -/
private noncomputable def testSplit : Finset (Fin 4) :=
  {⟨0, by decide⟩, ⟨1, by decide⟩}

/-- A non-degenerate split system on four taxa: the singleton `{testSplit}`. -/
private noncomputable def testSystem : Finset (Finset (Fin 4)) := {testSplit}

/-- `testSplit` has both sides nonempty. -/
private theorem testSplit_both_nonempty : testSplit.Nonempty ∧ testSplitᶜ.Nonempty := by
  refine ⟨⟨⟨0, by decide⟩, by simp [testSplit]⟩, ⟨⟨2, by decide⟩, ?_⟩⟩
  rw [Finset.mem_compl]
  simp [testSplit]

/-- Every member of `testSystem` has both sides nonempty. -/
private theorem testSystem_hyp : ∀ A ∈ testSystem, A.Nonempty ∧ Aᶜ.Nonempty := by
  intro A hA
  unfold testSystem at hA
  rw [Finset.mem_singleton] at hA
  subst hA
  exact testSplit_both_nonempty

-- Positivity on a non-degenerate instance.
example : 0 < normalizedIncompatibility 4 testSystem :=
  (normalizedIncompatibility_pos_and_le_one 4 testSystem (by decide) testSystem_hyp).1

-- Upper bound on a non-degenerate instance.
example : normalizedIncompatibility 4 testSystem ≤ 1 :=
  (normalizedIncompatibility_pos_and_le_one 4 testSystem (by decide) testSystem_hyp).2

-- Full conjunction on the empty system.
example : 0 < normalizedIncompatibility 4 ∅ ∧ normalizedIncompatibility 4 ∅ ≤ 1 :=
  normalizedIncompatibility_pos_and_le_one 4 ∅ (by decide) (by simp)

end CSLibExtTest.Biology.UniversalTreeSetNormalizedIncompatibilityPosAndLeOne
