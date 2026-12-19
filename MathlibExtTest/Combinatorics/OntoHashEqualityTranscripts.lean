/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OntoHashEqualityTranscripts
import Mathlib.Tactic

/-! # Hash agreement tests conditioned on full occupancy

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, hash families and finite address tables, pp. 64–67. Vadhan describes random hash addresses for dictionary storage. The full-occupancy conditioning and group-equality counts are proved here. -/

open MathlibExt.Combinatorics.OntoHashEqualityTranscripts
namespace OntoHashEqualityTranscriptsTest
-- A single key cannot occupy both buckets in an onto assignment.
example : onto Unit Bool=0 := by
  classical
  unfold onto; rw [Nat.card_eq_fintype_card]
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun f ↦ ?_⟩; obtain ⟨a,ha⟩ := f.property true; obtain ⟨b,hb⟩ := f.property false
  cases a; cases b; simp_all
end OntoHashEqualityTranscriptsTest
