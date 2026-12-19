/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeAdicDoubleResidueQuarticTwoLifts

open MetaMathlibExt PadicInt

example : ∃ x : ℤ_[3], toZModPow 2 x = 5 ∧ x^4-7*x^3+2*x^2+2*x+1 = 0 := by
  obtain ⟨a,b,_,_,hb,H⟩ := three_adic_double_residue_quartic_two_lifts
  exact ⟨b,hb,(H b).mpr (Or.inr rfl)⟩

/-- Forward use: every root reduces to `2` or `5` modulo `9`, and none to `8`. -/
example (x : ℤ_[3]) (hx : x^4-7*x^3+2*x^2+2*x+1 = 0) :
    (toZModPow 2 x = 2 ∨ toZModPow 2 x = 5) ∧ toZModPow 2 x ≠ 8 := by
  obtain ⟨a,b,_,ha,hb,H⟩ := three_adic_double_residue_quartic_two_lifts
  rcases (H x).mp hx with rfl|rfl
  · exact ⟨Or.inl ha, by rw [ha]; decide⟩
  · exact ⟨Or.inr hb, by rw [hb]; decide⟩

/-- Forward use: exactly one root reduces to `2` modulo `9`. -/
example : ∃! x : ℤ_[3], x^4-7*x^3+2*x^2+2*x+1 = 0 ∧ toZModPow 2 x = 2 := by
  obtain ⟨a,b,_,ha,hb,H⟩ := three_adic_double_residue_quartic_two_lifts
  refine ⟨a, ⟨(H a).mpr (Or.inl rfl), ha⟩, fun y ⟨hy, my⟩ => ?_⟩
  rcases (H y).mp hy with rfl|rfl
  · rfl
  · exact absurd (my.symm.trans hb) (by decide)

/-- Forward use: exactly one root reduces to `5` modulo `9`. -/
example : ∃! x : ℤ_[3], x^4-7*x^3+2*x^2+2*x+1 = 0 ∧ toZModPow 2 x = 5 := by
  obtain ⟨a,b,_,ha,hb,H⟩ := three_adic_double_residue_quartic_two_lifts
  refine ⟨b, ⟨(H b).mpr (Or.inr rfl), hb⟩, fun y ⟨hy, my⟩ => ?_⟩
  rcases (H y).mp hy with rfl|rfl
  · exact absurd (my.symm.trans ha) (by decide)
  · rfl
