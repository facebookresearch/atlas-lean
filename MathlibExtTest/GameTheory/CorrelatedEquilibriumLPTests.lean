/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.CorrelatedEquilibriumLPTests
import Mathlib.Tactic

/-! Uniqueness, simultaneous positivity, and incompatible support requests. -/

open MathlibExt.GameTheory.CorrelatedEquilibrium MathlibExt.GameTheory.CorrelatedEquilibrium.LPTests
open Finset

namespace MathlibExtTest.GameTheory.CorrelatedEquilibriumLPTests

private abbrev P := Unit → Bool
private def onP : P := fun _ => true
private def offP : P := fun _ => false
private def pay (_ : Unit) (s : P) : ℚ := if s () then 7 else 2
private abbrev c (i : Unit) (s : P) : ℝ := -(pay i s : ℝ)

private theorem sum_profiles (f : P → ℝ) : ∑ s, f s = f onP + f offP := by
  rw [← (Equiv.funUnique Unit Bool).symm.sum_comp f, Fintype.sum_bool]
  rfl

private theorem forced {p : P → ℝ} (h : IsCorrelatedEq c p 0) : p onP = 1 ∧ p offP = 0 := by
  have hg := h.2 () false true
  rw [sum_profiles] at hg
  norm_num [switchGain, onP, offP, pay, c] at hg
  have hn := h.1.1 offP
  have ht := h.1.2
  rw [sum_profiles] at ht
  change p offP * 5 ≤ 0 at hg
  constructor <;> linarith

-- With a strictly better action there is a unique CE, hence every coordinate range collapses.
example : ∀ s, coordinateValue pay (true,s) = -coordinateValue pay (false,s) := by
  apply (uniqueness_coordinate_test pay).1.mp
  have hce : IsCorrelatedEq c (fun s => if s = onP then 1 else 0) 0 := by
    apply isCorrelatedEq_dirac
    intro i a
    cases i; cases a <;> norm_num [pay, c, onP]
  refine ⟨_, hce, fun p hp => funext fun s => ?_⟩
  have hs : s = onP ∨ s = offP := by
    cases he : s ()
    · exact Or.inr (funext fun j => by cases j; exact he)
    · exact Or.inl (funext fun j => by cases j; exact he)
  rcases hs with rfl | rfl
  · simpa using (forced hp).1
  · simpa [show offP ≠ onP from fun he => Bool.noConfusion (congrFun he ())] using (forced hp).2

-- Both recommendations can receive positive mass in one CE of an indifferent game. The
-- largest common lower bound is one half, although either coordinate alone can reach one.
private def flat (_ : Unit) (_ : P) : ℚ := 0

example : IsGreatest (margins flat univ {{onP}, {offP}}) (1 / 2) := by
  constructor
  · refine ⟨fun _ => 1/2, ?_, by simp, by norm_num, ?_⟩
    · refine ⟨fun _ => by norm_num, ?_, ?_⟩
      · rw [sum_profiles]; norm_num
      · intro i a b; simp [flat]
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · simp
      · rcases mem_singleton.mp he with rfl; simp
  · rintro t ⟨p, hp, -, -, ht⟩
    have h₁ : t ≤ p onP := by simpa using ht {onP} (by simp)
    have h₂ : t ≤ p offP := by simpa using ht {offP} (by simp)
    have hsum := hp.2.1
    rw [sum_profiles] at hsum
    linarith

-- Distinct point masses in the indifferent game must be distinguished by a coordinate query.
example : ¬ ∀ s, coordinateValue flat (true,s) = -coordinateValue flat (false,s) := by
  intro he
  have hu := (uniqueness_coordinate_test flat).1.mpr he
  have hd (a : P) : IsCorrelatedEq (fun i s => -(flat i s : ℝ)) (fun s => if s = a then 1 else 0) 0 :=
    isCorrelatedEq_dirac (by intro _ _; rfl)
  have hdif : onP ≠ offP := fun h => Bool.noConfusion (congrFun h ())
  have h := congrFun (hu.unique (hd onP) (hd offP)) onP
  simp [hdif] at h

-- The empty allowed set cannot support a distribution, even with no required events.
example : margins pay ∅ ∅ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro t ⟨p, hp, hz, -, -⟩
  have h0 : p = 0 := funext fun s => hz s (by simp)
  have ht := hp.2.1
  simp [h0] at ht

#print axioms MathlibExt.GameTheory.CorrelatedEquilibrium.LPTests.uniqueness_coordinate_test
#print axioms MathlibExt.GameTheory.CorrelatedEquilibrium.LPTests.profile_support_test

end MathlibExtTest.GameTheory.CorrelatedEquilibriumLPTests
