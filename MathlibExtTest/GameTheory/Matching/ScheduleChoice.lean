/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.ScheduleChoiceContracts
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.NormNum

/-! Regression tests for the four-student meet and a continuous real closure. -/

namespace MathlibExtTest.GameTheory.Matching.ScheduleChoice

open Set MathlibExt.GameTheory.Matching.ScheduleChoice
open MathlibExt.GameTheory.Matching.ScheduleChoice.Choice
open MathlibExt.GameTheory.Matching.Contracts

private def ranking : List (Fin 4) := [0, 1, 2, 3]
private def ranked : ChoiceFn (Fin 4) := ChoiceFn.topQ ranking 2
private def asMenu := binaryOffers (Fin 4)
private def encode (S : Finset (Fin 4)) : offerBox (fun _ : Fin 4 => (1 : ℤ)) := asMenu.symm S

private def C : Choice (offerBox (fun _ : Fin 4 => (1 : ℤ))) :=
  (ofContracts ranked (ChoiceFn.topQ_irc (by decide : ranking.Nodup) 2)
    (ChoiceFn.topQ_substitutes ranking 2)).comap asMenu

private theorem choose_encode (S : Finset (Fin 4)) :
    C.choose (encode S) = encode (ranked.choose S) := by
  change asMenu.symm (ranked.choose (asMenu (asMenu.symm S))) = _
  rw [asMenu.apply_symm_apply]
  rfl

private def x : Acceptable C := ⟨encode {0, 2}, by rw [choose_encode]; rfl⟩
private def y : Acceptable C := ⟨encode {1, 2}, by rw [choose_encode]; rfl⟩
private theorem hc : C.HasClosures := integer_hasClosures _ C

private theorem closure_of_menu (S T : Finset (Fin 4)) (a : Acceptable C)
    (ha : a.schedule = encode S) (hT : ranked.choose T = S)
    (hmax : ∀ U, ranked.choose U = S → U ⊆ T) : closure hc a = encode T := by
  apply (closure_isGreatest hc a).unique
  refine ⟨?_, ?_⟩
  · change C.choose (encode T) = a.schedule
    rw [choose_encode, hT, ha]
  · intro z hz
    apply asMenu.le_iff_le.mp
    change asMenu z ⊆ asMenu (asMenu.symm T)
    rw [asMenu.apply_symm_apply]
    apply hmax
    change C.choose z = a.schedule at hz
    have hz' := congrArg asMenu (hz.trans ha)
    change asMenu (asMenu.symm (ranked.choose (asMenu z))) = asMenu (asMenu.symm S) at hz'
    simpa only [asMenu.apply_symm_apply] using hz'

-- Lean's indices 0,1,2,3 represent the student's ranks 1,2,3,4. The
-- closures contain the worse ranked student 4, whom neither x nor y holds.
private theorem xbar : closure hc x = encode {0, 2, 3} := by
  apply closure_of_menu {0, 2} {0, 2, 3} x rfl (by decide)
  decide

private theorem ybar : closure hc y = encode {1, 2, 3} := by
  apply closure_of_menu {1, 2} {1, 2, 3} y rfl (by decide)
  decide

example : letI := C.integerRevealedLattice _
    asMenu (x ⊓ y).schedule = {2, 3} ∧
      asMenu (x.schedule ⊓ y.schedule) = {2} ∧ asMenu (x ⊔ y).schedule = {0, 1} := by
  change asMenu (meet hc x y).schedule = {2, 3} ∧
    asMenu (x.schedule ⊓ y.schedule) = {2} ∧ asMenu (x ⊔ y).schedule = {0, 1}
  have hmeet : encode {0, 2, 3} ⊓ encode {1, 2, 3} = encode {2, 3} := by
    apply asMenu.injective
    simp only [asMenu.map_inf, encode, asMenu.apply_symm_apply]
    decide
  have hsup : x.schedule ⊔ y.schedule = encode {0, 1, 2} := by
    apply asMenu.injective
    change asMenu (encode {0, 2} ⊔ encode {1, 2}) = _
    simp only [asMenu.map_sup, encode, asMenu.apply_symm_apply]
    decide
  refine ⟨?_, ?_, ?_⟩
  · change asMenu (C.choose (closure hc x ⊓ closure hc y)) = _
    rw [xbar, ybar, hmeet, choose_encode]
    rw [encode, asMenu.apply_symm_apply]
    decide
  · change asMenu (encode {0, 2} ⊓ encode {1, 2}) = _
    simp only [asMenu.map_inf, encode, asMenu.apply_symm_apply]
    decide
  · rw [schedule_sup, hsup, choose_encode, encode, asMenu.apply_symm_apply]
    decide

-- The source example describes a filled quota. An underfilled schedule
-- has a different closure: any new listed student would actually be chosen.
example : let a : Acceptable C := ⟨encode {0}, by rw [choose_encode]; rfl⟩
    closure hc a = encode {0} := by
  intro a
  exact closure_of_menu {0} {0} a rfl (by decide) (by decide)

private abbrev RealBox := ↥(offerBox (fun _ : Fin 2 => (1 : ℝ)))

private noncomputable def cap : RealBox := ⟨fun _ => 1 / 2, by constructor <;> intro i <;> norm_num⟩
private def full : RealBox := ⟨fun _ => 1, by constructor <;> intro i <;> norm_num⟩

private noncomputable def capChoice : Choice RealBox where
  choose z := z ⊓ cap
  contractive _ := inf_le_left
  consistent h₁ h₂ := le_antisymm (inf_le_inf_right _ h₂) (le_inf h₁ inf_le_right)
  persistent _ := le_inf inf_le_right (inf_le_left.trans inf_le_right)

private theorem cap_continuous : Continuous capChoice.choose := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).inf
    continuous_const

-- This invokes the compact real-box construction, not the finite one.
-- A rejected increment above the cap is retained in the closure of cap.
example : let a : Acceptable capChoice := ⟨cap, inf_idem cap⟩
    closure (capChoice.real_hasClosures _ cap_continuous) a = full := by
  intro a
  apply (closure_isGreatest (capChoice.real_hasClosures _ cap_continuous) a).unique
  have hb : ∀ z : RealBox, z ≤ full := fun z => z.property.2
  exact ⟨inf_eq_right.mpr (hb cap), fun {_} _ => hb _⟩

private noncomputable def mixed : RealBox :=
  ⟨fun i => if i = 0 then 1 / 4 else 1 / 2, by
    constructor <;> intro i <;> fin_cases i <;> norm_num⟩

private noncomputable def mixedClosure : RealBox :=
  ⟨fun i => if i = 0 then 1 / 4 else 1, by
    constructor <;> intro i <;> fin_cases i <;> norm_num⟩

private noncomputable def aMixed : Acceptable capChoice :=
  ⟨mixed, inf_eq_left.mpr (by
    intro i
    fin_cases i
    · change (1 / 4 : ℝ) ≤ 1 / 2
      norm_num
    · exact le_rfl)⟩

-- The first coordinate is below cap and must stay at 1/4. The second
-- coordinate is saturated, so the same choice is made from the full 1.
example : closure (capChoice.real_hasClosures _ cap_continuous) aMixed = mixedClosure := by
  apply (closure_isGreatest (capChoice.real_hasClosures _ cap_continuous) aMixed).unique
  refine ⟨?_, ?_⟩
  · change capChoice.choose mixedClosure = mixed
    apply Subtype.ext
    funext i
    fin_cases i
    · change min (1 / 4 : ℝ) (1 / 2) = 1 / 4
      norm_num [min_def]
    · change min (1 : ℝ) (1 / 2) = 1 / 2
      norm_num [min_def]
  · intro z hz i
    fin_cases i
    · have hchosen := congrArg (fun s : RealBox => (s : Fin 2 → ℝ) 0)
        (show capChoice.choose z = mixed from hz)
      change min ((z : Fin 2 → ℝ) 0) (1 / 2) = (1 / 4 : ℝ) at hchosen
      change (z : Fin 2 → ℝ) 0 ≤ 1 / 4
      by_contra! h
      exact (ne_of_gt (lt_min h (by norm_num))) hchosen
    · exact z.property.2 1

private noncomputable def small : RealBox :=
  ⟨fun _ => 1 / 4, by constructor <;> intro i <;> norm_num⟩

private theorem small_le_cap : small ≤ cap := by
  intro i
  change (1 / 4 : ℝ) ≤ 1 / 2
  norm_num

private noncomputable def aCap : Acceptable capChoice := ⟨cap, inf_idem cap⟩
private noncomputable def aSmall : Acceptable capChoice := ⟨small, inf_eq_left.mpr small_le_cap⟩

example : letI := capChoice.realRevealedLattice _ cap_continuous
    aCap ⊓ aSmall = aSmall := by
  let := capChoice.realRevealedLattice _ cap_continuous
  have h : aSmall ≤ aCap := by
    rw [revealed_le_iff_choose]
    change capChoice.choose (cap ⊔ small) = cap
    rw [sup_eq_left.mpr small_le_cap]
    exact aCap.fixed
  exact inf_eq_right.mpr h

end MathlibExtTest.GameTheory.Matching.ScheduleChoice
