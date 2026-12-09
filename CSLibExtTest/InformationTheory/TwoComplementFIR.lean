/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationTheory.TwoComplementFIR

/-!
# Tests for two's-complement FIR implementation

Concrete instances exercising decoding, `q = 0` versus `0 < q` rounding,
word steps, the word fold and the output error bound.
-/

namespace CSLibExtTest.InformationTheory.TwoComplementFIR

open _root_.InformationTheory.TwoComplementFIR
open CSLibExt.Algorithms.Numerical.FixedPointFIR

private theorem toInt_3_4 : (3 : BitVec 4).toInt = 3 := by decide

private theorem toInt_2_4 : (2 : BitVec 4).toInt = 2 := by decide

private theorem toInt_0_4 : (0 : BitVec 4).toInt = 0 := by decide

theorem rounded_q0_example :
    (roundedProduct 0 (3 : BitVec 4) (2 : BitVec 4)).toInt = 6
      ∧ stepOverflow 0 (0 : BitVec 4) (3 : BitVec 4) (2 : BitVec 4) = false := by
  have hmain := twoComplementWordsImplementFIR 4 0 (by decide) (by decide)
  obtain ⟨_, _, _, hround, hstep, _, _⟩ := hmain
  have hround_ab := hround (3 : BitVec 4) (2 : BitVec 4)
  obtain ⟨_, _, _, _, hto⟩ := hround_ab
  have ha : ((3 : BitVec 4).toInt) = 3 := toInt_3_4
  have hb : ((2 : BitVec 4).toInt) = 2 := toInt_2_4
  have ha0 : ((0 : BitVec 4).toInt) = 0 := toInt_0_4
  have hto6 : (roundedProduct 0 (3 : BitVec 4) (2 : BitVec 4)).toInt = 6 := by
    rw [hto, ha, hb]
    decide
  have hstep_iff := (hstep (0 : BitVec 4) (3 : BitVec 4)
    (2 : BitVec 4)).1
  have hfits6 : signedFits 4 6 := by unfold signedFits; decide
  have hfits06 : signedFits 4 ((0 : BitVec 4).toInt
      + roundHalfUpShift 0 (((3 : BitVec 4).toInt)
        * ((2 : BitVec 4).toInt))) := by
    rw [ha0, ha, hb]
    unfold signedFits
    decide
  have hno : ¬ stepOverflow 0 (0 : BitVec 4) (3 : BitVec 4)
      (2 : BitVec 4) = true := by
    intro hh
    rw [hstep_iff] at hh
    rcases hh with hh | hh
    · have h6 : roundHalfUpShift 0 (((3 : BitVec 4).toInt)
          * ((2 : BitVec 4).toInt)) = 6 := by
        rw [ha, hb]
        decide
      rw [h6] at hh
      exact hh hfits6
    · exact hh hfits06
  exact ⟨hto6, Bool.eq_false_iff.mpr hno⟩

theorem rounded_qpos_example :
    (roundedProduct 2 (20 : BitVec 8) (10 : BitVec 8)).toInt = 50
      ∧ (wideProduct (20 : BitVec 8) (10 : BitVec 8)).saddOverflow
        (BitVec.ofInt (2 * 8) ((2 : ℤ) ^ (2 - 1))) = false := by
  have hmain := twoComplementWordsImplementFIR 8 2 (by decide) (by decide)
  obtain ⟨_, _, _, hround, _, _, _⟩ := hmain
  have hround_ab := hround (20 : BitVec 8) (10 : BitVec 8)
  obtain ⟨_, _, _, hqpos, hto⟩ := hround_ab
  have ha : ((20 : BitVec 8).toInt) = 20 := by decide
  have hb : ((10 : BitVec 8).toInt) = 10 := by decide
  have hto50 : (roundedProduct 2 (20 : BitVec 8)
      (10 : BitVec 8)).toInt = 50 := by
    rw [hto, ha, hb]
    decide
  have hqpos2 := hqpos (by decide : 0 < 2)
  obtain ⟨_, _, hno, _, _⟩ := hqpos2
  exact ⟨hto50, hno⟩

def hc2 : Fin 2 → BitVec 8 := fun i => if i.val = 0 then 4 else 2

def xc2 : Fin 2 → BitVec 8 := fun i => if i.val = 0 then 6 else 8

theorem fold_clean_example :
    (wordFold 1 (extendWords hc2) (extendWords xc2) 2).2 = false
      ∧ (wordFold 1 (extendWords hc2) (extendWords xc2) 2).1.toInt = 20 := by
  have hmain := twoComplementWordsImplementFIR 8 1 (by decide) (by decide)
  obtain ⟨_, _, _, _, _, hfold, _⟩ := hmain
  have hfold_inst := hfold (extendWords hc2) (extendWords xc2)
  obtain ⟨_, hsecond⟩ := hfold_inst
  have hW2_false : (wordFold 1 (extendWords hc2)
      (extendWords xc2) 2).2 = false := by decide
  have hto := (hsecond 2 hW2_false).1
  have hto20 : (wordFold 1 (extendWords hc2)
      (extendWords xc2) 2).1.toInt = 20 := by
    rw [hto]
    decide
  exact ⟨hW2_false, hto20⟩

def hc_overflow : Fin 1 → BitVec 4 := fun _ => 7

def xc_overflow : Fin 1 → BitVec 4 := fun _ => 7

theorem decode_top_bit_example :
    (-3 : BitVec 4).toInt =
      -(2 : ℤ) ^ (4 - 1) +
        ∑ i : Fin (4 - 1),
          if (-3 : BitVec 4).getLsbD i.val then (2 : ℤ) ^ i.val else 0 := by
  have hmain := twoComplementWordsImplementFIR 4 0 (by decide) (by decide)
  obtain ⟨hdecode, _, _, _, _, _, _⟩ := hmain
  have h := hdecode (-3 : BitVec 4)
  have htop : (-3 : BitVec 4).getLsbD (4 - 1) = true := by decide
  simpa [htop] using h

theorem step_product_overflow_example :
    stepOverflow 0 (0 : BitVec 4) (7 : BitVec 4) (7 : BitVec 4) = true := by
  have hmain := twoComplementWordsImplementFIR 4 0 (by decide) (by decide)
  obtain ⟨_, _, _, _, hstep, _, _⟩ := hmain
  have hiff := (hstep (0 : BitVec 4) (7 : BitVec 4) (7 : BitVec 4)).1
  have ha : ((7 : BitVec 4).toInt) = 7 := by decide
  have hprod : ¬ signedFits 4
      (roundHalfUpShift 0 (((7 : BitVec 4).toInt) * ((7 : BitVec 4).toInt))) := by
    rw [ha]
    unfold signedFits
    decide
  exact hiff.mpr (Or.inl hprod)

theorem step_accum_overflow_example :
    stepOverflow 0 (7 : BitVec 4) (1 : BitVec 4) (1 : BitVec 4) = true := by
  have hmain := twoComplementWordsImplementFIR 4 0 (by decide) (by decide)
  obtain ⟨_, _, _, _, hstep, _, _⟩ := hmain
  have hiff := (hstep (7 : BitVec 4) (1 : BitVec 4) (1 : BitVec 4)).1
  have ha7 : ((7 : BitVec 4).toInt) = 7 := by decide
  have ha1 : ((1 : BitVec 4).toInt) = 1 := by decide
  have hsum : ¬ signedFits 4 (((7 : BitVec 4).toInt) +
      roundHalfUpShift 0 (((1 : BitVec 4).toInt) * ((1 : BitVec 4).toInt))) := by
    rw [ha7, ha1]
    unfold signedFits
    decide
  exact hiff.mpr (Or.inr hsum)

theorem fold_overflow_example :
    (wordFold 0 (extendWords hc_overflow) (extendWords xc_overflow) 1).2 = true ∧
      (firFold 0
        (MathlibExt.Analysis.Numerical.SaturatingRoundHalfUp.signedMinCode 4)
        (MathlibExt.Analysis.Numerical.SaturatingRoundHalfUp.signedMaxCode 4)
        (fun n => ((extendWords hc_overflow n).toInt))
        (fun n => ((extendWords xc_overflow n).toInt)) 1).2 = true := by
  have hmain := twoComplementWordsImplementFIR 4 0 (by decide) (by decide)
  obtain ⟨_, _, _, _, _, hfold, _⟩ := hmain
  have hfold_inst := hfold (extendWords hc_overflow) (extendWords xc_overflow)
  obtain ⟨hflag_all, _⟩ := hfold_inst
  have hW_true : (wordFold 0 (extendWords hc_overflow)
      (extendWords xc_overflow) 1).2 = true := by decide
  have hI_true : (firFold 0
      (MathlibExt.Analysis.Numerical.SaturatingRoundHalfUp.signedMinCode 4)
      (MathlibExt.Analysis.Numerical.SaturatingRoundHalfUp.signedMaxCode 4)
      (fun n => ((extendWords hc_overflow n).toInt))
      (fun n => ((extendWords xc_overflow n).toInt)) 1).2 = true := by
    rw [← hflag_all 1, hW_true]
  exact ⟨hW_true, hI_true⟩

theorem output_clean_example :
    firOverflow 1
      (MathlibExt.Analysis.Numerical.SaturatingRoundHalfUp.signedMinCode 8)
      (MathlibExt.Analysis.Numerical.SaturatingRoundHalfUp.signedMaxCode 8)
      (fun k => (hc2 k).toInt) (fun k => (xc2 k).toInt) = false := by
  have hmain := twoComplementWordsImplementFIR 8 1 (by decide) (by decide)
  obtain ⟨_, _, _, _, _, _, houtput⟩ := hmain
  have hW_false : (wordFold 1 (extendWords hc2) (extendWords xc2) 2).2 = false := by
    decide
  have h := houtput 2 (fun k => decode 1 (hc2 k).toInt)
    (fun k => decode 1 (xc2 k).toInt) hc2 xc2
    (fun k => by simp) (fun k => by simp) hW_false
  exact h.1

end CSLibExtTest.InformationTheory.TwoComplementFIR
