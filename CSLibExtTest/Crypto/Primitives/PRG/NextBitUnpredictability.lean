/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Crypto.Primitives.PRG.NextBitUnpredictability

/-! # Tests for next-bit unpredictability

A generator whose output does not depend on its seed is predicted perfectly by a machine that
always guesses `true`, so it is not next-bit unpredictable. The one-step machine follows the
pattern of `CSLibExtTest.RandomTapeTM`.
-/

open Turing Cslib.Turing Cslib.Turing.RandomTapeTM Cslib.Crypto.Framework Cslib.Crypto.PRG
open scoped ENNReal

namespace CSLibExtTest.Crypto.PRG.NextBitUnpredictability

/-- A machine that emits `true` and halts after one transition, whatever its input and random
tape. -/
private def alwaysTrue : RandomTapeTM 0 1 where
  start := 0
  transition _ _ _ := ⟨0, fun _ => (none, 0), some true, none⟩
  readOnly _ _ _ := rfl

private theorem alwaysTrue_time : alwaysTrue.RunsInTime fun _ => 1 := by
  intro x r
  rw [run_eq_iterate]
  rfl

private theorem alwaysTrue_ppt : alwaysTrue.IsPPT :=
  ⟨1, by simpa [RunsInTime] using alwaysTrue_time⟩

private theorem alwaysTrue_output (x : List Bool) (r : ℤ → Bool) :
    (alwaysTrue.run x r 1).output = [true] := by
  rw [run_eq_iterate]
  simp [alwaysTrue, Cslib.Turing.MultiTapeTM.stepWith, loadTape]

private theorem alwaysTrue_outputLaw (x : List Bool) :
    alwaysTrue.outputLaw alwaysTrue_ppt x [true] = 1 := by
  rw [outputLaw_apply _ _ alwaysTrue_time]
  have h : {r : ℤ → Bool | (alwaysTrue.run x r 1).output = [true]} = Set.univ := by
    ext r
    simp [alwaysTrue_output]
  rw [h]
  simp

private theorem alwaysTrue_guess (x : List Bool) (S : Set (List Bool)) (hS : [true] ∈ S) :
    (alwaysTrue.outputLaw alwaysTrue_ppt x).toOuterMeasure S = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff,
    (PMF.apply_eq_one_iff _ [true]).1 (alwaysTrue_outputLaw x)]
  simpa using hS

/-- The generator that ignores its seed and outputs the single bit `true`. -/
private def constGen : (n : ℕ) → (Fin n → Bool) → List Bool := fun _ _ => [true]

/-- The machine that always guesses `true` predicts the constant generator perfectly. -/
private theorem nextBitSucc_constGen (n : ℕ) :
    nextBitSucc constGen alwaysTrue_ppt n 0 = 1 := by
  have hmass : ∀ seed : Fin n → Bool,
      ((alwaysTrue.outputLaw alwaysTrue_ppt
          (predictorInput n 0 ((constGen n seed).take 0))).toOuterMeasure
        {w : List Bool | w.headD false = (constGen n seed).getD 0 false}).toReal = 1 := by
    intro seed
    rw [alwaysTrue_guess _ _ (by simp [constGen])]
    simp
  rw [nextBitSucc]
  simp only [hmass, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  rw [Fintype.card_fun]
  simp

/-- The advantage of that machine against the constant generator is one half at every security
parameter, so the generator is not next-bit unpredictable. -/
private theorem not_isNextBitUnpredictable_constGen :
    ¬ IsNextBitUnpredictable constGen fun _ => 1 := by
  intro h
  have hmax : ∀ n, nextBitMaxAdv constGen alwaysTrue_ppt (fun _ => 1) n = 1 / 2 := by
    intro n
    rw [nextBitMaxAdv]
    simp only [Finset.range_one, Finset.fold_singleton, nextBitAdv, nextBitSucc_constGen]
    norm_num
  have := h alwaysTrue alwaysTrue_ppt
  rw [show nextBitMaxAdv constGen alwaysTrue_ppt (fun _ => 1) = fun _ => (1 : ℝ) / 2 from
    funext hmax] at this
  exact not_negligibleAdv_const (by norm_num) this

/-- With no positions to predict, the largest advantage is zero. -/
private theorem nextBitMaxAdv_of_length_zero (G : (n : ℕ) → (Fin n → Bool) → List Bool)
    (n : ℕ) : nextBitMaxAdv G alwaysTrue_ppt (fun _ => 0) n = 0 := by
  simp [nextBitMaxAdv]

end CSLibExtTest.Crypto.PRG.NextBitUnpredictability
