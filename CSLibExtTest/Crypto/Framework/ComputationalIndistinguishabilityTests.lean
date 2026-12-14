/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.ComputationalIndistinguishability

/-! # Tests for computational indistinguishability of distribution ensembles

The input encoding keeps the security parameter and the sample apart, the relation is an
equivalence and passes along a finite chain, and a machine that answers `1` whatever it reads
has gap zero between any two ensembles. The one-step machine follows the one of
`CSLibExtTest/Computability/Machines/Turing/MultiTape/RandomTapeTests.lean`.
-/

open Turing Cslib.Turing Cslib.Turing.RandomTapeTM Cslib.Crypto.Framework MeasureTheory
open scoped ENNReal

namespace CSLibExtTest.ComputationalIndistinguishability

-- The security parameter is written in unary and closed by a zero, then the sample follows.
example : distinguisherInput 2 [false, true] = [true, true, false, false, true] := rfl

example : distinguisherInput 0 [] = [false] := rfl

-- Different parameters give different words, even with the same total length.
example : distinguisherInput 3 [] ≠ distinguisherInput 2 [true] := fun h => by
  have := (distinguisherInput_inj h).1
  omega

-- The sample is recovered too.
example {w w' : List Bool} (h : distinguisherInput 5 w = distinguisherInput 5 w') : w = w' :=
  (distinguisherInput_inj h).2

-- The relation is an equivalence, so it composes in both directions.
example (X : ℕ → PMF (List Bool)) : ComputationallyIndistinguishable X X :=
  ComputationallyIndistinguishable.refl X

example (X Y Z : ℕ → PMF (List Bool)) (hXY : ComputationallyIndistinguishable X Y)
    (hZY : ComputationallyIndistinguishable Z Y) : ComputationallyIndistinguishable X Z :=
  hXY.trans hZY.symm

example : Equivalence ComputationallyIndistinguishable :=
  ComputationallyIndistinguishable.equivalence

-- A chain of fixed length three is the same as two steps of transitivity.
example (F : ℕ → ℕ → PMF (List Bool)) (h : ∀ i < 3, ComputationallyIndistinguishable (F i)
    (F (i + 1))) : ComputationallyIndistinguishable (F 0) (F 3) :=
  ComputationallyIndistinguishable.chain h

-- An empty chain is reflexivity.
example (F : ℕ → ℕ → PMF (List Bool)) : ComputationallyIndistinguishable (F 0) (F 0) :=
  ComputationallyIndistinguishable.chain (m := 0) (fun _ hi => absurd hi (by omega))

-- Ensembles that agree at an index leave every machine no gap there.
example {k s : ℕ} (M : RandomTapeTM k s) (hM : M.IsPPT) (X Y : ℕ → PMF (List Bool)) (n : ℕ)
    (hXY : X n = Y n) : distinguisherGap M hM X Y n = 0 := by
  simp [distinguisherGap, distinguisherBit, hXY, advantage]

-- One transition: emit a bit chosen from the scanned random cell, then halt.
private def single (emit : Option Bool → Option Bool) : RandomTapeTM 0 1 where
  start := 0
  transition _ _ w := ⟨0, fun _ ↦ (none, 0), emit (w 0), none⟩
  readOnly _ _ _ := rfl

private theorem single_time (emit) : (single emit).RunsInTime (fun _ ↦ 1) := by
  intro x r
  rw [run_eq_iterate]; rfl

private theorem single_ppt (emit) : (single emit).IsPPT :=
  ⟨1, by simpa [RunsInTime] using single_time emit⟩

private theorem single_output (emit) (x : List Bool) (r : ℤ → Bool) :
    ((single emit).run x r 1).output = (emit (some (r 0))).toList := by
  rw [run_eq_iterate]
  simp [single, Cslib.Turing.MultiTapeTM.stepWith, Cfg.workTapeSymbols, loadTape]

private theorem outputLaw_const (x : List Bool) :
    (single fun _ ↦ some true).outputLaw (single_ppt _) x = PMF.pure [true] := by
  refine PMF.ext fun y ↦ ?_
  rw [outputLaw_apply _ _ (single_time _)]
  by_cases hy : y = [true]
  · subst hy
    simp [single_output]
  · have hset : {r : ℤ → Bool | ((single fun _ ↦ some true).run x r 1).output = y} = ∅ := by
      ext r
      simp [single_output, Ne.symm hy]
    rw [hset, measure_empty]
    simp [PMF.pure_apply, hy]

-- A machine whose answer ignores what it reads cannot separate any pair of ensembles.
example (X Y : ℕ → PMF (List Bool)) (n : ℕ) :
    distinguisherGap (single fun _ ↦ some true) (single_ppt _) X Y n = 0 := by
  simp [distinguisherGap, distinguisherBit, outputLaw_const, advantage]

end CSLibExtTest.ComputationalIndistinguishability
