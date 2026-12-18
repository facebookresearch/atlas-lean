/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.QaryHadamardComposition
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace QaryHadamardTest
open Cslib.CodingTheory Cslib.CodingTheory.QaryHadamard LinearCode Finset Module

private abbrev F := ZMod 3
private def a : Fin 2 → F := ![1, 2]
private def b : Fin 2 → F := ![1, 0]
private def G := generator F 2

-- This is not just a weight calculation: both nonzero letters have multiplicity three, as
-- does zero. The two different forms agree in three positions and differ at the other six.
example : (∀ c : F, (univ.filter fun x ↦ encode G a x = c).card = 3) ∧
    hammingDist (encode G a) (encode G b) = 6 ∧ encode G a ![1, 1] = 0 := by decide +kernel

-- Using the same array as a check matrix gives dimension seven, not two. The nine-position
-- evaluation code is the row space, whose ternary parameters are [9,2,6].
example : finrank F (code F 2) = 2 ∧ (code F 2).minDist = 6 ∧
    finrank F (ofParityCheck G) = 7 := by
  obtain ⟨_,hd,hm⟩ := parameters F 1
  have hr : G.rank = 2 := by rw [← finrank_ofGenerator]; exact hd
  refine ⟨hd, ?_, ?_⟩
  · simpa [ZMod.card] using hm
  · rw [finrank_ofParityCheck, hr]; decide

end QaryHadamardTest
