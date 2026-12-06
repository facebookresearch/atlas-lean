/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import MathlibExt.GameTheory.SlowANimGeneralReduction
import MathlibExt.GameTheory.SlowANimReductionCap

open MetaMathlibExt

private abbrev position : Fin 2 → ℕ := ![2, 4]
private abbrev pair : Finset (Fin 2) := Finset.univ

private theorem reduction : slowANimReduction {2} position = ![2, 2] := by
  have reduced (m : ℕ) : SlowANimReduced {2} (fun i => min (position i) m) ↔
      2 * (Finset.univ.sup fun i => min (position i) m) ≤ ∑ i, min (position i) m := by
    rw [slowANimReduced_iff_nirb 2 {2} (by decide) (by decide)]
    rfl
  rw [slowANimReduction_eq_min 2 {2} (by decide) position 2 (by decide) ((reduced 2).mpr (by decide))]
  · decide
  · intro m hm _ hred
    have hsum := (reduced m).mp hred
    have hsup : min (position 1) m ≤ (Finset.univ.sup fun i => min (position i) m) :=
      Finset.le_sup (f := fun i => min (position i) m) (Finset.mem_univ (1 : Fin 2))
    rw [Fin.sum_univ_two] at hsum
    simp only [position, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum hsup
    omega

-- Both boards can spend the two tokens on the shorter stack, but not a third one.
example : SlowANimLegalSeq {2} position [pair, pair] ∧
    SlowANimLegalSeq {2} (slowANimReduction {2} position) [pair, pair] ∧
    ¬ SlowANimLegalSeq {2} position [pair, pair, pair] ∧
    ¬ SlowANimLegalSeq {2} (slowANimReduction {2} position) [pair, pair, pair] := by
  simp only [reduction, slowANimLegalSeq_iff_countP_le (by decide : 0 ∉ ({2} : Finset ℕ))]
  decide

-- Available tokens do not make a singleton move legal when only pairs are allowed.
example : ¬ SlowANimLegalSeq {2} position [{0}] ∧
    ¬ SlowANimLegalSeq {2} (slowANimReduction {2} position) [{0}] := by
  simp only [reduction, slowANimLegalSeq_iff_countP_le (by decide : 0 ∉ ({2} : Finset ℕ))]
  decide

example (ss : List (Finset (Fin 2))) :
    SlowANimLegalSeq {2} (slowANimReduction {2} position) ss ↔ SlowANimLegalSeq {2} position ss :=
  slowANimLegalSeq_reduction_iff 2 {2} (by decide) position ss
