/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleElevenConstruction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Regression tests for the eleven-cycle construction and capacity bound -/

namespace MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

open MathlibExt.Combinatorics.Coding.CycleGraphCode

-- Compute coordinate differences directly on the encoded base data.
private def closeCode (x y : Fin 1331) : Bool :=
  [1, 11, 121].all fun p => ((x.val / p % 11 + 12 - y.val / p % 11) % 11 ≤ 2)

-- 131 = 10 + 11 · 0 + 121 · 1; reversing the digit order changes the word.
example : bpzC11Decode 131 = ![10, 0, 1] := by
  funext i
  rw [bpz_c11_decode_apply]
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
example : bpzC11BaseWords.length = 148 ∧ bpzC11AuxWords.length = 148 ∧
    bpzC11BaseWords.Pairwise (fun x y => closeCode x y = false) ∧
    bpzC11AuxWords.Pairwise (fun x y => closeCode x y = false) := by
  rw [bpz_c11_base_words_eq, bpz_c11_aux_words_eq]
  decide +kernel

-- Each endpoint's closed neighbourhood in the starting code consists of its own parent.
example : bpzC11Ports.length = 3 ∧ (bpzC11Ports.map Prod.fst).Nodup ∧
    bpzC11Ports.all (fun (p, a) => (p != a) &&
      (bpzC11BaseWords.filter (closeCode p) == [p]) &&
      (bpzC11BaseWords.filter (closeCode a) == [p])) = true ∧
    bpzC11Ports.Pairwise (fun p q =>
      closeCode p.1 q.1 = false ∧ closeCode p.1 q.2 = false ∧
      closeCode p.2 q.1 = false ∧ closeCode p.2 q.2 = false) := by
  rw [bpz_c11_ports_eq, bpz_c11_base_words_eq]
  decide +kernel

private def hits (ports : List (Fin 1331 × Fin 1331))
    (f : Fin 1331 × Fin 1331 → Fin 1331) (x : Fin 1331) : Bool :=
  ports.any fun p => closeCode x (f p)

example : (bpzC11AuxWords.filter (hits bpzC11Ports Prod.fst)).length = 3 ∧
    (bpzC11AuxWords.filter (hits bpzC11Ports Prod.snd)).length = 3 ∧
    (bpzC11AuxWords.filter fun x => hits bpzC11Ports Prod.fst x &&
      hits bpzC11Ports Prod.snd x).length = 0 ∧
    (bpzC11AuxWords.filter fun x => !hits bpzC11Ports Prod.fst x &&
      !hits bpzC11Ports Prod.snd x).length = 142 := by
  rw [bpz_c11_aux_words_eq, bpz_c11_ports_eq]
  decide +kernel

-- The square of the small tuple from Example 1: one core pair, two horizontal words
-- and two vertical words. Check the words themselves, not the profile formula.
private def c5Square : Finset (Fin 2 → ZMod 5) :=
  {![2, 2], ![1, 0], ![3, 4], ![4, 1], ![0, 3]}

example : ENNReal.rpow 5 ((2 : ℝ)⁻¹) ≤ shannonCapacityCycle 5 := by
  apply cycleConstruction_implies_lowerBound 5 2 5 (by decide)
  refine ⟨c5Square, ?_, by decide⟩
  rw [isCycleCode_iff_eq_of_confusable]
  decide +kernel

-- Check all four coordinates of the first squaring against the arithmetic in Theorem 1.
example : bpzC11Pi2 = ⟨21913, 852, 21904, 20200⟩ := by
  rw [bpz_c11_pi2_eq]
  decide +kernel

-- Exact decimal size from the profile and product schedule in §3, "The cycle C11".
-- The public computation rule supplies the inputs to the final squaring, not this decimal.
example : bpzC11Pi58.code.toNat =
    (8822217441006320056747696180139337350114195327 * 10 ^ 40 +
      1131549428010250540101885027615571257212) * 10 ^ 40 +
      8940587489665742428394773529899847139897 := by
  rw [bpz_c11_pi58_code_toNat]
  decide +kernel

example : ∃ A : Finset (Fin 174 → ZMod 11), IsCycleCode 11 A ∧ A.card = bpzC11Pi58.code.toNat :=
  bpz2026CycleElevenConstruction

example : ENNReal.rpow (bpzC11Pi58.code.toNat : ENNReal) ((174 : ℝ)⁻¹) ≤ shannonCapacityCycle 11 :=
  bpz2026CycleElevenLowerBound

end MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted
