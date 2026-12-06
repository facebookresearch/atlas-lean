/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Enumerative.ParkingFunctionStatistics

/-! # Regression tests for the valleyless-tieless flick bijection -/

namespace MetaMathlibExt

set_option quotPrecheck false in
local notation "Parks" f:max =>
  ∀ k : Fin 3, k.val + 1 ≤ (Finset.univ.filter fun i => f i ≤ k).card

set_option quotPrecheck false in
local notation "NoTies" f:max => ∀ i j : Fin 3, j.val = i.val + 1 → f i ≠ f j

set_option quotPrecheck false in
local notation "NoValleys" f:max =>
  ∀ i j k : Fin 3, j.val = i.val + 1 → k.val = j.val + 1 → ¬ (f j < f i ∧ f j < f k)

set_option quotPrecheck false in
local notation "NoPeaks" f:max =>
  ∀ i j k : Fin 3, j.val = i.val + 1 → k.val = j.val + 1 → ¬ (f i < f j ∧ f k < f j)

-- Enumerate the source and target independently using the lower-tail parking criterion.
example : (Finset.univ.filter fun f : Fin 3 → Fin 3 =>
    (Parks f) ∧ (NoTies f) ∧ (NoValleys f) ∧ f 0 = 0 ∧ f (Fin.last 2) ≠ 0) =
    {![0, 2, 1], ![0, 1, 2]} := by decide

example : (Finset.univ.filter fun f : Fin 3 → Fin 3 =>
    (Parks f) ∧ (NoTies f) ∧ (NoPeaks f) ∧ f (Fin.last 2) < f 0) =
    {![2, 0, 1], ![2, 1, 0]} := by decide

-- Compute the forward and inverse words by reversing lists, not by modular indexing.
private def flickWord {m : ℕ} (p : Fin m) (f : Fin m → Fin m) : List (Fin m) :=
  ((List.ofFn f).take (p.val + 1)).reverse ++ ((List.ofFn f).drop (p.val + 1)).reverse

example : flickWord 1 ![0, 2, 1] = [2, 0, 1] ∧ flickWord 1 ![2, 0, 1] = [0, 2, 1] := by
  decide

example : flickWord 2 ![0, 1, 2] = [2, 1, 0] ∧ flickWord 2 ![2, 1, 0] = [0, 1, 2] := by
  decide

-- A suffix of length two distinguishes reversing it from leaving it fixed.
example : flickWord 1 ![0, 3, 2, 1] = [3, 0, 1, 2] ∧
    flickWord 1 ![3, 0, 1, 2] = [0, 3, 2, 1] := by decide

-- Client: the public witness acts at both an interior and a last-position peak.
example : ∃ φ : (Fin 3 → Fin 3) → Fin 3 → Fin 3,
    φ ![0, 2, 1] = ![2, 0, 1] ∧ φ ![0, 1, 2] = ![2, 1, 0] := by
  obtain ⟨φ, hφ, _⟩ := valleyless_tieless_flick_bijOn 2
  refine ⟨φ, ?_, ?_⟩
  · let v : Fin 3 → Fin 3 := ![0, 2, 1]
    have hv : (Parks v) ∧ (NoTies v) ∧ NoValleys v := by decide
    have hp : ∀ j : Fin 3, j ≠ 1 → v j < v 1 := by decide
    change φ v = _
    rw [hφ v (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (isParkingFunction_iff_card_filter_le _ _).2 hv.1, hv.2⟩)
      (by decide) (by decide) 1 hp]
    decide
  · let v : Fin 3 → Fin 3 := ![0, 1, 2]
    have hv : (Parks v) ∧ (NoTies v) ∧ NoValleys v := by decide
    have hp : ∀ j : Fin 3, j ≠ 2 → v j < v 2 := by decide
    change φ v = _
    rw [hφ v (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (isParkingFunction_iff_card_filter_le _ _).2 hv.1, hv.2⟩)
      (by decide) (by decide) 2 hp]
    decide

end MetaMathlibExt
