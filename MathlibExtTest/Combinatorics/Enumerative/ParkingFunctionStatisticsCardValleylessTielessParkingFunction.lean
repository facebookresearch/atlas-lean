/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ParkingFunctionStatisticsCardValleylessTielessParkingFunction
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for valleyless-tieless parking-function counts

The theorem gives counts at lengths three, four and five. Concrete words distinguish
parking, ties and valleys, and check that peaks and either monotone direction are allowed.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6 (arXiv:2312.16786).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.ParkingFunctionStatisticsCardValleylessTielessParkingFunction

open MetaMathlibExt

set_option quotPrecheck false in
local notation "NoTies" w:max => ∀ i j, j.val = i.val + 1 → w i ≠ w j

set_option quotPrecheck false in
local notation "NoValleys" w:max =>
  ∀ i j k, j.val = i.val + 1 → k.val = j.val + 1 → ¬ (w j < w i ∧ w j < w k)

set_option quotPrecheck false in
local notation "vtpfSet" n:max =>
  Finset.filter (fun f : Fin n → Fin n => IsParkingFunction n f ∧ (NoTies f) ∧ NoValleys f)
    Finset.univ

example : (vtpfSet 3).card = 6 := by
  have hfine : fineNumber 4 = 6 := by
    norm_num [fineNumber, Finset.sum_range_succ, Nat.choose]
  have h := (card_valleyless_tieless_parkingFunction 3 (by decide)).trans hfine
  exact_mod_cast h

example : (vtpfSet 4).card = 18 := by
  have hfine : fineNumber 5 = 18 := by
    norm_num [fineNumber, Finset.sum_range_succ, Nat.choose]
  have h := (card_valleyless_tieless_parkingFunction 4 (by decide)).trans hfine
  exact_mod_cast h

example : (vtpfSet 5).card = 57 := by
  have hfine : fineNumber 6 = 57 := by
    norm_num [fineNumber, Finset.sum_range_succ, Nat.choose]
  have h := (card_valleyless_tieless_parkingFunction 5 (by decide)).trans hfine
  exact_mod_cast h

example : (![0, 2, 0] : Fin 3 → Fin 3) ∈ vtpfSet 3 := by decide

example : (![0, 1, 2] : Fin 3 → Fin 3) ∈ vtpfSet 3 := by decide

example : (![2, 1, 0] : Fin 3 → Fin 3) ∈ vtpfSet 3 := by decide

example : (NoTies (![1, 2, 1] : Fin 3 → Fin 3)) ∧
    (NoValleys (![1, 2, 1] : Fin 3 → Fin 3)) ∧
    ¬ IsParkingFunction 3 (![1, 2, 1] : Fin 3 → Fin 3) := by decide

example : IsParkingFunction 3 (![0, 0, 1] : Fin 3 → Fin 3) ∧
    (NoValleys (![0, 0, 1] : Fin 3 → Fin 3)) ∧
    ¬ (NoTies (![0, 0, 1] : Fin 3 → Fin 3)) := by decide

example : IsParkingFunction 3 (![1, 0, 1] : Fin 3 → Fin 3) ∧
    (NoTies (![1, 0, 1] : Fin 3 → Fin 3)) ∧
    ¬ (NoValleys (![1, 0, 1] : Fin 3 → Fin 3)) := by decide

end MathlibExtTest.Combinatorics.Enumerative.ParkingFunctionStatisticsCardValleylessTielessParkingFunction
