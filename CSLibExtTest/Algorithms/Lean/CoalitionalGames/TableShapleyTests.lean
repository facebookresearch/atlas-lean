/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.CoalitionalGames.TableShapley
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

/-! Kernel-checked fixtures for the table algorithm `shapleyTable`: exact rational
runs, their counted events, and the real Shapley value they certify through
`shapleyTable_ret_real` and `shapleyTable_ret_map`. -/

open Finset
open Cslib.Algorithms.Lean.CoalitionalGames
open MathlibExt.GameTheory.ShapleyValue

namespace Cslib.Algorithms.Lean.CoalitionalGames.TableShapleyTests

#check @shapleyTable
#check @shapleyTable_ret
#check @shapleyTable_ret_real
#check @shapleyTable_ret_map
#check @shapleyTable_time
#check @shapleyTable_time_le_sq

/-- The weighted voting table `[q; w]` on three players, over `ℚ`. -/
def votingTable (w : Fin 3 → ℕ) (q : ℕ) (S : Finset (Fin 3)) : ℚ :=
  if q ≤ ∑ j ∈ S, w j then 1 else 0

/-- The weighted voting game `[3; 2, 1, 1]`: `(2/3, 1/6, 1/6)`. -/
example : (shapleyTable (votingTable ![2, 1, 1] 3)).ret = [2 / 3, 1 / 6, 1 / 6] := by
  decide +kernel

/-- Exactly `3 n + 2 + n (2 ^ n + 3 · 2 ^ (n - 1)) = 71` counted events for `n = 3`. -/
example : (shapleyTable (votingTable ![2, 1, 1] 3)).time = 71 := by
  rw [shapleyTable_time]
  norm_num

/-- The same count by running the instrumented program in the kernel. -/
example : (shapleyTable (votingTable ![2, 1, 1] 3)).time = 71 := by
  decide +kernel

/-- `[2^60 + 1; 2^60, 2^60, 1]`: very unequal weights, every player has power `1/3`. -/
example : (shapleyTable (votingTable ![2 ^ 60, 2 ^ 60, 1] (2 ^ 60 + 1))).ret =
    [1 / 3, 1 / 3, 1 / 3] := by
  decide +kernel

/-- A signed two-player table: singleton worths `3` and `-1`, grand worth `2`. -/
def signedTable (S : Finset (Fin 2)) : ℚ :=
  if S = univ then 2 else if S = {0} then 3 else if S = {1} then -1 else 0

example : (shapleyTable signedTable).ret = [3, -1] := by
  decide +kernel

/-- The real game `[3; 2, 1, 1]`, written directly as a coalitional game. -/
noncomputable def capstoneGame : CoopGame (Fin 3) where
  charFun S := by
    classical
    exact if 3 ≤ ∑ j ∈ univ.filter (· ∈ S), (![2, 1, 1] : Fin 3 → ℕ) j then 1 else 0
  empty := by simp

theorem capstoneGame_charFun_coe (T : Finset (Fin 3)) :
    capstoneGame.charFun ↑T = (Rat.castHom ℝ) (votingTable ![2, 1, 1] 3 T) := by
  simp only [capstoneGame, votingTable, Finset.mem_coe, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  split_ifs <;> simp

/-- **The exact rational run certifies the real Shapley value.** The real game
`[3; 2, 1, 1]` has Shapley value `(2/3, 1/6, 1/6)`, derived from the kernel-checked run, the
agreement theorem and the cast homomorphism. -/
example : List.ofFn (shapleyFormula capstoneGame) = [2 / 3, 1 / 6, 1 / 6] := by
  rw [← shapleyTable_ret_real]
  have ht : (fun S : Finset (Fin 3) => capstoneGame.charFun ↑S) =
      fun S => (Rat.castHom ℝ) (votingTable ![2, 1, 1] 3 S) := by
    funext S
    exact capstoneGame_charFun_coe S
  have hq : (shapleyTable (votingTable ![2, 1, 1] 3)).ret = [2 / 3, 1 / 6, 1 / 6] := by
    decide +kernel
  rw [ht, shapleyTable_ret_map, hq]
  simp

/-- The bound `6 L ^ 2 + 2` for the table length `L = 2 ^ n`, at `n = 3`: `71 ≤ 386`. -/
example : (shapleyTable (votingTable ![2, 1, 1] 3)).time ≤ 6 * (2 ^ 3) ^ 2 + 2 :=
  shapleyTable_time_le_sq _

/-- Named count fixture for `n = 0`: `3 * 0 + 2 + 0 = 2` counted events and empty output. -/
theorem emptyTable_count :
    (shapleyTable (fun _ : Finset (Fin 0) => (0 : ℚ))).ret = [] ∧
      (shapleyTable (fun _ : Finset (Fin 0) => (0 : ℚ))).time = 2 := by
  decide +kernel

/-- Named count fixture for `n = 1`: `3 * 1 + 2 + 1 * (2 + 3 * 1) = 10` counted events. -/
def singletonTable (S : Finset (Fin 1)) : ℚ :=
  if S = univ then 7 else 0

theorem singletonTable_count :
    (shapleyTable singletonTable).ret = [7] ∧ (shapleyTable singletonTable).time = 10 := by
  decide +kernel

/-- Named count fixture for `n = 2`: `3 * 2 + 2 + 2 * (4 + 3 * 2) = 28` counted events. -/
theorem signedTable_count : (shapleyTable signedTable).time = 28 := by
  decide +kernel

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Characteristic-2 negative control: for `n = 2`, `(2! : ZMod 2) = 0`, so Lean's `x / 0 = 0`
convention kills every weight and `shapleyTable` returns `[0, 0]` on the nonzero unanimity table. -/
def unanimity2 (K : Type*) [Field K] (S : Finset (Fin 2)) : K :=
  if S = univ then 1 else 0

theorem char2_weight_killed :
    tableWeight (ZMod 2) 2 1 = 0 ∧ tableWeight (ZMod 2) 2 2 = 0 := by
  decide +kernel

theorem char2_shapleyTable_zero :
    (shapleyTable (unanimity2 (ZMod 2))).ret = [0, 0] := by
  decide +kernel

/-- Positive characteristic where `n! ≠ 0`: in `ZMod 5`, `2! = 2` is invertible (`1 / 2 = 3`), so
the two-player unanimity table returns `[3, 3]` and agrees with `tableShapley`. -/
theorem char5_shapleyTable_nonzero :
    (shapleyTable (unanimity2 (ZMod 5))).ret = [3, 3] := by
  decide +kernel

end Cslib.Algorithms.Lean.CoalitionalGames.TableShapleyTests
