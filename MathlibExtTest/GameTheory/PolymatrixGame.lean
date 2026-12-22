/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PolymatrixGame
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for the directed pair costs, symmetry, and the bimatrix special case. -/

namespace MathlibExtTest.GameTheory.PolymatrixGame

open MathlibExt.GameTheory MathlibExt.GameTheory.PolymatrixGame
open Convexity LemkeHowsonWanted

private def threePlayer : PolymatrixGame (Fin 3) (fun _ => Bool) where
  pairCost i j _ a b := (i.val : ℝ) + 10 * (j.val : ℝ) + (if a then 2 else 0) + (if b then 1 else 0)
  strategy_nonempty _ := inferInstance

private def threeProfile (i : Fin 3) : Bool := decide (i = 1)

-- Player 0 incurs 11 and 20 against its two opponents; player 1 incurs 3 and 23.
example : threePlayer.cost 0 threeProfile = 31 ∧ threePlayer.cost 1 threeProfile = 26 := by
  constructor <;> norm_num [cost, threePlayer, threeProfile, Fin.sum_univ_three]

example : ¬ threePlayer.IsSymmetric := by
  intro h
  have h01 := h 0 1 (by decide) (threeProfile 0) (threeProfile 1)
  norm_num [threePlayer, threeProfile] at h01

private def lonePlayer : PolymatrixGame Unit (fun _ => Bool) where
  pairCost i j h := False.elim (h (Subsingleton.elim i j))
  strategy_nonempty _ := inferInstance

example (s : Unit → Bool) : lonePlayer.cost () s = 0 := by
  simp [cost]

private abbrev Actions : Bool → Type
  | false => Bool
  | true => Fin 3

private instance (i : Bool) : Fintype (Actions i) := by
  cases i <;> infer_instance

private def rowCost (a : Actions false) (b : Actions true) : ℝ :=
  (if a then 0 else 2) + (b.val : ℝ)

private def colCost (a : Actions false) (b : Actions true) : ℝ :=
  2 - (b.val : ℝ) + (if a then 3 else 0)

private theorem actionsNonempty (i : Bool) : Nonempty (Actions i) := by
  cases i <;> infer_instance

private def twoProfile : ∀ i, Actions i
  | false => true
  | true => (2 : Fin 3)

private def twoPlayer := ofBimatrix rowCost colCost actionsNonempty

-- The cost convention and the orientation of the rectangular matrices are both observable.
example : twoPlayer.toStrategicGame.cost false twoProfile = 2 ∧
    twoPlayer.toStrategicGame.cost true twoProfile = 3 := by
  constructor <;> norm_num [twoPlayer, twoProfile, rowCost, colCost, Actions]

-- Identical row/column-indexed matrices give a symmetric game, even on distinct strategy types.
example : (ofBimatrix rowCost rowCost actionsNonempty).IsSymmetric := by
  intro i j hij a b
  cases i <;> cases j <;> first | exact (hij rfl).elim | rfl

example : IsBimatrixNash (fun a b => -rowCost a b) (fun a b => -colCost a b)
    (StdSimplex.single (twoProfile false)) (StdSimplex.single (twoProfile true)) := by
  apply (isNash_ofBimatrix_iff rowCost colCost actionsNonempty twoProfile).mp
  rw [StrategicGame.isNash_iff_update_le]
  have hft : false ≠ true := by decide
  have htf : true ≠ false := by decide
  intro i a
  cases i with
  | false =>
    cases a <;> norm_num [toStrategicGame, StrategicGame.ofCost, twoProfile, rowCost, htf]
  | true =>
    fin_cases a <;> norm_num [toStrategicGame, StrategicGame.ofCost, twoProfile, colCost, hft]

end MathlibExtTest.GameTheory.PolymatrixGame
