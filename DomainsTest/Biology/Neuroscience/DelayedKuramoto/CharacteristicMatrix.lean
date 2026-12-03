/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.DelayedKuramoto.CharacteristicMatrix
public import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boundary examples for finite fixed-delay Kuramoto networks

Four oscillators of natural frequency one and gain four in two disconnected loopless binary
bidirectional pairs with zero lags have two independent neutral phase modes at common slope one.
In contrast, two oscillators of natural frequency and gain one, with one empty row and one
loopless binary input of fixed lag `π/2`, cannot share an affine solution and matching history.
A singleton with natural frequency zero, unit gain and a unit-lag self-edge tests the broader
finite-network API outside the loopless `N ≥ 2` specialization. At slope zero its actual
characteristic diagonal is `z + 1 − exp(−z)`. No example asserts nonlinear stability.
-/

open Domains.Biology.Neuroscience.DelayedKuramoto
open MathlibExt.Analysis.ODE.DelayInstability Matrix
open scoped NNReal

namespace DelayedKuramotoTest

private def partner : Fin 4 → Fin 4 := ![1, 0, 3, 2]

private def pairs : Network 4 where
  naturalFrequency := 1
  gain := 4
  gain_pos := by norm_num
  incoming i := {partner i}
  lag _ _ := 0

private def leftPair : Fin 4 → ℂ := ![1, 1, 0, 0]
private def rightPair : Fin 4 → ℂ := ![0, 0, 1, 1]

private theorem pairs_solution (b : ℝ) :
    IsSolution pairs.radius pairs.field (Network.inPhase 4 1 b) := by
  apply (pairs.isSolution_inPhase_iff ..).mpr
  intro i
  simp [Network.rowFrequency, pairs]

private theorem pairs_matrix (z : ℂ) : pairs.characteristicMatrix 1 z =
    !![z + 1, -1, 0, 0; -1, z + 1, 0, 0; 0, 0, z + 1, -1; 0, 0, -1, z + 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Network.characteristicMatrix, pairs, partner, diagonal_apply]

private theorem two_neutral_modes :
    IsSolution pairs.radius (pairs.linearField ℂ 1) (expSolution 0 leftPair) ∧
      IsSolution pairs.radius (pairs.linearField ℂ 1) (expSolution 0 rightPair) ∧
      ∀ a b : ℂ, a • leftPair + b • rightPair = 0 → a = 0 ∧ b = 0 := by
  refine ⟨(pairs.isSolution_exp_iff_mulVec ..).mpr ?_, (pairs.isSolution_exp_iff_mulVec ..).mpr ?_,
    ?_⟩
  · rw [pairs_matrix]
    funext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ, leftPair]
  · rw [pairs_matrix]
    funext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ, rightPair]
  · intro a b h
    exact ⟨by simpa [leftPair, rightPair] using congrFun h 0,
      by simpa [leftPair, rightPair] using congrFun h 2⟩

private theorem pairs_determinant (z : ℂ) :
    (pairs.characteristicMatrix 1 z).det = z ^ 2 * (z + 2) ^ 2 := by
  rw [pairs_matrix, det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, det_fin_three, submatrix_apply, Fin.succAbove]
  ring

private noncomputable def oneWay : Network 2 where
  naturalFrequency := 1
  gain := 1
  gain_pos := by norm_num
  incoming i := if i = 0 then ∅ else {0}
  lag _ _ := ⟨Real.pi / 2, by positivity⟩

private theorem oneWay_no_common_slope (Ω b : ℝ) :
    ¬ IsSolution oneWay.radius oneWay.field (Network.inPhase 2 Ω b) := by
  intro h
  have rows := (oneWay.isSolution_inPhase_iff Ω b).mp h
  have hz : Ω = 1 := by simpa [oneWay, Network.rowFrequency] using rows 0
  subst Ω
  have ho := rows 1
  norm_num [oneWay, Network.rowFrequency] at ho
  change Real.sin (Real.pi / 2) = 0 at ho
  simp at ho

private def twoLags : Network 3 where
  naturalFrequency := 0
  gain := 3
  gain_pos := by norm_num
  incoming i := Finset.univ.erase i
  lag _ j := if j = 1 then 1 else 2

private theorem distinct_columns (z : ℂ) :
    twoLags.characteristicMatrix 0 z 0 1 = -Complex.exp (-z) ∧
      twoLags.characteristicMatrix 0 z 0 2 = -Complex.exp (-(2 * z)) := by
  constructor <;> rw [Network.characteristicMatrix_offDiag _ _ _ (by decide)] <;>
    norm_num [twoLags]

private theorem distinct_histories (b t : ℝ) :
    HasFDerivAt twoLags.field (twoLags.linearField ℝ 0)
      (segment twoLags.radius (Network.inPhase 3 0 b) t) :=
  twoLags.hasFDerivAt_field_segment 0 b t

private theorem distinct_mode_test (z : ℂ) :
    (∃ v : Fin 3 → ℂ, v ≠ 0 ∧ IsSolution twoLags.radius (twoLags.linearField ℂ 0)
      (expSolution z v)) ↔ (twoLags.characteristicMatrix 0 z).det = 0 :=
  twoLags.exists_expSolution_iff_det 0 z

private theorem pairs_profile_exists :
    ∃ Ω ∈ Set.Icc (pairs.naturalFrequency - pairs.gain) (pairs.naturalFrequency + pairs.gain),
      ∀ b, IsSolution pairs.radius pairs.field (Network.inPhase 4 Ω b) := by
  apply pairs.exists_inPhase_of_lagProfile (by decide)
  intro i k
  simp [Network.lagProfile, pairs]

private def singletonNet (self : Bool) : Network 1 where
  naturalFrequency := 0
  gain := 1
  gain_pos := by norm_num
  incoming _ := if self then {0} else ∅
  lag _ _ := 1

private theorem singleton_no_input (b : ℝ) :
    IsSolution (singletonNet false).radius (singletonNet false).field (Network.inPhase 1 0 b) := by
  apply ((singletonNet false).isSolution_inPhase_iff ..).mpr
  intro i
  simp [singletonNet, Network.rowFrequency]

private theorem singleton_bound {Ω b : ℝ} (self : Bool)
    (h : IsSolution (singletonNet self).radius (singletonNet self).field (Network.inPhase 1 Ω b)) :
    Ω ∈ Set.Icc (-1 : ℝ) 1 := by
  simpa [singletonNet] using (singletonNet self).frequency_mem_of_solution (by decide) h

private theorem singleton_no_input_diag (z : ℂ) :
    (singletonNet false).characteristicMatrix 0 z 0 0 = z := by
  rw [Network.characteristicMatrix_diag _ _ _ _ (by simp [singletonNet])]
  simp [singletonNet]

private theorem singleton_loop_solution (b : ℝ) :
    IsSolution (singletonNet true).radius (singletonNet true).field (Network.inPhase 1 0 b) := by
  apply ((singletonNet true).isSolution_inPhase_iff ..).mpr
  intro i
  simp [singletonNet, Network.rowFrequency]

private theorem singleton_loop_diag (z : ℂ) :
    (singletonNet true).characteristicMatrix 0 z 0 0 = z + 1 - Complex.exp (-z) := by
  norm_num [Network.characteristicMatrix, singletonNet]

private theorem singleton_loop_not_simple_diag (z : ℂ) :
    (singletonNet true).characteristicMatrix 0 z 0 0 ≠ z + 1 := by
  rw [singleton_loop_diag]
  intro h
  exact Complex.exp_ne_zero _ (by linear_combination -h)

private def singletonClock : (singletonNet true).History ℝ := ⟨fun s _ => (s : ℝ), by fun_prop⟩

private theorem singleton_self_sample :
    (singletonNet true).edgeDiff ℝ 0 0 singletonClock = -1 := by
  norm_num [Network.edgeDiff, singletonNet, Network.lagPoint, singletonClock]

private theorem singleton_self_linear :
    (singletonNet true).linearField ℝ 0 singletonClock 0 = -1 := by
  norm_num [Network.linearField, singletonNet, Network.edgeDiff, Network.lagPoint, singletonClock]

/-- Four oscillators of unit natural frequency and gain four, without self-edges and with
exactly one zero-lag input per row, can have a common affine solution of unit slope whose
linearization has two independent neutral phase modes and determinant `z²(z+2)²`. A witness
is the union of two disconnected bidirectionally coupled pairs. -/
public theorem disconnected_neutral_counterexample :
    ∃ G : Network 4, G.naturalFrequency = 1 ∧ G.gain = 4 ∧ (∀ i j, G.lag i j = 0) ∧
      (∀ i, (G.incoming i).card = 1) ∧ (∀ i, G.incoming i = {![1, 0, 3, 2] i}) ∧
      (∀ b, IsSolution G.radius G.field (Network.inPhase 4 1 b)) ∧
      (∀ z, (G.characteristicMatrix 1 z).det = z ^ 2 * (z + 2) ^ 2) ∧
      ∃ u v : Fin 4 → ℂ, IsSolution G.radius (G.linearField ℂ 1) (expSolution 0 u) ∧
        IsSolution G.radius (G.linearField ℂ 1) (expSolution 0 v) ∧
        ∀ a b : ℂ, a • u + b • v = 0 → a = 0 ∧ b = 0 :=
  ⟨pairs, rfl, rfl, fun _ _ => rfl, fun _ => Finset.card_singleton _, fun _ => rfl,
    pairs_solution, pairs_determinant, leftPair, rightPair, two_neutral_modes⟩

end DelayedKuramotoTest
