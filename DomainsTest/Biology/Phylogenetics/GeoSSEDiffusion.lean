/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.GeoSSEDiffusion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for GeoSSE jumps and diffusion coefficients

A two-region dispersal event gives a negative off-diagonal covariance. The split has two
positive daughter increments but is counted at half intensity per orientation. At the boundary,
an endemic lineage can go extinct without adding a lineage in an empty geographic range.
-/

@[expose] public section

open GeoSSE
open scoped NNReal BigOperators

namespace GeoSSETest

private def a : Range Bool := ⟨{false}, by simp⟩
private def b : Range Bool := ⟨{true}, by simp⟩
private def ab : Range Bool := ⟨{false, true}, by simp⟩
private noncomputable def rates : Rates Bool := ⟨fun _ => 5, fun _ => 7, fun _ _ => 3, fun _ => 2⟩
private noncomputable def n : Range Bool → ℝ≥0 := fun _ => 2

private noncomputable def move : Channel (Range Bool) := channel rates n (a, .disperse false true)

example : move.intensity = 6 ∧ move.jump a = -1 ∧ move.jump ab = 1 ∧ move.jump b = 0 := by
  norm_num [move, channel, rates, n, a, b, ab, Subtype.ext_iff, Finset.insert_comm]
  simp (config := {decide := true})

example : countCov (fun _ : Unit => move) a ab = -6 := by
  norm_num [countCov, move, channel, rates, n, a, ab, Subtype.ext_iff, Finset.insert_comm]
  simp (config := {decide := true})

example : (channel rates n (ab, .split {false})).intensity = 2 ∧
    (channel rates n (ab, .split {false})).jump ab = -1 ∧
    (channel rates n (ab, .split {false})).jump a = 1 ∧
    (channel rates n (ab, .split {false})).jump b = 1 := by
  have hs : ({false} : Finset Bool) ⊂ {false, true} := by decide
  have hd : ({false, true} : Finset Bool) \ {false} = {true} := by decide
  norm_num [channel, rates, n, a, b, ab, hs, hd, Subtype.ext_iff, Finset.insert_comm]
  simp (config := {decide := true})

example : (channel rates n (a, .lose false)).jump a = -1 ∧
    (channel rates n (a, .lose false)).jump b = 0 ∧
    (channel rates n (ab, .lose true)).jump a = 1 ∧
    (channel rates n (ab, .speciate false)).jump a = 1 ∧
    (channel rates n (ab, .speciate false)).jump ab = 0 ∧
    (channel rates n (ab, .disperse false true)).intensity = 0 := by
  norm_num [channel, rates, n, a, b, ab, Subtype.ext_iff, Finset.insert_comm]
  simp (config := {decide := true})

private noncomputable def oneState : LivingPopulation Unit := ⟨fun _ => 7, by norm_num⟩

example (μ σ : Unit → ℝ) : frequencyDrift oneState μ (Matrix.diagonal fun i => σ i ^ 2) () = 0 ∧
    frequencyCov oneState (Matrix.diagonal fun i => σ i ^ 2) () () = 0 := by
  obtain ⟨hμ, hC⟩ := frequency_conservation oneState μ (Matrix.diagonal fun i => σ i ^ 2)
  exact ⟨by simpa using hμ, by simpa using hC ()⟩

private noncomputable def transfer : Unit → Channel Bool :=
  fun _ => ⟨2, fun i => if i then 1 else -1⟩

private noncomputable def pair : LivingPopulation Bool := ⟨fun _ => 1, by norm_num⟩

-- A transfer conserves the total count, but diagonalizing its covariance loses half the variance.
example : frequencyCov pair (countCov transfer) false false = 1 / 2 ∧
    frequencyCov pair (Matrix.diagonal fun i => countCov transfer i i) false false = 1 / 4 := by
  norm_num [frequencyCov, Matrix.mul_apply, Matrix.diagonal_apply, countCov, jacobian, frequency,
    total, pair, transfer, Fintype.sum_bool, Function.swap]

private def unitRates (R : Type*) : Rates R := ⟨fun _ => 1, fun _ => 1, fun _ _ => 1, fun _ => 1⟩

private def occupied : Range (Fin 3) := ⟨{0, 1}, by decide⟩

-- Of the four distinct-source/destination pairs from the occupied regions, only two enlarge AB.
example : (∑ k : Fin 3, ∑ l : Fin 3,
      ((channel (unitRates _) (fun _ => 1) (occupied, .disperse k l)).intensity : ℝ)) = 2 ∧
    (∑ k : Fin 3, ∑ l : Fin 3, if k ∈ occupied.val ∧ l ≠ k then (1 : ℝ) else 0) = 4 := by
  norm_num [Fin.sum_univ_succ, channel, occupied, unitRates]
  have two : ∀ k : Fin 3, (Finset.univ.filter (· ≠ k)).card = 2 := by decide
  norm_num [two]

private noncomputable def compatible : Rates Bool :=
  ⟨fun _ => 1, fun _ => 3, fun _ _ => 4, fun _ => 2⟩

-- For w=1, e=3, d=4, b=2, the compatible candidate is the uniform distribution.
example : ∀ i, countDrift (channel compatible (fun _ => (1 / 3 : ℝ).toNNReal)) i = 0 := by
  have h := (twoRegion_full_balance_iff compatible (fun k => by norm_num [compatible])).2.2.mpr
    (by norm_num [compatible])
  norm_num [compatible] at h ⊢
  exact h

private noncomputable def unbalanced : Range Bool → ℝ≥0 := fun i => if i = widespread then 1 else 3

-- At counts (3,3,1), unit rates solve the endemic equations but not the widespread equation.
example : (∀ k, countDrift (channel (unitRates Bool) unbalanced) (endemic k) = 0) ∧
    countDrift (channel (unitRates Bool) unbalanced) widespread = 3 := by
  have he (k : Bool) : unbalanced (endemic k) = 3 := by cases k <;> rfl
  have hw : unbalanced widespread = 1 := by simp [unbalanced]
  obtain ⟨h₁, h₂⟩ := twoRegion_countDrift (unitRates Bool) unbalanced
  constructor
  · intro k
    rw [h₁, he, hw]; norm_num [unitRates]
  · rw [h₂, he, he, hw]; norm_num [unitRates]

-- Finite channel families do not require a finite state type for covariance positivity.
example (c : Bool → Channel ℕ) : (countCov c).PosSemidef := countCov_posSemidef c

end GeoSSETest
