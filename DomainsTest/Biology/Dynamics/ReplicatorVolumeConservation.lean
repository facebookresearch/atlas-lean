/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ReplicatorVolumeConservation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for volume conservation of replicator dynamics

* Rock–paper–scissors, a zero-sum one-population game, is volume conservative.
* The coordination game with payoff matrix `1` on two actions is not: at the origin of
  cumulative-payoff space, where both actions have weight `1/2`, the divergence is `1/2`.
* A two-player polymatrix game with zero diagonal games is volume conservative whatever its
  off-diagonal blocks, here a coordination game between the players.
* A game in which every player has a single action is volume conservative.
* Volume conservation on a nonempty open set gives it everywhere.
-/

namespace DomainsTest.Biology.Dynamics.ReplicatorVolumeConservation

open Domains.Biology.Dynamics.ReplicatorVolumeConservation

/-! ### Rock–paper–scissors -/

private noncomputable def rockPaperScissors : PolymatrixGame Unit fun _ => 2 :=
  ⟨fun _ _ => !![0, -1, 1; 1, 0, -1; -1, 1, 0]⟩

-- Rock–paper–scissors is volume conservative.
example : IsVolumeConservative rockPaperScissors := by
  refine (isVolumeConservative_iff_diagonal_equivZeroSum rockPaperScissors).1.2 fun _ => ?_
  refine ⟨rockPaperScissors.payoffs () (), 0, fun a b => ?_, fun a b => by simp⟩
  fin_cases a <;> fin_cases b <;> simp [rockPaperScissors]

/-! ### A coordination game -/

private noncomputable def coordination : PolymatrixGame Unit fun _ => 1 :=
  ⟨fun _ _ => 1⟩

-- At the origin both actions have weight `1/2`.
private theorem fromCumulative_zero_coordination :
    ∀ a, fromCumulative (0 : CumulativePayoff Unit fun _ => 1) () a = 1 / 2 := by
  have hS : normFactor (0 : CumulativePayoff Unit fun _ => 1) () = 2 := by
    rw [normFactor]
    norm_num
  intro a
  induction a using Fin.cases with
  | zero => rw [fromCumulative_zero, hS]
  | succ k =>
    rw [fromCumulative_succ, hS]
    norm_num

-- The divergence of the coordination game at the origin is `1/2`.
private theorem vectorDivergence_coordination :
    vectorDivergence (cumulativeVectorField coordination) 0 = 1 / 2 := by
  rw [vectorDivergence_cumulativeVectorField]
  simp only [Finset.univ_unique, Finset.sum_singleton, selfLoopDivergence, coordination,
    dotProduct, Matrix.diag_one, Matrix.one_mulVec, Pi.one_apply, mul_one]
  simp only [PUnit.default_eq_unit, fromCumulative_zero_coordination, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

-- The coordination game is not volume conservative.
example : ¬ IsVolumeConservative coordination := fun h => by
  have h0 := h 0
  rw [VolumeConservativeAt, vectorDivergence_coordination] at h0
  norm_num at h0

-- Its diagonal game is not equivalent to a zero-sum game.
example : ¬ EquivalentToZeroSum (coordination.payoffs () ()) := fun h => by
  have := (isVolumeConservative_iff_diagonal_equivZeroSum coordination).1.2 fun _ => h
  have h0 := this 0
  rw [VolumeConservativeAt, vectorDivergence_coordination] at h0
  norm_num at h0

/-! ### Off-diagonal blocks do not matter -/

private noncomputable def twoPlayers : PolymatrixGame (Fin 2) fun _ => 1 :=
  ⟨fun i j => if i = j then 0 else 1⟩

-- With zero diagonal games, the game is volume conservative.
example : IsVolumeConservative twoPlayers :=
  (isVolumeConservative_iff_diagonal_equivZeroSum twoPlayers).1.2 fun i =>
    ⟨0, 0, fun _ _ => by simp, fun a b => by simp [twoPlayers]⟩

/-! ### Players with a single action -/

-- When every player has a single action, the game is volume conservative.
example {V : Type*} [Fintype V] (G : PolymatrixGame V fun _ => 0) : IsVolumeConservative G :=
  (isVolumeConservative_iff_diagonal_equivZeroSum G).1.2 fun i =>
    ⟨0, fun b => G.payoffs i i b b, fun _ _ => by simp, fun a b => by
      rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
      simp⟩

/-! ### Open sets -/

-- Volume conservation on a nonempty open set gives volume conservation everywhere.
example {V : Type*} [Fintype V] {m : V → ℕ} (G : PolymatrixGame V m) {y : CumulativePayoff V m}
    {r : ℝ} (hr : 0 < r) (h : ∀ z ∈ Metric.ball y r, VolumeConservativeAt G z) :
    IsVolumeConservative G :=
  (isVolumeConservative_iff_diagonal_equivZeroSum G).2
    ⟨Metric.ball y r, Metric.isOpen_ball, ⟨y, Metric.mem_ball_self hr⟩, h⟩

end DomainsTest.Biology.Dynamics.ReplicatorVolumeConservation
