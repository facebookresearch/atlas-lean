/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.BlumMansourHedge
import CSLibExt.MachineLearning.Hedge

/-!
# Tests for Blum–Mansour with Hedge copies

Checks of the construction and of the main theorem on concrete inputs and edge cases: in the first
round every copy proposes the uniform distribution; after all the rounds the copies' weights are
those of Hedge from unit weights (`Cslib.MachineLearning.Hedge.weights`); stationary plays exist;
with one action the bound reads `η T`; and the tuned bound on two actions over two rounds, where
`2 ln 2 ≤ 2`.
-/

namespace CSLibExtTest.MachineLearning.BlumMansourHedge

open Finset Real MathlibExt.GameTheory.Regret Cslib.MachineLearning.BlumMansourHedge

/-- In the first round, Hedge from unit weights plays the uniform distribution on the `N`
actions. -/
example {K : Type*} [Fintype K] [Nonempty K] {T : ℕ} (η : ℝ) (L : Fin T → K → ℝ) (hT : 0 < T)
    (a : K) : hedgePlay η L ⟨0, hT⟩ a = 1 / Fintype.card K := by
  simp [hedgePlay, hedgeWeight, cumLoss_zero]

/-- After all `T` rounds, the weights are those of Hedge from unit weights with the same rate and
losses (`Cslib.MachineLearning.Hedge.weights`), so each copy runs Hedge. -/
example {n T : ℕ} (η : ℝ) (L : Fin T → Fin n → ℝ) (a : Fin n) :
    hedgeWeight η L T a = Cslib.MachineLearning.Hedge.weights η (List.ofFn L) (fun _ ↦ 1) a := by
  rw [Cslib.MachineLearning.Hedge.weights_apply, one_mul, hedgeWeight, cumLoss_horizon,
    Cslib.MachineLearning.Hedge.expertLoss, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Stationary plays of the Hedge copies exist for every rate and every loss sequence in
`[-1, 1]`, by the third part of the main theorem. -/
example {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K] {T : ℕ} (η : ℝ)
    (loss : Fin T → K → ℝ) (hloss : ∀ t a, loss t a ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ p : Fin T → K → ℝ, IsStationaryPlay (copiesPlay η loss p) p :=
  (swapRegret_hedgeCopies_le loss hloss).2.2 η

/-- With one action (`N = 1`, so `N ln N = 0`), the bound reads `η T`. -/
example {T : ℕ} (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (loss : Fin T → Fin 1 → ℝ)
    (hloss : ∀ t a, loss t a ∈ Set.Icc (-1 : ℝ) 1) (p : Fin T → Fin 1 → ℝ)
    (hp : IsStationaryPlay (copiesPlay η loss p) p) (δ : Fin 1 → Fin 1) :
    ∑ t, ∑ a, p t a * loss t a ≤ ∑ t, ∑ i, p t i * loss t (δ i) + η * T := by
  have := (swapRegret_hedgeCopies_le loss hloss).1 η hη0 hη1 p hp δ
  simpa using this

/-- On two actions over two rounds (`2 ln 2 ≤ 2`), the rate `√(ln 2)` gives swap regret at most
`2 √(4 ln 2)`. -/
example (loss : Fin 2 → Fin 2 → ℝ) (hloss : ∀ t a, loss t a ∈ Set.Icc (-1 : ℝ) 1)
    (p : Fin 2 → Fin 2 → ℝ)
    (hp : IsStationaryPlay (copiesPlay (√(2 * log 2 / 2)) loss p) p) :
    swapRegret p loss ≤ 2 * √(2 * 2 * log 2) := by
  have hlog : (2 : ℝ) * log 2 ≤ 2 := by
    have : log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have := (swapRegret_hedgeCopies_le loss hloss).2.1 (by simp) (by simpa using hlog) p
    (by simpa using hp)
  simpa using this

end CSLibExtTest.MachineLearning.BlumMansourHedge
