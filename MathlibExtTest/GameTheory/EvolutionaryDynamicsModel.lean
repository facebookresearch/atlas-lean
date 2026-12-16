/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EvolutionaryDynamicsModel
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Tests for evolutionary dynamics models of revision protocols

* `(1/2, 1/2)` lies in the simplex of two strategies.
* Under the protocol with every switching rate `1`, the mean dynamic vanishes at `(1/2, 1/2)`, and
  its entries sum to `0` at every state.
* `(1, 0)` is a best response to the payoff `(2, 1)`, also after scaling the payoff by `3` and
  after adding `5` to each entry; `(0, 1)` is not.
* With one strategy, every protocol is Nash stationary, and the zero storage and dissipation
  functions make it `δ`-passive.
* With two strategies, the protocol with every switching rate `0` is not Nash stationary.
-/

namespace MathlibExtTest.GameTheory.EvolutionaryDynamicsModel

open MathlibExt.Analysis.Convex.ConstrainedOptimization
open MathlibExt.GameTheory.EvolutionaryDynamicsModel

/-- `(1/2, 1/2)` lies in the simplex of two strategies. -/
example : ![(1 / 2 : ℝ), 1 / 2] ∈ simplex 2 :=
  ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

/-- Under the protocol with every switching rate `1`, the mean dynamic vanishes at `(1/2, 1/2)`. -/
example (p : Fin 2 → ℝ) : meanDynamic (fun _ _ _ _ => (1 : ℝ)) ![1 / 2, 1 / 2] p = 0 := by
  ext i
  rw [meanDynamic_eq]
  fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num

/-- The entries of the mean dynamic sum to `0`. -/
example (x p : Fin 3 → ℝ) : ∑ i, meanDynamic (fun _ _ _ _ => (1 : ℝ)) x p i = 0 :=
  sum_meanDynamic x p

/-- `(1, 0)` is a best response to the payoff `(2, 1)`. -/
example : ![(1 : ℝ), 0] ∈ bestResponses ![2, 1] := by
  refine mem_bestResponses_iff.2 ⟨⟨fun i => by fin_cases i <;> norm_num, by
    simp [Fin.sum_univ_two]⟩, fun i hi j => ?_⟩
  fin_cases i
  · fin_cases j <;> norm_num
  · simp at hi

/-- `(1, 0)` stays a best response after scaling the payoff `(2, 1)` by `3` and after adding `5`
to each entry. -/
example : ![(1 : ℝ), 0] ∈ bestResponses ((3 : ℝ) • ![2, 1]) ∧
    ![(1 : ℝ), 0] ∈ bestResponses (![(2 : ℝ), 1] + fun _ => 5) := by
  have h : ![(1 : ℝ), 0] ∈ bestResponses ![2, 1] := by
    refine mem_bestResponses_iff.2 ⟨⟨fun i => by fin_cases i <;> norm_num, by
      simp [Fin.sum_univ_two]⟩, fun i hi j => ?_⟩
    fin_cases i
    · fin_cases j <;> norm_num
    · simp at hi
  exact ⟨by rw [bestResponses_smul (by norm_num)]; exact h,
    by rw [bestResponses_add_const]; exact h⟩

/-- `(0, 1)` is not a best response to the payoff `(2, 1)`. -/
example : ![(0 : ℝ), 1] ∉ bestResponses ![2, 1] := by
  intro h
  have := (mem_bestResponses_iff.1 h).2 1 (by norm_num) 0
  norm_num at this

-- With one strategy, the mean dynamic of every protocol vanishes.
theorem meanDynamic_fin_one (T : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 1 → Fin 1 → ℝ)
    (x p : Fin 1 → ℝ) : meanDynamic T x p = 0 := by
  ext i
  fin_cases i
  simp [meanDynamic]

/-- With one strategy, every protocol is Nash stationary. -/
example (T : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 1 → Fin 1 → ℝ) : IsNashStationary T := by
  intro x hx p
  rw [meanDynamic_fin_one]
  refine ⟨fun _ => mem_bestResponses_iff.2 ⟨hx, fun i _ j => ?_⟩, fun _ => rfl⟩
  fin_cases i; fin_cases j; exact le_rfl

/-- With one strategy, the zero storage and dissipation functions make every protocol
`δ`-passive. -/
example (T : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 1 → Fin 1 → ℝ) :
    IsDeltaPassive T (fun _ => 0) (fun _ => 0) where
  storage_nonneg _ _ _ := le_rfl
  dissipation_nonneg _ _ _ := le_rfl
  exists_hasFDerivWithinAt x _ p :=
    ⟨0, hasFDerivWithinAt_const _ _ _, fun u => by simp [meanDynamic_fin_one]⟩
  lipschitzOnWith _ := ⟨0, (LipschitzWith.const 0).lipschitzOnWith⟩
  storage_eq_zero_iff x _ p := by simp [meanDynamic_fin_one]
  dissipation_eq_zero_iff x _ p := by simp [meanDynamic_fin_one]

/-- With two strategies, the protocol with every switching rate `0` is not Nash stationary: its
mean dynamic vanishes at `(1, 0)`, which is not a best response to the payoff `(0, 1)`. -/
example : ¬ IsNashStationary
    (fun _ _ _ _ => (0 : ℝ) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ) := by
  intro h
  have hx : ![(1 : ℝ), 0] ∈ simplex 2 :=
    ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩
  have h0 : meanDynamic (fun _ _ _ _ => (0 : ℝ)) ![(1 : ℝ), 0] ![0, 1] = 0 := by
    ext i
    simp [meanDynamic]
  have hb := (h _ hx ![0, 1]).1 h0
  have := (mem_bestResponses_iff.1 hb).2 0 (by norm_num) 1
  norm_num at this

end MathlibExtTest.GameTheory.EvolutionaryDynamicsModel
