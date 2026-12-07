/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ReplicatorExpStep

/-! Tests for the exponential fitness step: a hand computation from the definition, equal fitness
and an absent strategy (boundary), the unnormalized Hedge weights leaving the simplex (so the
normalization is needed), the derivative and its scaling at a concrete state, the constant-fitness
step agreeing with the logistic solution, the state-dependent semigroup counterexample, and one
step against the exact solution. -/

open Real

namespace DomainsTest.Biology.Dynamics.ReplicatorExpStep

open MathlibExt.Biology.Dynamics.Replicator
open Domains.Biology.Dynamics.ReplicatorField Domains.Biology.Dynamics.ReplicatorExpStep
open Domains.Biology.Dynamics.ReplicatorExpStep.ExpStepCounterexample

/-- Hand computation from the definition: with step `log 3`, the uniform state and the
counterexample fitness (`2 p₀` versus `0`), strategy `0` gets weight `3/2` against `1/2`, so
probability `3/4`. -/
example : expStep fitness (log 3) half 0 = 3 / 4 := by
  rw [expStep_apply_zero]
  simp only [half, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show log 3 * (2 * (1 / 2 : ℝ)) = log 3 by ring, exp_log (by norm_num)]
  norm_num

/-- The same value read through the Hedge update and total weight directly. -/
example : Cslib.MachineLearning.Hedge.update (log 3) half (fun j => -fitness half j) 0 = 3 / 2 := by
  simp only [Cslib.MachineLearning.Hedge.update, fitness, half, Matrix.cons_val_zero, ↓reduceIte]
  rw [show -log 3 * -(2 * (1 / 2 : ℝ)) = log 3 by ring, exp_log (by norm_num)]
  norm_num

/-- **The normalization matters.** The unnormalized Hedge weights from the uniform state have
total `2`, so they are not a point of the simplex. -/
example : Cslib.MachineLearning.Hedge.total
    (Cslib.MachineLearning.Hedge.update (log 3) half fun j => -fitness half j) = 2 := by
  simp only [Cslib.MachineLearning.Hedge.total, Cslib.MachineLearning.Hedge.update,
    Fin.sum_univ_two, fitness, half, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
  rw [show -log 3 * -(2 * (1 / 2 : ℝ)) = log 3 by ring, exp_log (by norm_num)]
  norm_num

/-- A three-strategy state with an absent strategy. -/
noncomputable def edge : Fin 3 → ℝ := ![0, 1 / 3, 2 / 3]

theorem edge_mem : (∀ i, 0 ≤ edge i) ∧ ∑ i, edge i = 1 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [edge]
  · norm_num [edge, Fin.sum_univ_three]

/-- A nonconstant fitness on three strategies. -/
noncomputable def fit3 (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![p 1, 5 * p 2, -1]

/-- **Boundary.** The absent strategy stays absent for every step size, of either sign. -/
example (η : ℝ) : expStep fit3 η edge 0 = 0 :=
  (expStep_eq_zero_iff fit3 η edge_mem 0).2 rfl

/-- **Boundary.** Present strategies stay present. -/
example (η : ℝ) : 0 < expStep fit3 η edge 2 :=
  (expStep_pos_iff fit3 η edge_mem 2).2 (by norm_num [edge])

/-- **Unequal reweighting.** At `(0, 1/3, 2/3)` the fitnesses are `(1/3, 10/3, -1)`; with step
`η = (3/13) log 2` the two present strategies get equal weight, `(1/3) 2^{10/13} = (2/3) 2^{-3/13}`,
so the step lands on `(0, 1/2, 1/2)`. -/
example : expStep fit3 (3 / 13 * log 2) edge = ![0, 1 / 2, 1 / 2] := by
  have hf : fit3 ![0, 1 / 3, 2 / 3] = ![1 / 3, 10 / 3, -1] := by
    funext i
    fin_cases i <;> norm_num [fit3]
  have key : exp (3 / 13 * log 2 * (10 / 3)) = 2 * exp (3 / 13 * log 2 * -1) := by
    rw [show 3 / 13 * log 2 * (10 / 3) = log 2 + 3 / 13 * log 2 * -1 by ring, exp_add,
      exp_log (by norm_num)]
  have hpos := exp_pos (3 / 13 * log 2 * -1)
  funext i
  fin_cases i <;>
    simp only [expStep_apply, hf, Fin.sum_univ_three, edge, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    rw [key] <;> field_simp <;> ring

/-- **Equal fitness.** When all strategies have fitness `7` at the state, the step is the
identity. -/
example (η : ℝ) : expStep (fun _ _ => (7 : ℝ)) η edge = edge :=
  expStep_of_fitness_eq _ η edge_mem fun _ => rfl

/-- The replicator field of the counterexample at the uniform state: `(1/4, -1/4)`. -/
example : field fitness half 0 = 1 / 4 ∧ field fitness half 1 = -(1 / 4) := by
  rw [field_zero, field_one]
  norm_num [half]

/-- **Derivative at zero.** The step's derivative at `η = 0` is the field, `1/4`. -/
example : HasDerivAt (fun η => expStep fitness η half 0) (1 / 4) 0 := by
  have h := hasDerivAt_expStep fitness half_mem 0
  rwa [field_zero, show 2 * half 0 ^ 2 * (1 - half 0) = 1 / 4 by norm_num [half]] at h

/-- **Scaling.** With `η = 3 h`, the derivative in `h` is three times the field. -/
example : HasDerivAt (fun h => expStep fitness (3 * h) half 0) (3 * (1 / 4)) 0 := by
  have h := hasDerivAt_expStep_mul fitness half_mem 0 3
  rwa [field_zero, show 2 * half 0 ^ 2 * (1 - half 0) = 1 / 4 by norm_num [half]] at h

/-- Constant fitness `1` for strategy `0` and `0` for strategy `1`. -/
noncomputable def fitConst : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ => ![1, 0]

/-- **Constant fitness is exact.** From the uniform state the step of size `t` is the logistic
point `(e^t / (1 + e^t), 1 / (1 + e^t))`, computed by hand. -/
example (t : ℝ) : expStep fitConst t half = ![exp t / (1 + exp t), 1 / (1 + exp t)] := by
  have hpos : (1 + exp t) ≠ 0 := by positivity
  funext i
  fin_cases i <;>
    simp [expStep_apply, fitConst, half, Fin.sum_univ_two] <;> field_simp <;> ring

/-- …and the steps form a replicator solution. -/
example : IsSolution fitConst fun t => expStep fitConst t half :=
  isSolution_expStep_of_const (g := ![1, 0]) (fun _ => rfl) half_mem

/-- **Semigroup positive control.** For constant fitness, two steps of size `1` equal one step
of size `2`. -/
example : expStep fitConst 1 (expStep fitConst 1 half) = expStep fitConst 2 half := by
  rw [expStep_add_of_const (f := fitConst) (g := ![1, 0]) (fun _ => rfl) 1 1 half_mem]
  norm_num

/-- The exponential step's state-dependent fitness: at `(2/3, 1/3)` strategy `0` now earns
`4/3`, not the `1` it earned at the uniform state. -/
example : fitness ![2 / 3, 1 / 3] 0 = 4 / 3 ∧ fitness half 0 = 1 := by
  norm_num [fitness, half]

/-- **Semigroup violation (exercise).** One step of size `2 log 2` gives first coordinate `4/5`. -/
example : expStep fitness (log 2 + log 2) half 0 = 4 / 5 := by
  rw [expStep_apply_zero]
  simp only [half, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (log 2 + log 2) * (2 * (1 / 2 : ℝ)) = log 2 + log 2 by ring, exp_add,
    exp_log (by norm_num)]
  norm_num

/-- **One step against the exact solution.** The step of size `log 2` from the uniform state has
first coordinate `2/3`, and every replicator solution from there is strictly ahead of it at time
`log 2`. -/
example {x : ℝ → Fin 2 → ℝ} (hx : IsSolution fitness x) (h0 : x 0 = half) :
    expStep fitness (log 2) half 0 < x (log 2) 0 := by
  rw [expStep_half]
  simpa using two_thirds_lt_of_isSolution hx h0

/-- **Local step defect.** On the simplex the counterexample fitness is bounded by `2`, so with
`h = 1/2` (where `h G = 1`) every state has step within `18 · 2² · (1/2)²` of the Euler step. -/
example (p : Fin 2 → ℝ) (hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) :
    ‖expStep fitness (1 / 2) p - p - (1 / 2 : ℝ) • field fitness p‖ ≤ 18 * 2 ^ 2 * (1 / 2) ^ 2 := by
  have hp0 : p 0 ≤ 1 := by
    have := hp.2
    rw [Fin.sum_univ_two] at this
    linarith [hp.1 1]
  refine norm_expStep_sub_sub_smul_field_le fitness hp (fun i => ?_) (by norm_num) (by norm_num)
  fin_cases i
  · simp only [fitness, Fin.zero_eta, Fin.isValue, ↓reduceIte]
    rw [abs_of_nonneg (by linarith [hp.1 0])]
    linarith
  · simp [fitness]

/-! ### Boundary probes: the hypothesis `∑ i, p i = 1` cannot be dropped -/

/-- **Equal fitness needs `∑ i, p i = 1`.** For `p = (2, 0)`, nonnegative with mass `2`, and
constant fitness `1`, the step gives `(1, 0) ≠ p`. -/
example : expStep (fun _ _ => (1 : ℝ)) 1 ![2, 0] ≠ ![2, 0] := by
  intro h
  have := congrFun h 0
  simp [expStep_apply, Fin.sum_univ_two] at this

/-- **The derivative at zero needs `∑ i, p i = 1`.** For one strategy at `p = (2)` and fitness
`1`, the step is constantly `1`, so `η ↦ expStep f η p 0` does not have derivative
`field f p 0 = 2 (1 - 2) = -2` at `η = 0`. -/
example : ¬ HasDerivAt (fun η => expStep (fun _ _ => (1 : ℝ)) η ![2] 0)
    (field (fun _ _ => (1 : ℝ)) ![2] 0) 0 := by
  intro h
  have hconst : (fun η => expStep (fun _ _ => (1 : ℝ)) η ![2] 0) = fun _ => 1 := by
    funext η
    rw [expStep_apply]
    simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_fin_one]
    exact div_self (mul_pos (by norm_num) (exp_pos _)).ne'
  rw [hconst] at h
  have := h.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  norm_num [field, meanFitness] at this

/-- **The local defect bound needs `∑ i, p i = 1`.** For one strategy at `p = (2)` with fitness
`0`, so `G = 0`, and `h = 1`, the left side `|1 - 2 - 0| = 1` exceeds `18 · 0² · 1² = 0`. -/
example : ¬ (|expStep (fun _ _ => (0 : ℝ)) 1 ![2] 0 - ![2] 0 - 1 * field (fun _ _ => 0) ![2] 0| ≤
    18 * 0 ^ 2 * 1 ^ 2) := by
  have h1 : expStep (fun _ _ => (0 : ℝ)) 1 ![2] 0 = 1 := by
    rw [expStep_apply]
    simp
  rw [h1]
  norm_num [field, meanFitness]

end DomainsTest.Biology.Dynamics.ReplicatorExpStep
