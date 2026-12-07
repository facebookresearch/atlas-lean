/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CloneFitnessMutationOrder

/-! Tests for clone fitness from mutation order: non-vacuity witnesses of `MutationTree` and
`IsCompatibleOrder` (a chain `0 → 1 → 2` and a fork with children `1`, `2` of the root and a
grandchild `3`), ancestors, ordered events and later births computed by `decide`, the
mean-spacing times, the fitness estimates of Eq. (8) and their corrected versions at
`ε = 1 / 3`, `θ = 2`, closed values of the flow, the two-clone share, births and the four
likelihood factors, a trajectory with fitnesses `0, 1, 0` on the chain, the likelihoods of a
trajectory with zero fitnesses, and edge cases. -/

open Real Finset

namespace DomainsTest.Biology.CancerGenomics.CloneFitnessMutationOrder

open Domains.Biology.CancerGenomics.CloneFitnessMutationOrder
open Domains.Biology.CancerGenomics.PoissonMutationTreeLikelihood (MutationTree)
open ProbabilityTheory (multinomialReal)

@[expose] public section

/-- **Non-vacuity witness.** The chain `0 → 1 → 2`. -/
def chain : MutationTree 2 :=
  ⟨![0, 0, 1], rfl, fun i =>
    ⟨2, (by decide : ∀ j : Fin 3, (![0, 0, 1] : Fin 3 → Fin 3)^[2] j = 0) i⟩⟩

/-- **Non-vacuity witness.** Children `1` and `2` of the root and a grandchild `3` below `1`. -/
def fork : MutationTree 3 :=
  ⟨![0, 0, 0, 1], rfl, fun i =>
    ⟨2, (by decide : ∀ j : Fin 4, (![0, 0, 0, 1] : Fin 4 → Fin 4)^[2] j = 0) i⟩⟩

/-- The order `2, 1, 3` of the events of `fork` (positions `μ 2 = 1`, `μ 1 = 2`, `μ 3 = 3`). -/
def forkOrder : Equiv.Perm (Fin 4) := Equiv.swap 1 2

/-! ### Trees, ancestors and orders -/

example : ancestors chain 2 = {0, 1, 2} := by decide
example : ancestors chain 1 = {0, 1} := by decide
example : ancestors chain 0 = {0} := by decide
example : ancestors fork 2 = {0, 2} := by decide
example : ancestors fork 3 = {0, 1, 3} := by decide

/-- Every node of the fork reaches the root in `3` parent steps. -/
example (i : Fin 4) : fork.parent^[3] i = 0 := iterate_parent_eq_zero fork i

/-- **Non-vacuity witness.** The identity order is compatible with the chain. -/
example : IsCompatibleOrder chain 1 := ⟨rfl, by decide⟩

/-- **Non-vacuity witness.** `forkOrder` is compatible with the fork. -/
example : IsCompatibleOrder fork forkOrder := ⟨by decide, by decide⟩

/-- Placing `3` before its parent `1` is not compatible. -/
example : ¬ IsCompatibleOrder fork (Equiv.swap 1 3) := fun h =>
  absurd (h.parent_lt 3 (by decide)) (by decide)

/-- Moving the root off position `0` is not compatible. -/
example : ¬ IsCompatibleOrder chain (Equiv.swap 0 1) := fun h => absurd h.map_zero (by decide)

example : orderedEvents forkOrder = [2, 1, 3] := by decide
example : orderedEvents (1 : Equiv.Perm (Fin 3)) = [1, 2] := by decide
example : orderedEvents (1 : Equiv.Perm (Fin 1)) = [] := by decide

/-- For a permutation that is not an involution the list follows `μ.symm`, not `μ`. -/
example : orderedEvents (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3) = [3, 1, 2] := by decide

/-- After `1` (position `2`) only `3` follows, and it is born from `1`. -/
example : laterBirths fork forkOrder 1 1 = 1 := by decide
example : laterBirths fork forkOrder 1 0 = 0 := by decide
/-- After `2` (position `1`) come `1` (born from `0`) and `3` (born from `1`). -/
example : laterBirths fork forkOrder 2 0 = 1 := by decide
example : laterBirths fork forkOrder 2 2 = 0 := by decide
example : laterBirths fork forkOrder 3 1 = 0 := by decide

/-! ### Mean-spacing times (Eq. (7)) -/

example : eventTime 2 forkOrder 2 = 0 := by
  norm_num [eventTime, forkOrder, Equiv.swap_apply_right]

example : eventTime 2 forkOrder 1 = 1 / 2 := by
  norm_num [eventTime, forkOrder, Equiv.swap_apply_left]

example : eventTime 2 forkOrder 3 = 1 := by
  rw [eventTime, forkOrder, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  norm_num

example : samplingTime 3 2 = 3 / 2 := by norm_num [samplingTime]

/-! ### Fitness estimates (Eq. (8)) and their corrections -/

example : fitness (1 / 3) 2 chain 1 ![16, 4, 1] 0 = 1 := by
  rw [fitness, show (ancestors chain 0).erase 0 = ∅ by decide]
  simp

example : fitness (1 / 3) 2 chain 1 ![16, 4, 1] 1 = 1 - log 2 := by
  rw [fitness, show (ancestors chain 1).erase 0 = {1} by decide, sum_singleton]
  norm_num [chain]
  ring

example : fitness (1 / 3) 2 chain 1 ![16, 4, 1] 2 = 1 - 3 * log 2 := by
  rw [fitness, show (ancestors chain 2).erase 0 = {2, 1} by decide, sum_pair (by decide)]
  norm_num [chain]
  ring

example : fitness (1 / 3) 2 fork forkOrder ![16, 4, 2, 1] 3 = 1 - 3 * log 2 := by
  rw [fitness, show (ancestors fork 3).erase 0 = {3, 1} by decide, sum_pair (by decide),
    forkOrder, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  norm_num [fork]
  ring

example : fitness (1 / 3) 2 fork forkOrder ![16, 4, 2, 1] 2 = 1 - 4 / 3 * log 2 := by
  rw [fitness, show (ancestors fork 2).erase 0 = {2} by decide, sum_singleton, forkOrder,
    Equiv.swap_apply_right]
  norm_num [fork]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  ring

/-- One later birth from clone `1` (clone `2`) shrinks the argument for clone `1`. -/
example : correctedFitness chain (1 / 3) 2 1 ![16, 4, 1] 1 = 1 - log (4 / 3) := by
  rw [correctedFitness, show (ancestors chain 1).erase 0 = {1} by decide, sum_singleton,
    show laterBirths chain 1 1 1 = 1 by decide,
    show laterBirths chain 1 1 (chain.parent 1) = 0 by decide]
  norm_num [chain]
  ring

example : correctedFitness chain (1 / 3) 2 1 ![16, 4, 1] 2 = 1 - 2 * log 2 - log (4 / 3) := by
  rw [correctedFitness, show (ancestors chain 2).erase 0 = {2, 1} by decide, sum_pair (by decide),
    show laterBirths chain 1 2 2 = 0 by decide,
    show laterBirths chain 1 2 (chain.parent 2) = 0 by decide,
    show laterBirths chain 1 1 1 = 1 by decide,
    show laterBirths chain 1 1 (chain.parent 1) = 0 by decide]
  norm_num [chain]
  ring

example : correctedFitness chain (1 / 3) 2 1 ![16, 4, 1] 0 = 1 := by
  rw [correctedFitness, show (ancestors chain 0).erase 0 = ∅ by decide]
  simp

/-- **Proposition 1 applies.** The estimate of Eq. (8) satisfies the two-clone share
conditions on the fork. -/
example (i : Fin 4) (hi : i ≠ 0) :
    twoCloneShare (1 / 3) (fitness (1 / 3) 2 fork forkOrder ![16, 4, 2, 1] i)
        (fitness (1 / 3) 2 fork forkOrder ![16, 4, 2, 1] (fork.parent i))
        (samplingTime 3 2 - eventTime 2 forkOrder i) =
      (![16, 4, 2, 1] : Fin 4 → ℝ) i / ((![16, 4, 2, 1] : Fin 4 → ℝ) i +
        (![16, 4, 2, 1] : Fin 4 → ℝ) (fork.parent i)) :=
  (twoCloneShare_eq_iff_eq_fitness (by norm_num) (by norm_num) (by norm_num) fork forkOrder
    (fun k => by fin_cases k <;> norm_num) (fitness_zero _ _ _ _ _)).2 rfl i hi

/-! ### Flow, two-clone share and births (Eqs. (2), (3) and (11)) -/

example : flow ![1, 0] 2 ![1 / 4, 3 / 4] 0 = exp 2 / (exp 2 + 3) := by
  simp [flow, Fin.sum_univ_two]
  field_simp

example : flow ![1, 0] 2 ![1 / 4, 3 / 4] 1 = 3 / (exp 2 + 3) := by
  simp [flow, Fin.sum_univ_two]
  field_simp

example : twoCloneShare (1 / 3) 1 0 2 = exp 2 / (2 + exp 2) := by
  simp [twoCloneShare]
  field_simp
  ring

example : birth (1 / 3 : ℝ) (2 : Fin 3) 1 ![1 / 2, 1 / 4, 1 / 4] = ![1 / 2, 1 / 6, 1 / 12] := by
  funext k
  fin_cases k <;> simp [birth] <;> norm_num

/-- The new clone's previous entry is replaced, not increased. -/
example : birth (1 / 3 : ℝ) (1 : Fin 2) 0 ![3 / 4, 1 / 4] = ![1 / 2, 1 / 4] := by
  funext k
  fin_cases k <;> simp [birth] <;> norm_num

/-! ### Likelihood factors -/

example : multinomialReal 3 ![1 / 3, 2 / 3] ![1, 2] = 4 / 9 := by
  simp [multinomialReal, Fin.sum_univ_two, Nat.multinomial_univ_two, Fin.prod_univ_two]
  norm_num

example : rateLikelihood 1 2 ![1, 3] = exp (-(1 / 2)) / (8 * π) := by
  have h4 : (((2 : ℝ) ^ 2).toNNReal : ℝ) = 4 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    norm_num
  have hs : (√(2 * π * 4))⁻¹ * (√(2 * π * 4))⁻¹ = 1 / (8 * π) := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    ring
  simp only [rateLikelihood, ProbabilityTheory.gaussianPDFReal, Fin.prod_univ_two, h4,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show -((1 : ℝ) - 1) ^ 2 / (2 * 4) = 0 by norm_num,
    show -((3 : ℝ) - 1) ^ 2 / (2 * 4) = -(1 / 2) by norm_num, exp_zero]
  calc _ = (√(2 * π * 4))⁻¹ * (√(2 * π * 4))⁻¹ * exp (-(1 / 2)) := by ring
    _ = _ := by rw [hs]; ring

example : timeLikelihood ![1 / 2] ![2] = 2 * exp (-2) := by
  simp [timeLikelihood, ProbabilityTheory.poissonMeasure_real_singleton]
  norm_num
  ring

/-- Two spacings: the time likelihood is the product `P{1; 1} * P{2; 2}` of the two Poisson
probabilities, not their sum. -/
example : timeLikelihood ![1, 1 / 2] ![1, 2] = 2 * exp (-3) := by
  rw [show (-3 : ℝ) = -1 + -2 by norm_num, exp_add]
  simp [timeLikelihood, Fin.prod_univ_two, ProbabilityTheory.poissonMeasure_real_singleton]
  norm_num
  ring

/-! ### A trajectory on the chain (Eqs. (2), (3) and (13)) -/

/-- Fitnesses `0`, `1`, `0` on the chain. -/
noncomputable def fit : Fin 3 → ℝ := ![0, 1, 0]

/-- The normal clone alone, at time `0`. -/
noncomputable def start : (Fin 3 → ℝ) × ℝ := (Pi.single 0 1, 0)

theorem step_one : step chain fit (1 / 3) (eventTime 2 1) start 1 = (![2 / 3, 1 / 3, 0], 0) := by
  ext k
  · fin_cases k <;> norm_num [step, start, birth, flow, eventTime, chain]
  · simp [step, eventTime]

example : run chain fit (1 / 3) (eventTime 2 1) [] start = start := rfl

example : mutationLikelihood chain fit (1 / 3) (eventTime 2 1) [] start = 1 := rfl

example : mutationLogLik chain fit (1 / 3) (eventTime 2 1) [] start = 0 := rfl

/-- Sums over the three nodes of the chain. -/
theorem sum3 (f : Fin (2 + 1) → ℝ) : ∑ x, f x = f 0 + f 1 + f 2 := Fin.sum_univ_three f

/-- Clone `1`, of fitness `1`, grows for the time `1 / 2` before the second event. -/
theorem mutationLikelihood_chain :
    mutationLikelihood chain fit (1 / 3) (eventTime 2 1) [1, 2] start =
      exp (1 / 2) / (2 + exp (1 / 2)) := by
  rw [mutationLikelihood, mutationLikelihood, mutationLikelihood, step_one]
  norm_num [start, flow, eventTime, chain, fit, sum3]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

example : mutationLogLik chain fit (1 / 3) (eventTime 2 1) [1, 2] start =
    log (exp (1 / 2) / (2 + exp (1 / 2))) := by
  rw [mutationLogLik, mutationLogLik, mutationLogLik, step_one]
  norm_num [start, flow, eventTime, chain, fit, sum3]
  congr 1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem step_two : step chain fit (1 / 3) (eventTime 2 1) (![2 / 3, 1 / 3, 0], 0) 2 =
    (![2 / (2 + exp (1 / 2)), 2 / 3 * (exp (1 / 2) / (2 + exp (1 / 2))),
      1 / 3 * (exp (1 / 2) / (2 + exp (1 / 2)))], 1 / 2) := by
  have he := exp_pos (1 / 2 : ℝ)
  ext k
  · fin_cases k <;> norm_num [step, birth, flow, eventTime, chain, fit, sum3] <;>
      rw [div_eq_div_iff (by positivity) (by positivity)] <;> ring
  · norm_num [step, eventTime]

example : sampledState chain fit (1 / 3) (eventTime 2 1) (samplingTime 2 2) [1, 2] start 2 =
    exp (1 / 2) / (6 + 2 * exp (1 / 2) ^ 2 + exp (1 / 2)) := by
  have he := exp_pos (1 / 2 : ℝ)
  rw [sampledState, run, List.foldl_cons, List.foldl_cons, List.foldl_nil, step_one, step_two]
  norm_num [flow, fit, samplingTime, sum3]
  have h2 : 2 + exp (1 / 2) ≠ 0 := by positivity
  field_simp
  ring

/-! ### A trajectory on the fork with three events (Eqs. (2), (3), (4) and (13)) -/

/-- Fitnesses `0`, `1`, `0`, `0` on the fork. -/
noncomputable def forkFit : Fin 4 → ℝ := ![0, 1, 0, 0]

/-- The normal clone alone on the fork, at time `0`. -/
noncomputable def forkStart : (Fin 4 → ℝ) × ℝ := (Pi.single 0 1, 0)

/-- Sums over the four nodes of the fork. -/
theorem sum4 (f : Fin (3 + 1) → ℝ) : ∑ x, f x = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

/-- The first event, clone `2` at time `0`. -/
theorem forkStep_one :
    step fork forkFit (1 / 3) (eventTime 2 forkOrder) forkStart 2 = (![2 / 3, 0, 1 / 3, 0], 0) := by
  ext k
  · fin_cases k <;> norm_num [step, forkStart, birth, flow, eventTime, forkOrder, fork,
      Equiv.swap_apply_right]
  · norm_num [step, eventTime, forkOrder, Equiv.swap_apply_right]

/-- The second event, clone `1` at time `1 / 2`; clones `0` and `2` have fitness `0`, so the flow
leaves the state unchanged before the birth. -/
theorem forkStep_two :
    step fork forkFit (1 / 3) (eventTime 2 forkOrder) (![2 / 3, 0, 1 / 3, 0], 0) 1 =
      (![4 / 9, 2 / 9, 1 / 3, 0], 1 / 2) := by
  ext k
  · fin_cases k <;> norm_num [step, birth, flow, eventTime, forkOrder, fork, forkFit, sum4,
      Equiv.swap_apply_left]
  · norm_num [step, eventTime, forkOrder, Equiv.swap_apply_left]

/-- **Elapsed time between events.** At the third event (clone `3`, born from `1`, at time `1`),
clone `1` has grown for the time `1 - 1 / 2` since the second event, not for the time `1`. -/
theorem mutationLikelihood_fork :
    mutationLikelihood fork forkFit (1 / 3) (eventTime 2 forkOrder) [2, 1, 3] forkStart =
      2 / 3 * (2 * exp (1 / 2) / (7 + 2 * exp (1 / 2))) := by
  have he := exp_pos (1 / 2 : ℝ)
  rw [mutationLikelihood, mutationLikelihood, mutationLikelihood, mutationLikelihood,
    forkStep_one, forkStep_two]
  norm_num [forkStart, flow, eventTime, forkOrder, fork, forkFit, sum4,
    Equiv.swap_apply_right, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 1 by decide) (show (3 : Fin 4) ≠ 2 by decide)]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The third event, clone `3` born from `1` at time `1`. -/
theorem forkStep_three :
    step fork forkFit (1 / 3) (eventTime 2 forkOrder) (![4 / 9, 2 / 9, 1 / 3, 0], 1 / 2) 3 =
      (![4 / (7 + 2 * exp (1 / 2)), 2 / 3 * (2 * exp (1 / 2) / (7 + 2 * exp (1 / 2))),
        3 / (7 + 2 * exp (1 / 2)), 1 / 3 * (2 * exp (1 / 2) / (7 + 2 * exp (1 / 2)))], 1) := by
  have he := exp_pos (1 / 2 : ℝ)
  ext k
  · fin_cases k <;> norm_num [step, birth, flow, eventTime, forkOrder, fork, forkFit, sum4,
      Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 1 by decide)
        (show (3 : Fin 4) ≠ 2 by decide)] <;>
      rw [div_eq_div_iff (by positivity) (by positivity)] <;> ring
  · norm_num [step, eventTime, forkOrder, Equiv.swap_apply_of_ne_of_ne
      (show (3 : Fin 4) ≠ 1 by decide) (show (3 : Fin 4) ≠ 2 by decide)]

/-- **Elapsed time in the state.** Sampled at `samplingTime 3 2 = 3 / 2`, clone `3` holds the share
below; each stretch of the flow runs for the time since the previous event. -/
example : sampledState fork forkFit (1 / 3) (eventTime 2 forkOrder) (samplingTime 3 2) [2, 1, 3]
    forkStart 3 = 2 * exp (1 / 2) / (21 + 4 * exp (1 / 2) ^ 2 + 2 * exp (1 / 2)) := by
  have he := exp_pos (1 / 2 : ℝ)
  rw [sampledState, run, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil,
    forkStep_one, forkStep_two, forkStep_three]
  norm_num [flow, forkFit, samplingTime, sum4]
  have h7 : 7 + 2 * exp (1 / 2) ≠ 0 := by positivity
  field_simp
  ring

example : mutationLogLik fork forkFit (1 / 3) (eventTime 2 forkOrder) [2, 1, 3] forkStart =
    log (2 / 3) + log (2 * exp (1 / 2) / (7 + 2 * exp (1 / 2))) := by
  have he := exp_pos (1 / 2 : ℝ)
  rw [mutationLogLik, mutationLogLik, mutationLogLik, mutationLogLik, forkStep_one, forkStep_two]
  norm_num [forkStart, flow, eventTime, forkOrder, fork, forkFit, sum4,
    Equiv.swap_apply_right, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 1 by decide) (show (3 : Fin 4) ≠ 2 by decide)]
  congr 1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-! ### Likelihoods on the chain with zero fitnesses (Eqs. (4) and (6)) -/

theorem step_one_zero :
    step chain 0 (1 / 3) (eventTime 2 1) start 1 = (![2 / 3, 1 / 3, 0], 0) := by
  ext k
  · fin_cases k <;> norm_num [step, start, birth, flow, eventTime, chain]
  · simp [step, eventTime]

theorem step_two_zero :
    step chain 0 (1 / 3) (eventTime 2 1) (![2 / 3, 1 / 3, 0], 0) 2 =
      (![2 / 3, 2 / 9, 1 / 9], 1 / 2) := by
  ext k
  · fin_cases k <;> norm_num [step, birth, flow, eventTime, chain, sum3]
  · norm_num [step, eventTime]

theorem mutationLikelihood_zero :
    mutationLikelihood chain 0 (1 / 3) (eventTime 2 1) [1, 2] start = 1 / 3 := by
  rw [mutationLikelihood, mutationLikelihood, mutationLikelihood, step_one_zero]
  norm_num [start, flow, eventTime, chain, sum3]

theorem sampledState_zero :
    sampledState chain 0 (1 / 3) (eventTime 2 1) (samplingTime 2 2) [1, 2] start =
      ![2 / 3, 2 / 9, 1 / 9] := by
  rw [sampledState, run, List.foldl_cons, List.foldl_cons, List.foldl_nil, step_one_zero,
    step_two_zero]
  funext k
  fin_cases k <;> norm_num [flow, sum3]

theorem abundance_zero :
    multinomialReal (∑ k, (![1, 1, 0] : Fin (2 + 1) → ℕ) k) ![2 / 3, 2 / 9, 1 / 9] ![1, 1, 0] =
      8 / 27 := by
  simp [multinomialReal, Nat.multinomial_univ_three, Fin.prod_univ_three]
  norm_num

/-- The likelihood multiplies the time and rate factors by the mutation factor `1 / 3` and the
abundance factor `8 / 27`. -/
example (θ ν : ℝ) (Θ : Fin 2 → ℝ) (d : Fin 2 → ℕ) :
    likelihood chain 0 (eventTime 2 1) (1 / 3) θ ν [1, 2] (samplingTime 2 2) Θ d ![1, 1, 0] =
      timeLikelihood Θ d * rateLikelihood θ ν Θ * (1 / 3) * (8 / 27) := by
  rw [likelihood, show (Pi.single 0 1, (0 : ℝ)) = start from rfl, mutationLikelihood_zero,
    sampledState_zero, abundance_zero]

/-- The partial likelihood leaves out the mutation factor. -/
example (θ ν : ℝ) (Θ : Fin 2 → ℝ) (d : Fin 2 → ℕ) :
    partialLikelihood chain 0 (eventTime 2 1) (1 / 3) θ ν [1, 2] (samplingTime 2 2) Θ d
        ![1, 1, 0] = timeLikelihood Θ d * rateLikelihood θ ν Θ * (8 / 27) := by
  rw [partialLikelihood, show (Pi.single 0 1, (0 : ℝ)) = start from rfl, sampledState_zero,
    abundance_zero]

/-! ### Edge cases -/

/-- A nonpositive rate gives the Poisson mean `0`, whose probability of `0` is `1`. -/
example : timeLikelihood ![-1] ![0] = 1 := by
  simp [timeLikelihood, ProbabilityTheory.poissonMeasure_real_singleton]

/-- The flow of the zero state is the zero state (division by a zero normalizer). -/
example (F : Fin 2 → ℝ) (s : ℝ) (k : Fin 2) : flow F s 0 k = 0 := by
  simp [flow]

/-- With no elapsed time the share is the initial share. -/
example : twoCloneShare (1 / 3) 5 7 0 = 1 / 3 := by
  norm_num [twoCloneShare]

/-- A clone born from itself takes the share `ε` of its own abundance. -/
example : birth (1 / 3 : ℝ) (1 : Fin 2) 1 ![1 / 2, 1 / 2] = ![1 / 2, 1 / 6] := by
  funext k
  fin_cases k <;> norm_num [birth]

/-- **The exact form of Proposition 1 applies.** On the chain with the identity order, the
corrected fitnesses reproduce the observed shares. -/
example (i : Fin 3) (hi : i ≠ 0) :
    let y := sampledState chain (correctedFitness chain (1 / 3) 2 1 ![16, 4, 1]) (1 / 3)
      (eventTime 2 1) (samplingTime 2 2) (orderedEvents 1) (Pi.single 0 1, 0)
    y i / (y i + y (chain.parent i)) =
      (![16, 4, 1] : Fin 3 → ℝ) i / ((![16, 4, 1] : Fin 3 → ℝ) i +
        (![16, 4, 1] : Fin 3 → ℝ) (chain.parent i)) :=
  (orderedShare_iff_eq_correctedFitness chain _ (by norm_num) (by norm_num) (by norm_num)
    ⟨rfl, by decide⟩ (fun k => by fin_cases k <;> norm_num)
    (correctedFitness_zero _ _ _ _ _)).2 rfl i hi

end

end DomainsTest.Biology.CancerGenomics.CloneFitnessMutationOrder
