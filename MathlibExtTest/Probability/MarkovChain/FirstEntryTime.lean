/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.FirstEntryTime
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the first entry of a finite Markov chain into a set

The gambler's ruin on the states `{0, 1, 2}`: `0` and `2` stay put, and from `1` the chain moves to
`0` or to `2` with probability `1 / 2` each. Let `A = {0, 2}` and let `T` be the first entry time
into `A`.

* From `1`, the chain enters `A` with positive probability, so it enters `A` almost surely from
  every state (`ae_hittingAfter_lt_top`).
* The chain started at `1` first enters `A` at `2` with probability `1 / 2`, the unique solution of
  the Dirichlet problem with boundary values `1_{{2}}` (`measure_hittingAfter_mem_unique`).
* The mean entry time from `1` is `1`, the unique solution of the Poisson problem
  (`lintegral_hittingAfter_unique`).
* With `B = A`, the first state visited in `A` lies in `A` with probability `1`, from every state.
-/

namespace MathlibExtTest.Probability.MarkovChain.FirstEntryTime

open MeasureTheory MathlibExt.Probability.FiniteMarkovChain
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)

-- The gambler's ruin on `{0, 1, 2}`.
private noncomputable def ruin : StochasticMatrix 2 where
  prob := ![![1, 0, 0], ![1 / 2, 0, 1 / 2], ![0, 0, 1]]
  nonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  row_sum := by
    intro i
    fin_cases i <;> simp [Fin.sum_univ_three]
    norm_num

-- The two endpoints.
private def ends : Set (Fin 3) := {0, 2}

private theorem eq_one_of_notMem_ends {x : Fin 3} (hx : x ∉ ends) : x = 1 := by
  fin_cases x <;> simp_all [ends]

-- From `1` the chain steps to `0` with probability `1 / 2`, so it enters the endpoints with
-- positive probability.
private theorem pos_entry : ∀ x ∉ ends,
    0 < markovChainMeasure (finiteChainKernel ruin) (Measure.dirac x)
      {ω | hittingAfter (fun n (ω : ℕ → Fin 3) => ω n) ends 0 ω < ⊤} := by
  intro x hx
  obtain rfl := eq_one_of_notMem_ends hx
  have h1 : (markovChainMeasure (finiteChainKernel ruin) (Measure.dirac 1)
      {ω | ω 1 = 0}).toReal = 1 / 2 := by
    rw [measureReal_eval_one]
    simp [ruin]
  have hpos : 0 < markovChainMeasure (finiteChainKernel ruin) (Measure.dirac 1)
      {ω | ω 1 = 0} := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0] at h1
    norm_num at h1
  refine lt_of_lt_of_le hpos (measure_mono fun ω hω =>
    (hittingAfter_coord_lt_top_iff ends ω).2 ⟨1, ?_⟩)
  rw [show ω 1 = 0 from hω]
  simp [ends]

private theorem ae_entry (x : Fin 3) :
    ∀ᵐ ω ∂markovChainMeasure (finiteChainKernel ruin) (Measure.dirac x),
      hittingAfter (fun n (ω : ℕ → Fin 3) => ω n) ends 0 ω < ⊤ :=
  ae_hittingAfter_lt_top ruin ends pos_entry x

-- Started at `1`, the chain first enters the endpoints at `2` with probability `1 / 2`.
example : (markovChainMeasure (finiteChainKernel ruin) (Measure.dirac 1)
    {ω | ∃ n : ℕ, hittingAfter (fun k (ω : ℕ → Fin 3) => ω k) ends 0 ω = n ∧
      ω n ∈ ({2} : Set (Fin 3))}).toReal = 1 / 2 := by
  obtain ⟨-, -, huniq⟩ := measure_hittingAfter_mem_unique ruin ends {2} (by simp [ends]) ae_entry
  have h := congrFun (huniq ![0, 1 / 2, 1] (fun x hx => ?_) (fun a ha => ?_)) 1
  · simpa using h.symm
  · obtain rfl := eq_one_of_notMem_ends hx
    simp [ruin, Fin.sum_univ_three]
  · simp only [ends, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;> simp

-- Started at `1`, the mean entry time into the endpoints is `1`.
example : (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin 3) => ω n) ends 0 ω)
    ∂markovChainMeasure (finiteChainKernel ruin) (Measure.dirac 1)).toReal = 1 := by
  obtain ⟨-, -, -, huniq⟩ := lintegral_hittingAfter_unique ruin ends ae_entry
  have h := congrFun (huniq ![0, 1, 0] (fun x hx => ?_) (fun a ha => ?_)) 1
  · simpa using h.symm
  · obtain rfl := eq_one_of_notMem_ends hx
    simp [ruin, Fin.sum_univ_three]
  · simp only [ends, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;> simp

-- With `B = A`, the first state visited in the endpoints is an endpoint with probability `1`.
example (x : Fin 3) : (markovChainMeasure (finiteChainKernel ruin) (Measure.dirac x)
    {ω | ∃ n : ℕ, hittingAfter (fun k (ω : ℕ → Fin 3) => ω k) ends 0 ω = n ∧
      ω n ∈ ends}).toReal = 1 := by
  obtain ⟨-, -, huniq⟩ := measure_hittingAfter_mem_unique ruin ends ends subset_rfl ae_entry
  have h := congrFun (huniq 1 (fun x _ => by simp [ruin.row_sum]) (fun a ha => by simp [ha])) x
  simpa using h.symm

end MathlibExtTest.Probability.MarkovChain.FirstEntryTime
