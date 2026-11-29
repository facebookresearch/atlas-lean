/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian
import PhyslibExt.FluidDynamics.Hydraulics.PipeNetworkSeries
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix FluidDynamics.Hydraulics.PipeNetwork
open MathlibExt.Combinatorics.Graph.ArcNetwork
open MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian

private abbrev pathIncidence : Matrix (Fin 3) (Fin 2) ℝ := incidenceMatrix Fin.castSucc Fin.succ
private abbrev resistance : Fin 2 → ℝ := ![2, 3]
private abbrev flows : Fin 2 → ℝ := ![-2, -2]
private abbrev heads : Fin 3 → ℝ := ![0, 8, 20]

-- Hand computation at Q = -2: the middle node balances, the two drops are
-- -8 and -12, and the end-to-end drop is -20.
example : pathIncidence.mulVec flows = ![2, 0, -2] ∧
    -(pathIncidenceᵀ.mulVec heads) = (fun i => resistance i * flows i * |flows i|) ∧
    heads 0 - heads (Fin.last 2) = -20 ∧
    (∑ i : Fin 2, resistance i) * (-2) * |(-2 : ℝ)| = -20 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext v
    rw [pathIncidence, incidence_mulVec, Finset.sum_filter, Finset.sum_filter]
    fin_cases v <;> norm_num [Fin.sum_univ_two, flows, Fin.castSucc, Fin.succ, Fin.castAdd,
      Fin.castLE]
  · funext i
    simp only [Pi.neg_apply, pathIncidence, incidenceMatrix_transpose_mulVec_apply]
    fin_cases i <;> norm_num [heads, resistance, flows, Fin.castSucc, Fin.succ, Fin.castAdd,
      Fin.castLE, abs_of_nonpos]
  · norm_num [heads, Fin.last]
  · norm_num [Fin.sum_univ_two, resistance, abs_of_nonpos]

-- The two branch powers are positive despite the negative signed drops.
example : flows 0 * (heads 0 - heads 1) = 16 ∧ flows 1 * (heads 1 - heads 2) = 24 := by
  norm_num [flows, heads]

-- Distinct terminals disappear in the empty path, so there is no endpoint drop.
example (h : Fin 1 → ℝ) : h 0 - h (Fin.last 0) = 0 := by simp

-- Client: any pipe-flow solution with these sources has the hand-computed
-- flows and endpoint drop, irrespective of the arbitrary overall head offset.
example (q : Fin 2 → ℝ) (h : Fin 3 → ℝ)
    (hp : IsPipeFlowEquations Fin.castSucc Fin.succ resistance q
      (fun v => (if v = Fin.last 2 then (-2 : ℝ) else 0) - (if v = 0 then -2 else 0)) h) :
    q = flows ∧ h 0 - h (Fin.last 2) = -20 := by
  obtain ⟨hq, hdrop⟩ := pipeFlowEquations_series hp
  constructor
  · funext i
    fin_cases i <;> simpa [flows] using hq _
  · norm_num [Fin.sum_univ_two, resistance, abs_of_nonpos] at hdrop
    exact hdrop
