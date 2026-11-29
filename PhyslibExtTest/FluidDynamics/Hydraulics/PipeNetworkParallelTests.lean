/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian
import PhyslibExt.FluidDynamics.Hydraulics.PipeNetworkParallel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix
open MathlibExt.Combinatorics.Graph.ArcNetwork
open MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian
open FluidDynamics.Hydraulics.PipeNetwork

private abbrev twoPipeIncidence : Matrix Bool (Fin 2) ℝ :=
  incidenceMatrix (fun _ => false) (fun _ => true)

private abbrev twoPipeResistance : Fin 2 → ℝ := ![4, 16]

-- Independent forward split: the terminal inflows are -3 and 3,
-- and the two signed branch drops are 4·2² = 16 and 16·1² = 16.
example : twoPipeIncidence.mulVec ![2, 1] = (fun v => if v then 3 else -3) ∧
    -(twoPipeIncidenceᵀ.mulVec (fun v => if v then 0 else 16)) =
      (fun e => twoPipeResistance e * (![2, 1] : Fin 2 → ℝ) e * |(![2, 1] : Fin 2 → ℝ) e|) := by
  constructor
  · funext v
    cases v <;> rw [twoPipeIncidence, incidence_mulVec] <;> norm_num [Fin.sum_univ_two]
  · funext e
    simp only [Pi.neg_apply, twoPipeIncidence, incidenceMatrix_transpose_mulVec_apply]
    fin_cases e <;> norm_num [twoPipeResistance, abs_of_nonneg]

-- Independent reverse split: the terminal inflows and both branch drops reverse sign.
example : twoPipeIncidence.mulVec ![-2, -1] = (fun v => if v then -3 else 3) ∧
    -(twoPipeIncidenceᵀ.mulVec (fun v => if v then 0 else -16)) =
      (fun e => twoPipeResistance e * (![-2, -1] : Fin 2 → ℝ) e * |(![-2, -1] : Fin 2 → ℝ) e|) := by
  constructor
  · funext v
    cases v <;> rw [twoPipeIncidence, incidence_mulVec] <;> norm_num [Fin.sum_univ_two]
  · funext e
    simp only [Pi.neg_apply, twoPipeIncidence, incidenceMatrix_transpose_mulVec_apply]
    fin_cases e <;> norm_num [twoPipeResistance, abs_of_nonpos]

-- A positive drop is incompatible with the reverse split, even at the correct total flow.
example : ¬ IsPipeFlowEquations (fun _ => false) (fun _ => true)
    twoPipeResistance ![-2, -1] (fun v => if v then -3 else 3) (fun v => if v then 0 else 16) := by
  intro h
  have hdrop := pipeFlowEquations_head_drop h 0
  norm_num [twoPipeResistance, abs_of_nonpos] at hdrop

-- Keeping the correct reverse drop, the wrong total flow gives terminal power 32
-- instead of the independently computed branch dissipation 32 + 16 = 48.
example : ¬ IsPipeFlowEquations (fun _ => false) (fun _ => true)
    twoPipeResistance ![-2, -1] (fun v => if v then -2 else 2) (fun v => if v then 0 else -16) := by
  intro h
  have hpower := pipeFlowEquations_dissipation h
  norm_num [dotProduct, Fintype.sum_bool, Fin.sum_univ_two, twoPipeResistance, abs_of_nonpos] at hpower

-- With no pipes the imposed terminal flow must be zero, but the drop is unrestricted.
example (d Q : ℝ) (R q : Fin 0 → ℝ) :
    IsPipeFlowEquations (fun _ => false) (fun _ => true) R q
        (fun v => if v then Q else -Q) (fun v => if v then 0 else d) ↔ Q = 0 := by
  rw [pipeFlowEquations_parallel_iff]
  simp

-- One pipe carrying -2 at resistance 3 gives a drop of -12, not +12.
example : IsPipeFlowEquations (fun _ => false) (fun _ => true)
    (fun _ : Unit => 3) (fun _ => -2)
    (fun v => if v then -2 else 2) (fun v => if v then 0 else -12) := by
  have h := (pipeFlowEquations_parallel_iff (fun _ : Unit => 3) (fun _ => -2) (-12) (-2)).2
    ⟨by norm_num [abs_of_nonpos], by simp⟩
  norm_num at h
  exact h

-- The same branch flow cannot satisfy continuity at a different terminal flow.
example : ¬ IsPipeFlowEquations (fun _ => false) (fun _ => true)
    (fun _ : Unit => 3) (fun _ => -2)
    (fun v => if v then -1 else 1) (fun v => if v then 0 else -12) := by
  intro h
  have hsum := ((pipeFlowEquations_parallel_iff _ _ (-12) (-1)).1 (by simpa using h)).2
  norm_num at hsum
