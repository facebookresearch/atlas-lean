/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.TerminalCurrentBalance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for terminal currents as nodal injections -/

namespace MathlibExtTest.Combinatorics.Graph.TerminalCurrentBalance

open MathlibExt.Combinatorics.Graph.ArcNetwork

private def tail : Fin 1 → Fin 3 := fun _ => 0
private def head : Fin 1 → Fin 3 := fun _ => 1
private def attach : Fin 6 → Fin 3 := ![0, 0, 1, 1, 1, 1]
private def accumulating : Fin 6 → ℝ := ![3, -1, -4, 1, 0, 0]
private def steady : Fin 6 → ℝ := ![3, -1, -3, 1, 0, 0]
private noncomputable def injections (I : Fin 6 → ℝ) (v : Fin 3) : ℝ :=
  ∑ f with attach f = v, I f

-- Compute the nodal injections directly: faces can share a node, with signed cancellation;
-- the unattached node receives nothing.
private lemma accumulating_injections : injections accumulating = ![2, -3, 0] := by
  funext v
  fin_cases v <;> simp only [injections, Finset.sum_filter, Fin.sum_univ_six] <;>
    norm_num [accumulating, attach]

private lemma steady_injections : injections steady = ![2, -2, 0] := by
  funext v
  fin_cases v <;> simp only [injections, Finset.sum_filter, Fin.sum_univ_six] <;>
    norm_num [steady, attach]

-- Check total balance with the stated sign independently in both the nonzero and steady cases.
example : (∑ v, injections accumulating v) = -1 := by
  rw [accumulating_injections]
  norm_num [Fin.sum_univ_three]

example : (∑ v, injections steady v) = 0 := by
  rw [steady_injections]
  norm_num [Fin.sum_univ_three]

private lemma arc_inflow (i : Fin 1 → ℝ) :
    (incidenceMatrix tail head).mulVec i = ![-i 0, i 0, 0] := by
  funext v
  fin_cases v <;> norm_num [incidence_mulVec, tail, head, Finset.sum_filter, Fin.sum_univ_one]

-- At the two endpoints, balance would require different currents on the same arc.
example : ¬∃ i : Fin 1 → ℝ, (incidenceMatrix tail head).mulVec i + injections accumulating = 0 := by
  rintro ⟨i, hi⟩
  rw [arc_inflow, accumulating_injections] at hi
  have htail := congrFun hi 0
  have hhead := congrFun hi 1
  simp only [Pi.add_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at htail hhead
  linarith only [htail, hhead]

-- With the steady data, a current of 2 on this particular arc solves the node equations.
example : (incidenceMatrix tail head).mulVec (fun _ => 2) + injections steady = 0 := by
  rw [arc_inflow, steady_injections]
  funext v
  fin_cases v <;> norm_num [Pi.add_apply]

-- A client obtains both total injection and the obstruction from the public theorem.
example : (∑ v, injections accumulating v) = -1 ∧
    ¬∃ i : Fin 1 → ℝ, (incidenceMatrix tail head).mulVec i + injections accumulating = 0 := by
  have h := terminal_current_balance tail head attach accumulating 1 (by
    norm_num [accumulating, Fin.sum_univ_six])
  refine ⟨h.1, ?_⟩
  rintro ⟨i, hi⟩
  exact one_ne_zero (h.2 i hi)

end MathlibExtTest.Combinatorics.Graph.TerminalCurrentBalance
