/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GraphTheory.AcyclicColoringSubquadratic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Order.Filter.AtTopBot.Basic

open SimpleGraph Filter
open MathlibExt.GraphTheory.AcyclicChromaticMaxDegreeErdosProblem797Wanted

-- A single degree threshold works for all graph orders, including graphs with isolated vertices.
open Classical in
example : ∃ D : ℕ, ∀ d ≥ D, ∀ n (G : SimpleGraph (Fin n)), G.maxDegree ≤ d →
    ∃ c : Fin n → Fin ⌊(1 / 10 : ℝ) * d ^ 2⌋₊, (∀ x y, G.Adj x y → c x ≠ c y) ∧
      ∀ i j, (G.induce {v | c v = i ∨ c v = j}).IsAcyclic :=
  eventually_atTop.mp (acyclicChromaticSubquadratic_holds (1 / 10) (by norm_num))

-- The square has a proper two-coloring, but none of its two-colorings is acyclic.
example : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → i.val % 2 ≠ j.val % 2 := by decide

example (c : Fin 4 → Fin 2) : ¬IsAcyclicColoring (cycleGraph 4) c := by
  intro hc
  have h := hc.2 0 1
  have hall : {v | c v = 0 ∨ c v = 1} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    have h2 (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    exact h2 _
  rw [hall] at h
  exact ((induceUnivIso _).isAcyclic_iff.mp h) (cycleGraph.cycle 1) cycleGraph.isCycle_cycle
