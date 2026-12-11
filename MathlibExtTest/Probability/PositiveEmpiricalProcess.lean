/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PositiveEmpiricalProcess.TupleCounts

open Finset MathlibExt.PositiveEmpiricalProcess
open scoped NNReal Nat

-- The tuple (0, 1, 0) takes the value 0 twice and the value 1 once.
example : count ![(0 : Fin 2), 1, 0] = ![2, 1] := by
  decide

-- The empty multiset costs one: it is contained in every multiset.
example (μ : Fin 3 → ℝ) (N : ℕ) : coverCost μ N 0 = 1 := by
  simp [coverCost]

-- A singleton at a point of mass p costs e N p.
example (p : ℝ) (N : ℕ) : coverCost (fun _ : Unit ↦ p) N (fun _ ↦ 1) = Real.exp 1 * N * p := by
  simp [coverCost]

-- The score of a multiset against no weights is zero.
example (W : Fin 2 → ℕ) : score (∅ : Finset (Fin 2 → ℝ≥0)) W = 0 := by
  simp [score]

-- Two samples from a fair coin: the count multiset (1, 1) has mass 2 · 1/2 · 1/2 = 1/2.
example : multinomialMass (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 2 ![1, 1] = 1 / 2 := by
  simp [multinomialMass, Fin.prod_univ_two]
