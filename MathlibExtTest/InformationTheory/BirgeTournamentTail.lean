/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BirgeTournamentTail

open InformationTheory

-- A two-candidate contest with a different dissimilarity on and off the diagonal.
example := birge_tournament_tail (fun i j : Fin 2 => if i=j then (0:ℝ) else 1)
  (by intro i j; by_cases h : i = j <;> simp [h,eq_comm]) 0 (by norm_num) (fun (_ : Unit) i j => decide (i ≤ j))
  (by intro _ i j _; simpa using le_total i j)
