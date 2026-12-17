/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ParityCheckDistance
import Mathlib.Algebra.Field.ZMod

/-! # Tests of the parity-check distance characterization -/

namespace Cslib.CodingTheory.ParityCheckDistanceTests

open Finset Matrix LinearCode

/-- Compute dependence over a small finite field by enumerating coefficient relations. -/
private def relationSizes {r n : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) : Finset ℕ :=
  (univ.filter (fun s : Finset (Fin n) ↦ ∃ f : Fin n → ZMod 2,
    (∑ i ∈ s, f i • H.col i) = 0 ∧ ∃ i ∈ s, f i ≠ 0)).image card

private theorem distance_eq {r n : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) :
    (ofParityCheck H).minDist = (relationSizes H).min := by
  classical
  rw [minDist_ofParityCheck_eq_min_card_dependent]
  congr 2
  apply Finset.filter_congr
  exact fun _ _ ↦ not_linearIndepOn_finset_iff

-- A zero column supports a weight-one word.
example : (ofParityCheck !![(0 : ZMod 2), 1]).minDist = 1 := by
  rw [distance_eq]
  change _ = (1 : WithTop ℕ)
  decide

-- Equal nonzero columns with different indices contribute two positions, not one.
example : (ofParityCheck !![(1 : ZMod 2), 1]).minDist = 2 := by
  rw [distance_eq]
  change _ = (2 : WithTop ℕ)
  decide

-- Three dependent columns with every pair independent.
example : (ofParityCheck !![(1 : ZMod 2), 0, 1; 0, 1, 1]).minDist = 3 := by
  rw [distance_eq]
  change _ = (3 : WithTop ℕ)
  decide

-- Independent columns admit no dependence, hence the zero code has infinite minimum distance.
example : (ofParityCheck (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))).minDist = ⊤ := by
  rw [distance_eq]
  change _ = (⊤ : WithTop ℕ)
  decide

end Cslib.CodingTheory.ParityCheckDistanceTests
