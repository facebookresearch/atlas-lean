/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.DisjunctEliminationDecoder
import Mathlib.Data.Fintype.Powerset

open Finset Cslib.CodingTheory.DisjunctElimination

private def M : Matrix (Fin 3) (Fin 3) Bool := fun i j ↦ decide (i ≠ j)

-- Column zero occurs in tests one and two. The negative row zero excludes both rivals.
example : (decode M ![false, true, true]).1 = some {0} := by
  apply decode_disjunct (d := 1)
  · unfold M; decide +kernel
  · decide
  · unfold M; decide +kernel

-- One positive row in this design cannot be explained, even without a sparsity bound.
example : (decode M ![true, false, false]).1 = none := by
  rw [decode_none_iff]; unfold M; decide +kernel

-- Outside the sparsity guarantee two selected items can trigger every row. The elimination
-- output then includes all three, rather than arbitrarily choosing a compatible pair.
example : (decode M (fun _ ↦ true)).1 = some univ := by
  have hp (i : Fin 3) : true = true ↔ ∃ j ∈ (univ : Finset (Fin 3)), M i j = true := by
    simp only [M, mem_univ, true_and, decide_eq_true_eq]; revert i; decide +kernel
  obtain ⟨K,h,_,hK⟩ := decode_greatest M _ univ hp
  rwa [Subset.antisymm (subset_univ K) (hK univ hp)] at h

example (y : Fin 3 → Bool) : (decode M y).2 = 18 := by simpa using decode_probes M y
