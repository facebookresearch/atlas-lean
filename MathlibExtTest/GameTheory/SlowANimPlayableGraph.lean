/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SlowANimPlayableGraph
import MathlibExt.GameTheory.SlowANimGeneralReduction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-! # Tests for P-positions in the playable Slow A-Nim graph -/

open MetaMathlibExt

-- With no stacks the ordinary position is losing, the reduction is empty, and the
-- empty reduced position has no outgoing move and belongs to the ordinary losing set.
example : SlowANimIsP (n := 0) ∅ (fun _ => 0) ∧
    ∃ q ∈ ({v | SlowANimIsP ∅ v.1} : Set {p : Fin 0 → ℕ // SlowANimReduced ∅ p}),
      q.1 = slowANimReduction (n := 0) ∅ (fun _ => 0) ∧
        ∀ v, ¬ SlowANimReducedGraphMove ∅ q v := by
  have hp := slowANimIsP_iff.mpr (slowANim_isP_zero 0 ∅)
  exact ⟨hp, ⟨fun _ => 0, slowANimReduced_zero ∅⟩, hp,
    funext fun i => Fin.elim0 i, not_slowANimReducedGraphMove_zero ∅⟩

private theorem one_token_not_P : ¬ SlowANimIsP {1, 2} (![0, 1] : Fin 2 → ℕ) := by
  intro hp
  apply (slowANimIsP_one_two_iff _).mp hp (fun _ => 0) _
    (slowANimIsP_iff.mpr (slowANim_isP_zero 2 {1, 2}))
  decide

-- Check the playable edge directly, without using the outcome correspondence or its kernel.
example : ∃ p q : {v : Fin 2 → ℕ // SlowANimReduced {1, 2} v},
    p.1 = ![0, 1] ∧ q.1 = (fun _ => 0) ∧ SlowANimReducedGraphMove {1, 2} p q ∧
      (∀ r, ¬ SlowANimReducedGraphMove {1, 2} q r) ∧ SlowANimIsP {1, 2} q.1 := by
  let p : Fin 2 → ℕ := ![0, 1]
  let q : Fin 2 → ℕ := fun _ => 0
  have hp : SlowANimReduced {1, 2} p :=
    (slowANimReduced_iff_nirb 2 {1, 2} (by decide) (by decide) p).mpr (by decide)
  have hmove : q ∈ slowANimMoves {1, 2} p := mem_slowANimMoves_one_two_iff.mpr (by decide)
  have hq : q = slowANimReduction {1, 2} q := by
    funext i
    exact (Nat.eq_zero_of_le_zero (slowANimReduction_le {1, 2} q i)).symm
  exact ⟨⟨p, hp⟩, ⟨q, slowANimReduced_zero {1, 2}⟩, rfl, rfl,
    slowANimReducedGraphMove_of_mem hmove hq, not_slowANimReducedGraphMove_zero _,
    slowANimIsP_iff.mpr (slowANim_isP_zero 2 {1, 2})⟩

-- A client can use the correspondence for any kernel of the adjusted moves.
example {P : Set {p : Fin 2 → ℕ // SlowANimReduced {1, 2} p}}
    (hP : IsPPositionSet (SlowANimReducedGraphMove {1, 2}) P) :
    ¬ ∃ q ∈ P, q.1 = slowANimReduction {1, 2} (![0, 1] : Fin 2 → ℕ) :=
  fun h => one_token_not_P (slowANimIsP_iff.mpr
    ((slowANim_isP_iff_reduction_mem 2 {1, 2} (by decide) hP _).mpr h))
