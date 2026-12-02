/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SlowANimPlayableGraph
import MathlibExt.GameTheory.SlowANimReductionCap
import MathlibExt.GameTheory.SlowANimGeneralReduction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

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

-- One token can be removed immediately. The maximal reduced cap leaves the vector [0, 1]
-- unchanged, so the canonical set on the reduced side also excludes its reduction.
example : ¬ SlowANimIsP {1, 2} (![0, 1] : Fin 2 → ℕ) ∧
    ¬ ∃ q ∈ ({v | SlowANimIsP {1, 2} v.1} : Set {p : Fin 2 → ℕ // SlowANimReduced {1, 2} p}),
      q.1 = slowANimReduction {1, 2} (![0, 1] : Fin 2 → ℕ) := by
  let p : Fin 2 → ℕ := ![0, 1]
  let A : Finset ℕ := {1, 2}
  have hA : A ⊆ Finset.Icc 1 2 := by decide
  have hmax : Finset.univ.sup p = 1 := by decide
  have hcap : (fun i => min (p i) 1) = p := by
    funext i
    fin_cases i <;> decide
  have hred : SlowANimReduced A p :=
    (slowANimReduced_iff_nirb 2 A hA (by decide) p).mpr (by decide)
  have hcut : SlowANimReduced A (fun i => min (p i) 1) := by
    rw [hcap]
    exact hred
  have heq : slowANimReduction A p = p := by
    rw [slowANimReduction_eq_min 2 A hA p 1 hmax.ge hcut, hcap]
    intro m hm hm' _
    omega
  refine ⟨one_token_not_P, ?_⟩
  rintro ⟨q, hq, hval⟩
  change q.1 = slowANimReduction A p at hval
  rw [heq] at hval
  have hqp : SlowANimIsP A q.1 := hq
  rw [hval] at hqp
  exact one_token_not_P hqp

-- A client can use the correspondence for any kernel of the adjusted moves.
example {P : Set {p : Fin 2 → ℕ // SlowANimReduced {1, 2} p}}
    (hP : IsPPositionSet (SlowANimReducedGraphMove {1, 2}) P) :
    ¬ ∃ q ∈ P, q.1 = slowANimReduction {1, 2} (![0, 1] : Fin 2 → ℕ) :=
  fun h => one_token_not_P (slowANimIsP_iff.mpr
    ((slowANim_isP_iff_reduction_mem 2 {1, 2} (by decide) hP _).mpr h))
