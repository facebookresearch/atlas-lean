/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespanDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespan

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed UnitJobs)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MultiprocessorTaskFlowShopPrecedenceMakespanInstance) :
    multiprocessorTaskFlowShopPrecedenceMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiprocessorTaskFlowShopPrecedenceMakespanFeasible i := by
  simp [multiprocessorTaskFlowShopPrecedenceMakespanDec, bitDecode_bitEncode]

/-- Arcs that all go from a smaller to a larger job form no cycle. -/
private theorem acyclic_of_increasing {n : ℕ} (A : List (ℕ × ℕ)) (h : ∀ a ∈ A, a.1 < a.2)
    (j : Fin n) : ¬ Relation.TransGen (Prec A) j j := by
  intro hc
  have key : ∀ a b : Fin n, Relation.TransGen (Prec A) a b → (a : ℕ) < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact lt_irrefl _ (key _ _ hc)

/-- A job completes no earlier than one unit after any of its operations starts. -/
private theorem le_completion {n r : ℕ} (σ : Fin n → Fin r → ℕ) (j : Fin n) (s : Fin r) :
    σ j s + 1 ≤ completionTime (fun _ _ => 1) σ j :=
  Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ s)

/-- One machine, one stage on it, one unit job, no arcs, bound `K`. -/
private abbrev one (K : ℕ) : MultiprocessorTaskFlowShopPrecedenceMakespanInstance :=
  (1, [[0]], [[1]], [], K)

/-- The one-job instance is well formed. -/
private theorem one_wellFormed (K : ℕ) : WellFormed (one K) :=
  ⟨by unfold StagesWellFormed; dsimp only; decide, by unfold UnitJobs; dsimp only; decide,
    ⟨by simp, acyclic_of_increasing _ (by simp)⟩⟩

/-- The job runs at time `0` and completes at `1`: accepted with `K = 1`. -/
example : multiprocessorTaskFlowShopPrecedenceMakespanDec (bitEncode (one 1)) = true := by
  have hf : MultiprocessorTaskFlowShopPrecedenceMakespanFeasible (one 1) := by
    refine ⟨fun _ _ => 0, ⟨⟨by decide, fun i s i' s' hne _ => ?_⟩,
      by unfold Prec completionTime; decide⟩, by unfold completionTime; decide⟩
    fin_cases i; fin_cases s; fin_cases i'; fin_cases s'
    exact absurd rfl hne
  simp [multiprocessorTaskFlowShopPrecedenceMakespanDec, bitDecode_bitEncode, one_wellFormed, hf]

/-- The unit job cannot complete by `0`. -/
private theorem one_zero_infeasible :
    ¬ MultiprocessorTaskFlowShopPrecedenceMakespanFeasible (one 0) := by
  rintro ⟨σ, -, h⟩
  have := (le_completion σ ⟨0, by decide⟩ ⟨0, by decide⟩).trans (h ⟨0, by decide⟩)
  simp at this

/-- The decision problem rejects the well-formed one-job instance with `K = 0`. -/
example : WellFormed (one 0) ∧
    multiprocessorTaskFlowShopPrecedenceMakespanDec (bitEncode (one 0)) = false :=
  ⟨one_wellFormed 0, by
    simp [multiprocessorTaskFlowShopPrecedenceMakespanDec, bitDecode_bitEncode,
      one_zero_infeasible]⟩

/-- Two stages on machines `0` and `1` and two unit jobs, arcs `A`, bound `K`. -/
private abbrev two (A : List (ℕ × ℕ)) (K : ℕ) :
    MultiprocessorTaskFlowShopPrecedenceMakespanInstance :=
  (2, [[0], [1]], [[1, 1], [1, 1]], A, K)

/-- Without arcs the two jobs overlap in the flow shop and finish by `3`. -/
example : MultiprocessorTaskFlowShopPrecedenceMakespanFeasible (two [] 3) := by
  refine ⟨![![0, 1], ![1, 2]], ⟨⟨by decide, fun i s i' s' hne hk => ?_⟩,
    by unfold Prec completionTime; decide⟩, by unfold completionTime; decide⟩
  fin_cases i <;> fin_cases s <;> fin_cases i' <;> fin_cases s' <;>
    first | exact absurd rfl hne | decide | simp at hk

/-- With the arc `0 → 1`, job `1` starts only after job `0` completes at `2`, and completes at
`4 > 3`. -/
private theorem chained_infeasible :
    ¬ MultiprocessorTaskFlowShopPrecedenceMakespanFeasible (two [(0, 1)] 3) := by
  rintro ⟨σ, ⟨⟨hord, -⟩, hprec⟩, h⟩
  have o0 := hord ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
  have o1 := hord ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have c0 := le_completion σ ⟨0, by decide⟩ ⟨1, by decide⟩
  have p := hprec ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Prec]) ⟨0, by decide⟩
  have c1 := (le_completion σ ⟨1, by decide⟩ ⟨1, by decide⟩).trans (h ⟨1, by decide⟩)
  simp at o0 o1 c0 p c1
  omega

/-- The decision problem rejects the well-formed chained instance with `K = 3`. -/
example : WellFormed (two [(0, 1)] 3) ∧
    multiprocessorTaskFlowShopPrecedenceMakespanDec (bitEncode (two [(0, 1)] 3)) = false :=
  ⟨⟨by unfold StagesWellFormed; decide, by unfold UnitJobs; decide,
      ⟨by decide, acyclic_of_increasing _ (by decide)⟩⟩,
    by simp [multiprocessorTaskFlowShopPrecedenceMakespanDec, bitDecode_bitEncode,
      chained_infeasible]⟩

/-- A machine index outside `0, …, m - 1` is malformed, although no machine is assigned and the
job is schedulable. -/
example : MultiprocessorTaskFlowShopPrecedenceMakespanFeasible (1, [[1]], [[1]], [], 1) ∧
    ¬ WellFormed ((1, [[1]], [[1]], [], 1) :
      MultiprocessorTaskFlowShopPrecedenceMakespanInstance) := by
  refine ⟨⟨fun _ _ => 0, ⟨⟨by decide, fun i s i' s' hne _ => ?_⟩,
    by unfold Prec completionTime; decide⟩, by unfold completionTime; decide⟩, ?_⟩
  · fin_cases i; fin_cases s; fin_cases i'; fin_cases s'
    exact absurd rfl hne
  · rintro ⟨h, -⟩
    exact absurd h (by unfold StagesWellFormed; decide)

/-- Processing time `2` is malformed: the schedule counts every operation as unit time. -/
example : ¬ WellFormed ((1, [[0]], [[2]], [], 1) :
    MultiprocessorTaskFlowShopPrecedenceMakespanInstance) := by
  rintro ⟨-, h, -⟩
  exact absurd h (by unfold UnitJobs; decide)

/-- A self-loop arc is a cycle, so the arcs are malformed. -/
example : ¬ WellFormed ((1, [[0]], [[1]], [(0, 0)], 1) :
    MultiprocessorTaskFlowShopPrecedenceMakespanInstance) := by
  rintro ⟨-, -, -, h⟩
  exact h ⟨0, by decide⟩ (.single (by simp [Prec]))

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiprocessorTaskFlowShopPrecedenceMakespanDec [true] = false := by
  have h : bitDecode (α := MultiprocessorTaskFlowShopPrecedenceMakespanInstance) [true] = none :=
    rfl
  simp [multiprocessorTaskFlowShopPrecedenceMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespan
