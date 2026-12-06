/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardinessDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (UnitJobs Prec)
open MultiprocessorTaskOpenShopPrecedenceMakespan
  (IsMPTOpenShopPrecedenceSchedule IsMPTOpenShopSchedule)
open F3UnitChainsLateJobs (ChainsWellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MultiprocessorTaskOpenShopChainsTardinessInstance) :
    multiprocessorTaskOpenShopChainsTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiprocessorTaskOpenShopChainsTardinessFeasible i := by
  simp [multiprocessorTaskOpenShopChainsTardinessDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := MultiprocessorTaskOpenShopChainsTardinessInstance

/-- Arcs that all go from a smaller to a larger job form no cycle. -/
private theorem acyclic_of_increasing (chains : List (ℕ × ℕ)) (h : ∀ a ∈ chains, a.1 < a.2)
    (i : ℕ) : ¬ Relation.TransGen (fun i j => (i, j) ∈ chains) i i := by
  intro hc
  have key : ∀ a b, Relation.TransGen (fun i j => (i, j) ∈ chains) a b → a < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact lt_irrefl _ (key _ _ hc)

/-- A job completes no earlier than one unit after any of its operations starts. -/
private theorem le_completion {n r : ℕ} (σ : Fin n → Fin r → ℕ) (j : Fin n) (s : Fin r) :
    σ j s + 1 ≤ completionTime (fun _ _ => 1) σ j :=
  Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ s)

/-- Two machines, a well-formed environment, unit jobs and increasing chain arcs. -/
private theorem wf_of (μ : List (List ℕ)) (hμ : StagesWellFormed 2 μ)
    (jobs : List (List ℕ × ℕ)) (hu : UnitJobs μ.length (jobs.map Prod.fst))
    (chains : List (ℕ × ℕ)) (K : ℕ)
    (hc : chains.Nodup ∧ (∀ a ∈ chains, a.1 < jobs.length ∧ a.2 < jobs.length) ∧
      (∀ a ∈ chains, ∀ b ∈ chains, a.1 = b.1 → a = b) ∧
      (∀ a ∈ chains, ∀ b ∈ chains, a.2 = b.2 → a = b) ∧ ∀ a ∈ chains, a.1 < a.2) :
    WellFormed ((2, μ, jobs, chains, K) : Inst) :=
  ⟨rfl, hμ, hu, ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, acyclic_of_increasing _ hc.2.2.2.2⟩⟩

/-- One stage on machine `0` and one job. -/
private abbrev yesI : Inst := (2, [[0]], [([1], 1)], [], 0)

/-- One stage on machine `0` and one job, with a tighter target. -/
private abbrev noI : Inst := (2, [[0]], [([1], 0)], [], 0)

/-- One stage on machine `0` and two jobs, unordered. -/
private abbrev freeI : Inst := (2, [[0]], [([1], 2), ([1], 1)], [], 0)

/-- One stage on machine `0` and two jobs, chained `0 → 1`. -/
private abbrev chainI : Inst := (2, [[0]], [([1], 2), ([1], 1)], [(0, 1)], 0)

/-- One job due at `1` completes at `1`: total tardiness `0`, accepted with `K = 0`. -/
example : multiprocessorTaskOpenShopChainsTardinessDec (bitEncode yesI) = true := by
  have hw : WellFormed yesI := wf_of _ (by unfold StagesWellFormed; decide) _
    (by unfold UnitJobs; decide) _ _ (by decide)
  have hf : MultiprocessorTaskOpenShopChainsTardinessFeasible yesI :=
    ⟨fun _ _ => 0,
      by
        refine ⟨⟨fun i s s' hne => ?_, fun i s i' s' hne _ => ?_⟩,
          by unfold Prec completionTime; decide⟩
        · fin_cases i; fin_cases s; fin_cases s'
          exact absurd rfl hne
        · fin_cases i; fin_cases s; fin_cases i'; fin_cases s'
          exact absurd rfl hne,
      by decide⟩
  simp [multiprocessorTaskOpenShopChainsTardinessDec, bitDecode_bitEncode, hw, hf]

/-- One job due at `0` completes at `1` at the earliest: tardiness `1 > 0`. -/
private theorem one_infeasible :
    ¬ MultiprocessorTaskOpenShopChainsTardinessFeasible noI := by
  rintro ⟨σ, -, hc⟩
  have h0 := le_completion σ ⟨0, by decide⟩ ⟨0, by decide⟩
  have hs := (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ ⟨0, by decide⟩)).trans hc
  simp [dueDate] at hs h0
  omega

/-- The decision problem rejects the well-formed one-job instance. -/
example : WellFormed noI ∧
    multiprocessorTaskOpenShopChainsTardinessDec (bitEncode noI) = false :=
  ⟨wf_of _ (by unfold StagesWellFormed; decide) _ (by unfold UnitJobs; decide) _ _
      (by decide),
    by simp [multiprocessorTaskOpenShopChainsTardinessDec, bitDecode_bitEncode,
      one_infeasible]⟩

/-- Without a chain job `1` runs first and both jobs are on time. -/
example : MultiprocessorTaskOpenShopChainsTardinessFeasible freeI :=
  ⟨![![1], ![0]],
    by
      refine ⟨⟨fun i s s' hne => ?_, fun i s i' s' hne _ => ?_⟩,
        by unfold Prec completionTime; decide⟩
      · fin_cases i <;> fin_cases s <;> fin_cases s' <;> exact absurd rfl hne
      · fin_cases i <;> fin_cases s <;> fin_cases i' <;> fin_cases s' <;>
          first | exact absurd rfl hne | decide,
    by decide⟩

/-- With the chain `0 → 1`, job `1` completes at `2` at the earliest: tardiness `1 > 0`. -/
private theorem chained_infeasible :
    ¬ MultiprocessorTaskOpenShopChainsTardinessFeasible chainI := by
  rintro ⟨σ, hS, hc⟩
  have h01 := hS.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Prec]) ⟨0, by decide⟩
  have h0 := le_completion σ ⟨0, by decide⟩ ⟨0, by decide⟩
  have h1 := le_completion σ ⟨1, by decide⟩ ⟨0, by decide⟩
  have hs := (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ ⟨1, by decide⟩)).trans hc
  simp [dueDate] at hs h0 h1 h01
  omega

/-- The decision problem rejects the well-formed chained instance. -/
example : WellFormed chainI ∧
    multiprocessorTaskOpenShopChainsTardinessDec (bitEncode chainI) = false :=
  ⟨wf_of _ (by unfold StagesWellFormed; decide) _ (by unfold UnitJobs; decide) _ _
      (by decide),
    by simp [multiprocessorTaskOpenShopChainsTardinessDec, bitDecode_bitEncode,
      chained_infeasible]⟩

/-- Three machines are malformed: the problem fixes `m = 2`, although the job is schedulable. -/
example : MultiprocessorTaskOpenShopChainsTardinessFeasible
      ((3, [[0]], [([1], 1)], [], 0) : Inst) ∧
    ¬ WellFormed ((3, [[0]], [([1], 1)], [], 0) : Inst) := by
  refine ⟨⟨fun _ _ => 0,
    by
    refine ⟨⟨fun i s s' hne => ?_, fun i s i' s' hne _ => ?_⟩,
      by unfold Prec completionTime; decide⟩
    · fin_cases i; fin_cases s; fin_cases s'
      exact absurd rfl hne
    · fin_cases i; fin_cases s; fin_cases i'; fin_cases s'
      exact absurd rfl hne,
    by decide⟩, fun h => absurd h.1 (by decide)⟩

/-- Processing time `2` is malformed: the schedule counts every operation as unit time. -/
example : ¬ WellFormed ((2, [[0]], [([2], 1)], [], 0) : Inst) := fun h =>
  absurd h.2.2.1 (by unfold UnitJobs; decide)

/-- A repeated arc is malformed. -/
example : ¬ WellFormed ((2, [[0]], [([1], 2), ([1], 1)], [(0, 1), (0, 1)], 0) : Inst) := fun h =>
  absurd h.2.2.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiprocessorTaskOpenShopChainsTardinessDec [true] = false := by
  have h : bitDecode (α := Inst) [true] = none := rfl
  simp [multiprocessorTaskOpenShopChainsTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness
