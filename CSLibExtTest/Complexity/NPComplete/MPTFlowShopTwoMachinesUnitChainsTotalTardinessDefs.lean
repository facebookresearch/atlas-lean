/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsTotalTardinessDefs
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsTotalTardiness

open MPMOpenShopTwoMachinesUnitChainsLateJobs (MPMOpenShopTwoMachinesUnitChainsLateJobsInstance)
open MPTFlowShopTwoMachinesUnitChainsLateJobs (WellFormed)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTPrecedenceSchedule IsMPTFlowShopSchedule)
open F3UnitChainsLateJobs (ChainsWellFormed)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MPMOpenShopTwoMachinesUnitChainsLateJobsInstance) :
    mptFlowShopTwoMachinesUnitChainsTotalTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ MPTFlowShopTwoMachinesUnitChainsTotalTardinessFeasible i := by
  simp [mptFlowShopTwoMachinesUnitChainsTotalTardinessDec, bitDecode_bitEncode]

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

/-- A two-machine environment with duplicate-free arcs, each from a smaller to a larger job and
with distinct sources and targets, is well formed. -/
private theorem wf_of (μ : List (List ℕ)) (hμ : StagesWellFormed 2 μ)
    (v : List ℕ) (chains : List (ℕ × ℕ)) (K : ℕ)
    (hc : chains.Nodup ∧ (∀ a ∈ chains, a.1 < v.length ∧ a.2 < v.length) ∧
      (∀ a ∈ chains, ∀ b ∈ chains, a.1 = b.1 → a = b) ∧
      (∀ a ∈ chains, ∀ b ∈ chains, a.2 = b.2 → a = b) ∧ ∀ a ∈ chains, a.1 < a.2) :
    WellFormed (μ, v, chains, K) :=
  ⟨hμ, ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, acyclic_of_increasing _ hc.2.2.2.2⟩⟩

/-- The instance type. -/
private abbrev Inst : Type := MPMOpenShopTwoMachinesUnitChainsLateJobsInstance

/-- One stage on machine `0` and one job. -/
private abbrev yesI : Inst := ([[0]], [1], [], 0)

/-- One stage on machine `0` and one job, with a tighter target. -/
private abbrev noI : Inst := ([[0]], [0], [], 0)

/-- One stage on machine `0` and two jobs, unordered. -/
private abbrev freeI : Inst := ([[0]], [2, 1], [], 0)

/-- One stage on machine `0` and two jobs, chained `0 → 1`. -/
private abbrev chainI : Inst := ([[0]], [2, 1], [(0, 1)], 0)

/-- One job due at `1` completes at `1`: total tardiness `0`, accepted with `K = 0`. -/
example : mptFlowShopTwoMachinesUnitChainsTotalTardinessDec (bitEncode yesI) = true := by
  have hw : WellFormed yesI := wf_of _ (by unfold StagesWellFormed; decide) _ _ _ (by decide)
  have hf : MPTFlowShopTwoMachinesUnitChainsTotalTardinessFeasible yesI :=
    ⟨fun _ _ => 0,
      by
        refine ⟨⟨by decide, fun i s i' s' hne _ => ?_⟩, by unfold Prec completionTime; decide⟩
        fin_cases i; fin_cases s; fin_cases i'; fin_cases s'
        exact absurd rfl hne,
      by decide⟩
  simp [mptFlowShopTwoMachinesUnitChainsTotalTardinessDec, bitDecode_bitEncode, hw, hf]

/-- One job due at `0` completes at `1` at the earliest: tardiness `1 > 0`, rejected. -/
private theorem one_infeasible :
    ¬ MPTFlowShopTwoMachinesUnitChainsTotalTardinessFeasible noI := by
  rintro ⟨σ, -, hc⟩
  have h0 := le_completion σ ⟨0, by decide⟩ ⟨0, by decide⟩
  have hs := (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ ⟨0, by decide⟩)).trans hc
  simp at hs h0
  omega

/-- The decision problem rejects the well-formed one-job instance. -/
example : WellFormed noI ∧
    mptFlowShopTwoMachinesUnitChainsTotalTardinessDec (bitEncode noI) = false :=
  ⟨wf_of _ (by unfold StagesWellFormed; decide) _ _ _ (by decide),
    by simp [mptFlowShopTwoMachinesUnitChainsTotalTardinessDec, bitDecode_bitEncode,
      one_infeasible]⟩

/-- Without a chain job `1` runs first: total tardiness `0`. -/
example : MPTFlowShopTwoMachinesUnitChainsTotalTardinessFeasible freeI :=
  ⟨![![1], ![0]],
    by
      refine ⟨⟨by decide, fun i s i' s' hne _ => ?_⟩, by unfold Prec completionTime; decide⟩
      fin_cases i <;> fin_cases s <;> fin_cases i' <;> fin_cases s' <;>
        first | exact absurd rfl hne | decide,
    by decide⟩

/-- With the chain `0 → 1`, job `1` completes at `2` at the earliest: tardiness `1 > 0`. -/
private theorem chained_infeasible :
    ¬ MPTFlowShopTwoMachinesUnitChainsTotalTardinessFeasible chainI := by
  rintro ⟨σ, hS, hc⟩
  have h01 := hS.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Prec]) ⟨0, by decide⟩
  have h0 := le_completion σ ⟨0, by decide⟩ ⟨0, by decide⟩
  have h1 := le_completion σ ⟨1, by decide⟩ ⟨0, by decide⟩
  have hs := (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ ⟨1, by decide⟩)).trans hc
  simp at hs h0 h1 h01
  omega

/-- The decision problem rejects the well-formed chained instance. -/
example : WellFormed chainI ∧
    mptFlowShopTwoMachinesUnitChainsTotalTardinessDec (bitEncode chainI) = false :=
  ⟨wf_of _ (by unfold StagesWellFormed; decide) _ _ _ (by decide),
    by simp [mptFlowShopTwoMachinesUnitChainsTotalTardinessDec, bitDecode_bitEncode,
      chained_infeasible]⟩

/-- A machine index outside `0, 1` is malformed, although a schedule exists. -/
example : MPTFlowShopTwoMachinesUnitChainsTotalTardinessFeasible ([[2]], [1], [], 0) ∧
    ¬ WellFormed (([[2]], [1], [], 0) : Inst) := by
  refine ⟨⟨fun _ _ => 0,
    by
      refine ⟨⟨by decide, fun i s i' s' hne _ => ?_⟩, by unfold Prec completionTime; decide⟩
      fin_cases i; fin_cases s; fin_cases i'; fin_cases s'
      exact absurd rfl hne,
    by decide⟩, ?_⟩
  rintro ⟨⟨-, h, -⟩, -⟩
  exact absurd (h [2] (by simp) 2 (by simp)) (by decide)

/-- An empty machine set is allowed: the environment needs no nonempty machine sets. -/
example : WellFormed (([[]], [1], [], 0) : Inst) :=
  wf_of _ (by unfold StagesWellFormed; decide) _ _ _ (by decide)

/-- Two stages with the same machine set are malformed. -/
example : ¬ WellFormed (([[0], [0]], [1], [], 0) : Inst) := by
  rintro ⟨⟨-, -, h⟩, -⟩
  exact absurd h (by decide)

/-- A repeated arc is malformed. -/
example : ¬ WellFormed (([[0]], [2, 1], [(0, 1), (0, 1)], 0) : Inst) := by
  rintro ⟨-, h, -⟩
  exact absurd h (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : mptFlowShopTwoMachinesUnitChainsTotalTardinessDec [true] = false := by
  have h : bitDecode (α := Inst) [true] = none := rfl
  simp [mptFlowShopTwoMachinesUnitChainsTotalTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsTotalTardiness
