/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion

open MPMOpenShopTwoMachinesUnitChainsWeightedCompletion
  (MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance)
open MPTFlowShopTwoMachinesUnitChainsLateJobs (WellFormed)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTPrecedenceSchedule IsMPTFlowShopSchedule)
open F3UnitChainsLateJobs (ChainsWellFormed)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance) :
    mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ MPTFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible i := by
  simp [mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec, bitDecode_bitEncode]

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
private abbrev Inst : Type := MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance

/-- One stage on machine `0` and one job. -/
private abbrev yesI : Inst := ([[0]], [1], [], 1)

/-- One stage on machine `0` and one job, with a tighter target. -/
private abbrev noI : Inst := ([[0]], [1], [], 0)

/-- One stage on machine `0` and two jobs, unordered. -/
private abbrev freeI : Inst := ([[0]], [1, 3], [], 5)

/-- One stage on machine `0` and two jobs, chained `0 → 1`. -/
private abbrev chainI : Inst := ([[0]], [1, 3], [(0, 1)], 5)

/-- One job of weight `1` completes at `1`: accepted with `K = 1`. -/
example : mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec (bitEncode yesI) = true := by
  have hw : WellFormed yesI := wf_of _ (by unfold StagesWellFormed; decide) _ _ _ (by decide)
  have hf : MPTFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible yesI :=
    ⟨fun _ _ => 0,
      by
        refine ⟨⟨by decide, fun i s i' s' hne _ => ?_⟩, by unfold Prec completionTime; decide⟩
        fin_cases i; fin_cases s; fin_cases i'; fin_cases s'
        exact absurd rfl hne,
      by decide⟩
  simp [mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec, bitDecode_bitEncode, hw, hf]

/-- One job of weight `1` completes at `1` at the earliest, above `K = 0`: rejected. -/
private theorem one_infeasible :
    ¬ MPTFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible noI := by
  rintro ⟨σ, -, hc⟩
  have h0 := le_completion σ ⟨0, by decide⟩ ⟨0, by decide⟩
  have hs := (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ ⟨0, by decide⟩)).trans hc
  simp at hs h0
  omega

/-- The decision problem rejects the well-formed one-job instance. -/
example : WellFormed noI ∧
    mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec (bitEncode noI) = false :=
  ⟨wf_of _ (by unfold StagesWellFormed; decide) _ _ _ (by decide),
    by simp [mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec, bitDecode_bitEncode,
      one_infeasible]⟩

/-- Without a chain job `1` (weight `3`) runs first: total `3 · 1 + 1 · 2 = 5`. -/
example : MPTFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible freeI :=
  ⟨![![1], ![0]],
    by
      refine ⟨⟨by decide, fun i s i' s' hne _ => ?_⟩, by unfold Prec completionTime; decide⟩
      fin_cases i <;> fin_cases s <;> fin_cases i' <;> fin_cases s' <;>
        first | exact absurd rfl hne | decide,
    by decide⟩

/-- With the chain `0 → 1`, job `1` completes at `2` at the earliest: `1 + 3 · 2 = 7 > 5`. -/
private theorem chained_infeasible :
    ¬ MPTFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible chainI := by
  rintro ⟨σ, hS, hc⟩
  have h01 := hS.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Prec]) ⟨0, by decide⟩
  have h0 := le_completion σ ⟨0, by decide⟩ ⟨0, by decide⟩
  have h1 := le_completion σ ⟨1, by decide⟩ ⟨0, by decide⟩
  have hs := (Finset.sum_le_sum_of_subset (f := fun j => _)
    (Finset.subset_univ {⟨0, by decide⟩, ⟨1, by decide⟩})).trans hc
  rw [Finset.sum_pair (by decide)] at hs
  simp at hs h0 h1 h01
  omega

/-- The decision problem rejects the well-formed chained instance. -/
example : WellFormed chainI ∧
    mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec (bitEncode chainI) = false :=
  ⟨wf_of _ (by unfold StagesWellFormed; decide) _ _ _ (by decide),
    by simp [mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec, bitDecode_bitEncode,
      chained_infeasible]⟩

/-- A machine index outside `0, 1` is malformed, although a schedule exists. -/
example : MPTFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible ([[2]], [1], [], 1) ∧
    ¬ WellFormed (([[2]], [1], [], 1) : Inst) := by
  refine ⟨⟨fun _ _ => 0,
    by
      refine ⟨⟨by decide, fun i s i' s' hne _ => ?_⟩, by unfold Prec completionTime; decide⟩
      fin_cases i; fin_cases s; fin_cases i'; fin_cases s'
      exact absurd rfl hne,
    by decide⟩, ?_⟩
  rintro ⟨⟨-, h, -⟩, -⟩
  exact absurd (h [2] (by simp) 2 (by simp)) (by decide)

/-- An empty machine set is allowed: the environment needs no nonempty machine sets. -/
example : WellFormed (([[]], [1], [], 1) : Inst) :=
  wf_of _ (by unfold StagesWellFormed; decide) _ _ _ (by decide)

/-- Two stages with the same machine set are malformed. -/
example : ¬ WellFormed (([[0], [0]], [1], [], 1) : Inst) := by
  rintro ⟨⟨-, -, h⟩, -⟩
  exact absurd h (by decide)

/-- A repeated arc is malformed. -/
example : ¬ WellFormed (([[0]], [1, 3], [(0, 1), (0, 1)], 5) : Inst) := by
  rintro ⟨-, h, -⟩
  exact absurd h (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := Inst) [true] = none := rfl
  simp [mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion
