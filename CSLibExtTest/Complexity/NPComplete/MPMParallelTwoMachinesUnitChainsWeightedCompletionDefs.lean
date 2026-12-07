/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletionDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion

open MultiPurposeJobShopThreeJobs (Operation opLength eligible IsMPMJobShopSchedule MPMWellFormed)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)
open MultipurposeParallelTwoMachinesUnitChainsMakespan
  (MultipurposeParallelTwoMachinesUnitChainsMakespanInstance IsChains)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MPMParallelTwoMachinesUnitChainsWeightedCompletionInstance) :
    mpmParallelTwoMachinesUnitChainsWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible i := by
  simp [mpmParallelTwoMachinesUnitChainsWeightedCompletionDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := MPMParallelTwoMachinesUnitChainsWeightedCompletionInstance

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

/-- With at most the arc `0 → 1`, every job has at most one immediate successor and one
immediate predecessor. -/
private theorem isChains_of (i : MultipurposeParallelTwoMachinesUnitChainsMakespanInstance)
    (h : i.2 = [] ∨ i.2 = [(0, 1)]) : IsChains i := by
  have src : ∀ a b : Fin i.1.2.1.length, ImmediatePredecessor i.2 a b → (a : ℕ) = 0 := by
    intro a b hab
    obtain ⟨x, hx, -⟩ := Relation.TransGen.head'_iff.1 hab.1
    rcases h with h | h <;> simp [Prec, h] at hx
    exact hx.1
  have tgt : ∀ a b : Fin i.1.2.1.length, ImmediatePredecessor i.2 a b → (b : ℕ) = 1 := by
    intro a b hab
    obtain ⟨x, -, hx⟩ := Relation.TransGen.tail'_iff.1 hab.1
    rcases h with h | h <;> simp [Prec, h] at hx
    exact hx.2
  exact ⟨fun j a b ha hb => Fin.ext ((tgt _ _ ha).trans (tgt _ _ hb).symm),
    fun j a b ha hb => Fin.ext ((src _ _ ha).trans (src _ _ hb).symm)⟩

/-- One unit job eligible on machine `1`, weight `1`, bound `K`. -/
private abbrev one (K : ℕ) : Inst := (((2, [[(1, [1])]], K), []), [1])

/-- Two unit jobs eligible on either machine, weights `1`, arcs `A`, bound `K`. -/
private abbrev two (A : List (ℕ × ℕ)) (K : ℕ) : Inst :=
  (((2, [[(1, [1, 2])], [(1, [1, 2])]], K), A), [1, 1])

/-- The one-job instance is well formed. -/
private theorem one_wellFormed (K : ℕ) : WellFormed (one K) :=
  ⟨⟨by unfold MPMWellFormed; simp, by simp, ⟨by simp, acyclic_of_increasing _ (by simp)⟩,
    isChains_of _ (Or.inl rfl)⟩, rfl⟩

/-- The two-job instance with arcs `[]` or `[(0, 1)]` is well formed. -/
private theorem two_wellFormed (A : List (ℕ × ℕ)) (hA : A = [] ∨ A = [(0, 1)]) (K : ℕ) :
    WellFormed (two A K) := by
  refine ⟨⟨by unfold MPMWellFormed; simp, by simp, ⟨?_, acyclic_of_increasing _ ?_⟩,
    isChains_of _ hA⟩, rfl⟩ <;> rcases hA with rfl | rfl <;> simp

/-- The job runs at `0` on machine `1` and completes at `1`: weighted completion `1`, accepted
with `K = 1`. -/
example : mpmParallelTwoMachinesUnitChainsWeightedCompletionDec (bitEncode (one 1)) = true := by
  have hf : MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible (one 1) :=
    ⟨fun _ => 1, fun _ => 0, by unfold IsMPMJobShopSchedule eligible opLength; decide,
      by unfold Prec; decide, by unfold weight opLength; decide⟩
  simp [mpmParallelTwoMachinesUnitChainsWeightedCompletionDec, bitDecode_bitEncode,
    one_wellFormed, hf]

/-- The unit job of weight `1` completes at `1` at the earliest, above `K = 0`. -/
private theorem one_zero_infeasible :
    ¬ MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible (one 0) := by
  rintro ⟨a, σ, -, -, h⟩
  have := (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ : Operation (one 0).1.1))).trans h
  simp [weight, opLength] at this

/-- The decision problem rejects the well-formed one-job instance with `K = 0`. -/
example : WellFormed (one 0) ∧
    mpmParallelTwoMachinesUnitChainsWeightedCompletionDec (bitEncode (one 0)) = false :=
  ⟨one_wellFormed 0, by
    simp [mpmParallelTwoMachinesUnitChainsWeightedCompletionDec, bitDecode_bitEncode,
      one_zero_infeasible]⟩

/-- Without arcs the two jobs run at `0` on machines `1` and `2`: total `2`. -/
example : MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible (two [] 2) :=
  ⟨fun t => t.1 + 1, fun _ => 0, by unfold IsMPMJobShopSchedule eligible opLength; decide,
    by unfold Prec; decide, by unfold weight opLength; decide⟩

/-- With the arc `0 → 1`, job `1` starts after job `0` completes: total at least `3 > 2`. -/
private theorem chained_infeasible :
    ¬ MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible (two [(0, 1)] 2) := by
  rintro ⟨a, σ, -, hp, h⟩
  let t0 : Operation (two [(0, 1)] 2).1.1 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let t1 : Operation (two [(0, 1)] 2).1.1 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  have p := hp t0 t1 (by simp [Prec, t0, t1])
  have hs := (Finset.sum_le_sum_of_subset (f := fun t => weight (two [(0, 1)] 2) t.1 *
    (σ t + opLength (two [(0, 1)] 2).1.1 t)) (Finset.subset_univ {t0, t1})).trans h
  rw [Finset.sum_pair (by decide)] at hs
  simp [weight, opLength, t0, t1] at hs p
  omega

/-- The decision problem rejects the well-formed chained instance with `K = 2`. -/
example : WellFormed (two [(0, 1)] 2) ∧
    mpmParallelTwoMachinesUnitChainsWeightedCompletionDec (bitEncode (two [(0, 1)] 2)) = false :=
  ⟨two_wellFormed _ (Or.inr rfl) 2, by
    simp [mpmParallelTwoMachinesUnitChainsWeightedCompletionDec, bitDecode_bitEncode,
      chained_infeasible]⟩

/-- A missing weight reads as `0`, so the job costs nothing; one weight per job is required. -/
example : MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible
      (((2, [[(1, [1])]], 0), []), []) ∧
    ¬ WellFormed ((((2, [[(1, [1])]], 0), []), []) : Inst) :=
  ⟨⟨fun _ => 1, fun _ => 0, by unfold IsMPMJobShopSchedule eligible opLength; decide,
      by unfold Prec; decide, by unfold weight opLength; decide⟩,
    fun h => absurd h.2 (by decide)⟩

/-- A job with two operations is malformed: every job has exactly one. -/
example : ¬ WellFormed ((((2, [[(1, [1]), (1, [2])]], 2), []), [1]) : Inst) := fun h =>
  absurd (h.1.2.1 _ (List.mem_singleton_self _)).1 (by decide)

/-- A machine outside `{1, 2}` is malformed. -/
example : ¬ WellFormed ((((2, [[(1, [3])]], 1), []), [1]) : Inst) := fun h =>
  absurd h.1.1 (by unfold MPMWellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : mpmParallelTwoMachinesUnitChainsWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := Inst) [true] = none := rfl
  simp [mpmParallelTwoMachinesUnitChainsWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
