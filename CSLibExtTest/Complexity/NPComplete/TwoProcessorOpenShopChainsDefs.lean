/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopChainsDefs
import Mathlib.Order.Interval.Set.Disjoint

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopChains

open MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling (OpenShopSchedulingInstance)
open MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling
  (IsOpenShopSchedule taskLength)
open MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs (ChainsWellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : TwoProcessorOpenShopChainsInstance) :
    twoProcessorOpenShopChainsDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorOpenShopChainsFeasible i := by
  simp [twoProcessorOpenShopChainsDec, bitDecode_bitEncode]

/-- Arcs that increase the job index form no cycle. -/
private theorem acyclic_of_lt (l : List (ℕ × ℕ)) (h : ∀ a ∈ l, a.1 < a.2) (i : ℕ) :
    ¬ Relation.TransGen (fun i j => (i, j) ∈ l) i i := by
  have key : ∀ a b, Relation.TransGen (fun i j => (i, j) ∈ l) a b → a < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact fun hi => lt_irrefl i (key i i hi)

/-- The two tasks of job `j` occupy disjoint intervals. -/
private theorem job_disjoint (i : OpenShopSchedulingInstance) (σ : Fin i.1 → Fin i.2.1.length → ℕ)
    (h : IsOpenShopSchedule i σ) (j : Fin i.2.1.length) (p q : Fin i.1) (hpq : p ≠ q) :
    min (σ p j + taskLength i p j) (σ q j + taskLength i q j) ≤ max (σ p j) (σ q j) :=
  Set.Ico_disjoint_Ico.mp (h.2.2.1 j p q hpq)

/-- Two jobs of two unit tasks on two processors, arcs `arcs`, deadline `D`. -/
private abbrev two (arcs : List (ℕ × ℕ)) (D : ℕ) : TwoProcessorOpenShopChainsInstance :=
  ((2, [[1, 1], [1, 1]], D), arcs)

private theorem chain_wellFormed (D : ℕ) (hD : 0 < D) : WellFormed (two [(0, 1)] D) :=
  ⟨⟨Nat.two_pos, by simp, hD⟩, rfl, by simp, by simp, by simp, by simp,
    acyclic_of_lt _ (by simp)⟩

/-- Job `0` runs on `[0, 2)` and job `1` on `[2, 4)`. -/
private theorem chain_four : TwoProcessorOpenShopChainsFeasible (two [(0, 1)] 4) := by
  refine ⟨fun p j => 2 * j.1 + p.1, ?_, by unfold taskLength; decide⟩
  simp only [IsOpenShopSchedule, Set.Ico_disjoint_Ico, Function.Injective]
  unfold taskLength
  decide

/-- Job `0` needs two time units, and job `1` starts after both of its tasks and needs two more,
so the deadline `3` fails. -/
private theorem chain_three : ¬ TwoProcessorOpenShopChainsFeasible (two [(0, 1)] 3) := by
  rintro ⟨σ, h, hc⟩
  have d0 := job_disjoint _ σ h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have d1 := job_disjoint _ σ h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have c00 := hc ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp) ⟨0, by decide⟩ ⟨0, by decide⟩
  have c01 := hc ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp) ⟨0, by decide⟩ ⟨1, by decide⟩
  have c10 := hc ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp) ⟨1, by decide⟩ ⟨0, by decide⟩
  have c11 := hc ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp) ⟨1, by decide⟩ ⟨1, by decide⟩
  have e0 := h.2.2.2 ⟨0, by decide⟩ ⟨1, by decide⟩
  have e1 := h.2.2.2 ⟨1, by decide⟩ ⟨1, by decide⟩
  change min (σ _ _ + 1) (σ _ _ + 1) ≤ max (σ _ _) (σ _ _) at d0 d1
  change σ _ _ + 1 ≤ σ _ _ at c00 c01 c10 c11
  change σ _ _ + 1 ≤ 3 at e0 e1
  omega

/-- Without the arc the two jobs fit by `2`, in opposite processor orders. -/
example : TwoProcessorOpenShopChainsFeasible (two [] 2) := by
  refine ⟨fun p j => if p.1 = j.1 then 0 else 1, ?_, by simp⟩
  simp only [IsOpenShopSchedule, Set.Ico_disjoint_Ico, Function.Injective]
  unfold taskLength
  decide

/-- The decision problem accepts the encoding of the chain with deadline `4`. -/
example : twoProcessorOpenShopChainsDec (bitEncode (two [(0, 1)] 4)) = true := by
  simp [twoProcessorOpenShopChainsDec, bitDecode_bitEncode, chain_wellFormed 4 (by decide),
    chain_four]

/-- It rejects the encoding of the well-formed chain with deadline `3`. -/
example : WellFormed (two [(0, 1)] 3) ∧
    twoProcessorOpenShopChainsDec (bitEncode (two [(0, 1)] 3)) = false :=
  ⟨chain_wellFormed 3 (by decide), by
    simp [twoProcessorOpenShopChainsDec, bitDecode_bitEncode, chain_three]⟩

/-- Malformed: the arc `(0, 0)` from a job to itself, a cycle. -/
example : ¬ WellFormed (two [(0, 0)] 9) := fun h => h.2.2.2.2.2.2 0 (.single (by simp))

/-- Malformed: three processors. -/
example : ¬ WellFormed (((3, [[1, 1, 1]], 3), []) : TwoProcessorOpenShopChainsInstance) :=
  fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorOpenShopChainsDec [true] = false := by
  have h : bitDecode (α := TwoProcessorOpenShopChainsInstance) [true] = none := rfl
  simp [twoProcessorOpenShopChainsDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopChains
