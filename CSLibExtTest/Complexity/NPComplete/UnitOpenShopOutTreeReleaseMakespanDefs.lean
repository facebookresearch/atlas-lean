/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitOpenShopOutTreeReleaseMakespanDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopOutTreeReleaseMakespan

open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopOutTreeMaxLateness
  (IsUnitOpenShopSchedule)
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan (Prec UnitJobs)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- One machine, two unit jobs released at `0`, the arc `0 → 1`, and the makespan bound `K`. -/
private abbrev chain (K : ℕ) : UnitOpenShopOutTreeReleaseMakespanInstance :=
  (1, [([1], 0), ([1], 0)], [(0, 1)], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : UnitOpenShopOutTreeReleaseMakespanInstance) :
    unitOpenShopOutTreeReleaseMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitOpenShopOutTreeReleaseMakespanFeasible i := by
  simp [unitOpenShopOutTreeReleaseMakespanDec, bitDecode_bitEncode]

/-- Every path of the arc `0 → 1` runs from job `0` to job `1`. -/
private theorem chain_path {n : ℕ} (a b : Fin n) (h : Relation.TransGen (Prec [(0, 1)]) a b) :
    (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
  have harc : ∀ a b : Fin n, Prec [(0, 1)] a b → (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    intro a b h
    simpa [Prec] using h
  induction h with
  | single h => exact harc _ _ h
  | tail _ h ih => exact ⟨ih.1, (harc _ _ h).2⟩

/-- The chain is well formed: one acyclic arc, so every job has at most one immediate
predecessor. -/
private theorem chain_wellFormed (K : ℕ) : WellFormed (chain K) := by
  refine ⟨⟨by dsimp only; decide, by unfold UnitJobs; dsimp only; decide,
    ⟨by dsimp only; decide, fun j h => ?_⟩, ?_⟩, by simp⟩
  · have := chain_path j j h
    omega
  · intro lt j a b ha hb
    exact Fin.ext ((chain_path _ _ ha.1).1.trans (chain_path _ _ hb.1).1.symm)

/-- Job `j` at time `j`: makespan `2`. -/
private theorem chain_two_feasible : UnitOpenShopOutTreeReleaseMakespanFeasible (chain 2) :=
  ⟨fun _ j => j.1, ⟨by decide, by decide, by unfold Prec; decide⟩, by decide, by decide⟩

/-- The arc puts job `1` at `1` or later, beyond the bound `1`. -/
private theorem chain_one_infeasible :
    ¬ UnitOpenShopOutTreeReleaseMakespanFeasible (chain 1) := by
  rintro ⟨σ, ⟨-, -, hprec⟩, -, hK⟩
  have h := hprec 0 1 (by unfold Prec; decide) 0 0
  have b := hK 0 1
  change σ 0 0 + 1 ≤ σ 0 1 at h
  change σ 0 1 + 1 ≤ 1 at b
  omega

/-- A job cannot start before its release date: released at `2`, it ends at `3 > 2`. -/
example : ¬ UnitOpenShopOutTreeReleaseMakespanFeasible (1, [([1], 2)], [], 2) := by
  rintro ⟨σ, -, hr, hK⟩
  have r := hr 0 0
  have k := hK 0 0
  change 2 ≤ σ 0 0 at r
  change σ 0 0 + 1 ≤ 2 at k
  omega

/-- The decision problem accepts the encoding of `chain 2`. -/
example : unitOpenShopOutTreeReleaseMakespanDec (bitEncode (chain 2)) = true := by
  simp [unitOpenShopOutTreeReleaseMakespanDec, bitDecode_bitEncode, chain_wellFormed,
    chain_two_feasible]

/-- It rejects the encoding of the well-formed instance `chain 1`. -/
example : WellFormed (chain 1) ∧
    unitOpenShopOutTreeReleaseMakespanDec (bitEncode (chain 1)) = false :=
  ⟨chain_wellFormed 1, by
    simp [unitOpenShopOutTreeReleaseMakespanDec, bitDecode_bitEncode, chain_one_infeasible]⟩

/-- Malformed but feasible: with no jobs the empty schedule meets the bound `0`, and the
decision problem rejects the instance only through `WellFormed`, which asks for a job. -/
example : UnitOpenShopOutTreeReleaseMakespanFeasible (1, [], [], 0) ∧
    unitOpenShopOutTreeReleaseMakespanDec
      (bitEncode ((1, [], [], 0) : UnitOpenShopOutTreeReleaseMakespanInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], [], 0) : UnitOpenShopOutTreeReleaseMakespanInstance) :=
    fun h => h.2 rfl
  refine ⟨⟨fun _ _ => 0, ⟨by decide, by decide, by unfold Prec; decide⟩, by decide, by decide⟩,
    ?_⟩
  simp [unitOpenShopOutTreeReleaseMakespanDec, bitDecode_bitEncode, hw]

/-- Every path of the arcs `0 → 2` and `1 → 2` starts at job `0` or `1` and ends at job `2`. -/
private theorem join_path {n : ℕ} (a b : Fin n)
    (h : Relation.TransGen (Prec [(0, 2), (1, 2)]) a b) :
    ((a : ℕ) = 0 ∨ (a : ℕ) = 1) ∧ (b : ℕ) = 2 := by
  have harc : ∀ a b : Fin n, Prec [(0, 2), (1, 2)] a b →
      ((a : ℕ) = 0 ∨ (a : ℕ) = 1) ∧ (b : ℕ) = 2 := by
    intro a b h
    simp only [Prec, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    omega
  induction h with
  | single h => exact harc _ _ h
  | tail _ h ih => exact ⟨ih.1, (harc _ _ h).2⟩

/-- Malformed: job `2` with the two immediate predecessors `0` and `1` (an in-tree). -/
example : ¬ WellFormed
    ((1, [([1], 0), ([1], 0), ([1], 0)], [(0, 2), (1, 2)], 9) :
      UnitOpenShopOutTreeReleaseMakespanInstance) := by
  intro h
  have himm : ∀ a : Fin 3, (a : ℕ) < 2 →
      Relation.TransGen (Prec [(0, 2), (1, 2)]) a ⟨2, by decide⟩ ∧
        ∀ c, ¬ (Relation.TransGen (Prec [(0, 2), (1, 2)]) a c ∧
          Relation.TransGen (Prec [(0, 2), (1, 2)]) c ⟨2, by decide⟩) := by
    intro a ha
    refine ⟨.single ?_, fun c ⟨h1, h2⟩ => ?_⟩
    · unfold Prec
      fin_cases a <;> simp_all
    have := (join_path _ _ h1).2
    have := (join_path _ _ h2).1
    omega
  exact absurd (h.1.2.2.2 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
    (himm ⟨0, by decide⟩ (by decide)) (himm ⟨1, by decide⟩ (by decide))) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitOpenShopOutTreeReleaseMakespanDec [true] = false := by
  have h : bitDecode (α := UnitOpenShopOutTreeReleaseMakespanInstance) [true] = none := rfl
  simp [unitOpenShopOutTreeReleaseMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopOutTreeReleaseMakespan
