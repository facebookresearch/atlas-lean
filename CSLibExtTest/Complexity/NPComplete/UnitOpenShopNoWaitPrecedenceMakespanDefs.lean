/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceMakespan

open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
  (UnitFlowShopPrecedenceMakespanInstance WellFormed)
open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : UnitFlowShopPrecedenceMakespanInstance) :
    unitOpenShopNoWaitPrecedenceMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitOpenShopNoWaitPrecedenceMakespanFeasible i := by
  simp [unitOpenShopNoWaitPrecedenceMakespanDec, bitDecode_bitEncode]

open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan (Prec UnitJobs)

/-- A precedence path starts with an arc out of its first job and ends with an arc into its last
job. -/
private theorem path_ends {n : ℕ} (A : List (ℕ × ℕ)) {a b : Fin n}
    (h : Relation.TransGen (Prec A) a b) :
    (∃ x, ((a : ℕ), x) ∈ A) ∧ ∃ y, (y, (b : ℕ)) ∈ A := by
  induction h with
  | single h => exact ⟨⟨_, h⟩, ⟨_, h⟩⟩
  | tail _ h ih => exact ⟨ih.1, ⟨_, h⟩⟩

/-- Two machines, two unit jobs, arcs `A`, bound `K`. -/
private abbrev two (A : List (ℕ × ℕ)) (K : ℕ) : UnitFlowShopPrecedenceMakespanInstance :=
  (2, [[1, 1], [1, 1]], A, K)

private theorem chain_wellFormed (K : ℕ) : WellFormed (two [(0, 1)] K) := by
  refine ⟨Nat.two_pos, by simp [UnitJobs], by simp, fun j h => ?_⟩
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := path_ends _ h
  simp only [List.mem_singleton, Prod.mk.injEq] at hx hy
  omega

/-- Job `0` fills the slots `0, 1` and job `1` the slots `2, 3`, each without a gap. -/
private theorem chain_sched : IsUnitOpenShopSchedule 2 2 [(0, 1)] (fun k j => 2 * j.1 + k.1) ∧
    ∀ j : Fin 2, ∃ s, ∀ k : Fin 2, s ≤ 2 * j.1 + k.1 ∧ 2 * j.1 + k.1 < s + 2 := by
  refine ⟨?_, fun j => ⟨2 * j.1, fun k => by have := k.isLt; omega⟩⟩
  unfold IsUnitOpenShopSchedule Prec Function.Injective
  decide

/-- Job `0`'s operations occupy two different slots, and job `1` starts after both of them, so
job `1` uses slots `2` or later and ends at `4` or later. -/
private theorem chain_bounds (σ : Fin 2 → Fin 2 → ℕ) (h : IsUnitOpenShopSchedule 2 2 [(0, 1)] σ) :
    3 ≤ max (σ ⟨0, by decide⟩ ⟨1, by decide⟩) (σ ⟨1, by decide⟩ ⟨1, by decide⟩) ∧
      1 ≤ max (σ ⟨0, by decide⟩ ⟨0, by decide⟩) (σ ⟨1, by decide⟩ ⟨0, by decide⟩) := by
  obtain ⟨-, hjob, hp⟩ := h
  have n0 : σ ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ σ ⟨1, by decide⟩ ⟨0, by decide⟩ :=
    fun e => absurd (hjob ⟨0, by decide⟩ e) (by decide)
  have n1 : σ ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ σ ⟨1, by decide⟩ ⟨1, by decide⟩ :=
    fun e => absurd (hjob ⟨1, by decide⟩ e) (by decide)
  have p := fun k k' => hp ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Prec]) k k'
  have p00 := p ⟨0, by decide⟩ ⟨0, by decide⟩
  have p01 := p ⟨0, by decide⟩ ⟨1, by decide⟩
  have p10 := p ⟨1, by decide⟩ ⟨0, by decide⟩
  have p11 := p ⟨1, by decide⟩ ⟨1, by decide⟩
  omega

/-- Job `1` follows job `0` and ends at `4`. -/
private theorem chain_four : UnitOpenShopNoWaitPrecedenceMakespanFeasible (two [(0, 1)] 4) :=
  ⟨fun k j => 2 * j.1 + k.1, chain_sched.1, chain_sched.2, by decide⟩

/-- Job `1` ends at `4` or later, past the bound `3`. -/
private theorem chain_three : ¬ UnitOpenShopNoWaitPrecedenceMakespanFeasible (two [(0, 1)] 3) := by
  rintro ⟨σ, h, -, hK⟩
  have b := chain_bounds σ h
  have e0 := hK ⟨0, by decide⟩ ⟨1, by decide⟩
  have e1 := hK ⟨1, by decide⟩ ⟨1, by decide⟩
  change σ _ _ + 1 ≤ 3 at e0 e1
  omega

/-- Without the arc the two jobs overlap, in opposite machine orders, and end by `2`. -/
example : UnitOpenShopNoWaitPrecedenceMakespanFeasible (two [] 2) := by
  refine ⟨fun k j => if k.1 = j.1 then 0 else 1, ?_, fun j => ⟨0, by revert j; decide⟩,
    by decide⟩
  unfold IsUnitOpenShopSchedule Prec Function.Injective
  decide

/-- The decision problem accepts the encoding of the chain with bound `4`. -/
example : unitOpenShopNoWaitPrecedenceMakespanDec (bitEncode (two [(0, 1)] 4)) = true := by
  simp [unitOpenShopNoWaitPrecedenceMakespanDec, bitDecode_bitEncode, chain_wellFormed,
    chain_four]

/-- It rejects the encoding of the well-formed chain with bound `3`. -/
example : WellFormed (two [(0, 1)] 3) ∧
    unitOpenShopNoWaitPrecedenceMakespanDec (bitEncode (two [(0, 1)] 3)) = false :=
  ⟨chain_wellFormed 3, by
    simp [unitOpenShopNoWaitPrecedenceMakespanDec, bitDecode_bitEncode, chain_three]⟩

/-- Malformed: an operation of length `2`, which the unit-time schedule ignores, so the instance
is feasible. -/
example : UnitOpenShopNoWaitPrecedenceMakespanFeasible ((2, [[1, 2]], [], 2) :
      UnitFlowShopPrecedenceMakespanInstance) ∧
    ¬ WellFormed ((2, [[1, 2]], [], 2) : UnitFlowShopPrecedenceMakespanInstance) := by
  refine ⟨⟨fun k _ => k.1, ?_, fun j => ⟨0, by revert j; decide⟩, by decide⟩,
    fun h => absurd h.2.1 (by simp [UnitJobs])⟩
  unfold IsUnitOpenShopSchedule Prec Function.Injective
  decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitOpenShopNoWaitPrecedenceMakespanDec [true] = false := by
  have h : bitDecode (α := UnitFlowShopPrecedenceMakespanInstance) [true] = none := rfl
  simp [unitOpenShopNoWaitPrecedenceMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceMakespan
