/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : UnitFlowShopPrecedenceMakespanInstance) :
    unitFlowShopPrecedenceMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitFlowShopPrecedenceMakespanFeasible i := by
  simp [unitFlowShopPrecedenceMakespanDec, bitDecode_bitEncode]

/-- A precedence path starts with an arc out of its first job and ends with an arc into its last
job. -/
private theorem path_ends {n : ℕ} (A : List (ℕ × ℕ)) {a b : Fin n}
    (h : Relation.TransGen (Prec A) a b) :
    (∃ x, ((a : ℕ), x) ∈ A) ∧ ∃ y, (y, (b : ℕ)) ∈ A := by
  induction h with
  | single h => exact ⟨⟨_, h⟩, ⟨_, h⟩⟩
  | tail _ h ih => exact ⟨ih.1, ⟨_, h⟩⟩

/-- On the one arc `0 → 1`, a path runs from `0` to `1`. -/
private theorem path_arc {n : ℕ} {a b : Fin n} (h : Relation.TransGen (Prec [(0, 1)]) a b) :
    (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := path_ends _ h
  simp only [List.mem_singleton, Prod.mk.injEq] at hx hy
  exact ⟨hx.1, hy.2⟩

/-- Two machines, two unit jobs, arcs `A`, makespan bound `K`. -/
private abbrev two (A : List (ℕ × ℕ)) (K : ℕ) : UnitFlowShopPrecedenceMakespanInstance :=
  (2, [[1, 1], [1, 1]], A, K)

private theorem chain_wellFormed (K : ℕ) : WellFormed (two [(0, 1)] K) :=
  ⟨Nat.two_pos, by simp [UnitJobs], by simp, fun j h => by have := path_arc h; omega⟩

/-- Job `1` starts on machine `0` when job `0` leaves machine `1`, and ends at `4`. -/
private theorem chain_four : UnitFlowShopPrecedenceMakespanFeasible (two [(0, 1)] 4) := by
  refine ⟨fun k j => 2 * j.1 + k.1, ⟨by unfold Function.Injective; decide, by decide,
    fun a b h k k' => ?_⟩, by decide⟩
  have := path_arc (.single h)
  have hk := k.isLt
  have hk' := k'.isLt
  change _ < 2 at hk hk'
  change 2 * (a : ℕ) + k + 1 ≤ 2 * (b : ℕ) + k'
  omega

/-- Every operation of job `1` follows every operation of job `0`, so job `1` ends at `4`. -/
private theorem chain_three : ¬ UnitFlowShopPrecedenceMakespanFeasible (two [(0, 1)] 3) := by
  rintro ⟨σ, ⟨-, hord, hp⟩, hK⟩
  have o0 := hord ⟨0, by decide⟩ (by decide) ⟨0, by decide⟩
  have o1 := hord ⟨0, by decide⟩ (by decide) ⟨1, by decide⟩
  have p := hp ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Prec]) ⟨1, by decide⟩ ⟨0, by decide⟩
  have e := hK ⟨1, by decide⟩ ⟨1, by decide⟩
  change σ ⟨0, by decide⟩ ⟨0, by decide⟩ + 1 ≤ σ ⟨1, by decide⟩ ⟨0, by decide⟩ at o0
  change σ ⟨0, by decide⟩ ⟨1, by decide⟩ + 1 ≤ σ ⟨1, by decide⟩ ⟨1, by decide⟩ at o1
  change σ _ _ + 1 ≤ 3 at e
  omega

/-- Without the arc the jobs overlap and end by `3`. -/
example : UnitFlowShopPrecedenceMakespanFeasible (two [] 3) :=
  ⟨fun k j => j.1 + k.1, ⟨by unfold Function.Injective; decide, by decide,
    fun a b h => by simp [Prec] at h⟩, by decide⟩

/-- The decision problem accepts the encoding of the chain with bound `4`. -/
example : unitFlowShopPrecedenceMakespanDec (bitEncode (two [(0, 1)] 4)) = true := by
  simp [unitFlowShopPrecedenceMakespanDec, bitDecode_bitEncode, chain_wellFormed, chain_four]

/-- It rejects the encoding of the well-formed chain with bound `3`. -/
example : WellFormed (two [(0, 1)] 3) ∧
    unitFlowShopPrecedenceMakespanDec (bitEncode (two [(0, 1)] 3)) = false :=
  ⟨chain_wellFormed 3, by
    simp [unitFlowShopPrecedenceMakespanDec, bitDecode_bitEncode, chain_three]⟩

/-- Malformed: an operation of length `2`, which the unit-time schedule ignores, so the
instance is feasible. -/
example : UnitFlowShopPrecedenceMakespanFeasible ((2, [[1, 2]], [], 2) :
      UnitFlowShopPrecedenceMakespanInstance) ∧
    ¬ WellFormed ((2, [[1, 2]], [], 2) : UnitFlowShopPrecedenceMakespanInstance) :=
  ⟨⟨fun k _ => k.1, ⟨by unfold Function.Injective; decide, by decide,
    fun a b h => by simp [Prec] at h⟩, by decide⟩, fun h => by
      have := h.2.1; unfold UnitJobs at this; revert this; decide⟩

/-- Malformed: the cycle `0 → 1 → 0`, or no machines. -/
example : ¬ WellFormed (two [(0, 1), (1, 0)] 9) ∧
    ¬ WellFormed ((0, [], [], 1) : UnitFlowShopPrecedenceMakespanInstance) :=
  ⟨fun h => h.2.2.2 ⟨0, by decide⟩ (.tail (b := ⟨1, by decide⟩) (.single (by simp [Prec]))
    (by simp [Prec])), fun h => absurd h.1 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitFlowShopPrecedenceMakespanDec [true] = false := by
  have h : bitDecode (α := UnitFlowShopPrecedenceMakespanInstance) [true] = none := rfl
  simp [unitFlowShopPrecedenceMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
