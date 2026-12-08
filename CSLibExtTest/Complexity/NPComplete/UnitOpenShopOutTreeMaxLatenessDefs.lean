/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitOpenShopOutTreeMaxLatenessDefs

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopOutTreeMaxLateness

open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopOutTreeMaxLateness
  (UnitFlowShopOutTreeMaxLatenessInstance WellFormed toInt)
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan (Prec)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : UnitFlowShopOutTreeMaxLatenessInstance) :
    unitOpenShopOutTreeMaxLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitOpenShopOutTreeMaxLatenessFeasible i := by
  simp [unitOpenShopOutTreeMaxLatenessDec, bitDecode_bitEncode]

/-- A precedence path starts with an arc out of its first job and ends with an arc into its last
job. -/
private theorem path_ends {n : ℕ} (A : List (ℕ × ℕ)) {a b : Fin n}
    (h : Relation.TransGen (Prec A) a b) :
    (∃ x, ((a : ℕ), x) ∈ A) ∧ ∃ y, (y, (b : ℕ)) ∈ A := by
  induction h with
  | single h => exact ⟨⟨_, h⟩, ⟨_, h⟩⟩
  | tail _ h ih => exact ⟨ih.1, ⟨_, h⟩⟩

/-- Without arcs there is no precedence path. -/
private theorem no_path {n : ℕ} {a b : Fin n} (h : Relation.TransGen (Prec []) a b) : False := by
  obtain ⟨⟨x, hx⟩, -⟩ := path_ends _ h
  simp at hx

/-- With arcs `0 → 2` and `1 → 2` on three jobs, both arcs are immediate. -/
private theorem two_pred_imm (a : Fin 3)
    (hm : ((a : ℕ), (2 : ℕ)) ∈ ([(0, 2), (1, 2)] : List (ℕ × ℕ))) :
    Relation.TransGen (Prec [(0, 2), (1, 2)]) a ⟨2, by decide⟩ ∧
      ∀ c, ¬ (Relation.TransGen (Prec [(0, 2), (1, 2)]) a c ∧
        Relation.TransGen (Prec [(0, 2), (1, 2)]) c ⟨2, by decide⟩) := by
  refine ⟨.single hm, fun c ⟨h1, h2⟩ => ?_⟩
  obtain ⟨-, ⟨y, hy⟩⟩ := path_ends _ h1
  obtain ⟨⟨x, hx⟩, -⟩ := path_ends _ h2
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx hy
  omega

/-- Two machines and one unit job due at `d`, no arcs, lateness bound `0`. -/
private abbrev one (d : ℕ) : UnitFlowShopOutTreeMaxLatenessInstance :=
  (2, [([1, 1], (d, 0))], [], (0, 0))

private theorem one_wellFormed (d : ℕ) : WellFormed (one d) :=
  ⟨Nat.two_pos, by simp [UnitFlowShopPrecedenceMakespan.UnitJobs],
    ⟨by simp, fun j h => no_path h⟩, fun j a b ha _ => (no_path ha.1).elim⟩

/-- The job's operations run at `0` and `1`, in either machine order. -/
private theorem one_two : UnitOpenShopOutTreeMaxLatenessFeasible (one 2) :=
  ⟨fun k _ => k.1, by unfold IsUnitOpenShopSchedule Prec Function.Injective; decide,
    by unfold toInt; decide⟩

/-- The reverse machine order also works: an open shop fixes no order. -/
example : UnitOpenShopOutTreeMaxLatenessFeasible (one 2) :=
  ⟨fun k _ => 1 - k.1, by unfold IsUnitOpenShopSchedule Prec Function.Injective; decide,
    by unfold toInt; decide⟩

/-- A job's two operations start at different times, so one ends at `2`, past the due date `1`. -/
private theorem one_late : ¬ UnitOpenShopOutTreeMaxLatenessFeasible (one 1) := by
  rintro ⟨σ, ⟨-, hjob, -⟩, hL⟩
  have hne : σ ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ σ ⟨1, by decide⟩ ⟨0, by decide⟩ :=
    fun h => absurd (hjob ⟨0, by decide⟩ h) (by decide)
  have e0 := hL ⟨0, by decide⟩ ⟨0, by decide⟩
  have e1 := hL ⟨1, by decide⟩ ⟨0, by decide⟩
  change ((σ _ _ + 1 : ℕ) : ℤ) - ((1 : ℕ) - (0 : ℕ) : ℤ) ≤ (0 : ℕ) - (0 : ℕ) at e0 e1
  omega

/-- A precedence arc puts every operation of job `1` after every operation of job `0`. -/
example (σ : Fin 2 → Fin 2 → ℕ)
    (h : IsUnitOpenShopSchedule 2 2 [(0, 1)] σ) :
    σ ⟨1, by decide⟩ ⟨0, by decide⟩ + 1 ≤ σ ⟨0, by decide⟩ ⟨1, by decide⟩ :=
  h.2.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Prec]) _ _

/-- The decision problem accepts the encoding of `one 2`. -/
example : unitOpenShopOutTreeMaxLatenessDec (bitEncode (one 2)) = true := by
  simp [unitOpenShopOutTreeMaxLatenessDec, bitDecode_bitEncode, one_wellFormed, one_two]

/-- It rejects the encoding of the well-formed instance `one 1`. -/
example : WellFormed (one 1) ∧ unitOpenShopOutTreeMaxLatenessDec (bitEncode (one 1)) = false :=
  ⟨one_wellFormed 1, by simp [unitOpenShopOutTreeMaxLatenessDec, bitDecode_bitEncode, one_late]⟩

/-- Malformed: an operation of length `2`, which the unit-time schedule ignores, so the instance
is feasible. -/
example : UnitOpenShopOutTreeMaxLatenessFeasible (2, [([1, 2], (2, 0))], [], (0, 0)) ∧
    ¬ WellFormed ((2, [([1, 2], (2, 0))], [], (0, 0)) : UnitFlowShopOutTreeMaxLatenessInstance) :=
  ⟨⟨fun k _ => k.1, by unfold IsUnitOpenShopSchedule Prec Function.Injective; decide,
    by unfold toInt; decide⟩,
    fun h => absurd h.2.1 (by simp [UnitFlowShopPrecedenceMakespan.UnitJobs])⟩

/-- Malformed: job `2` has the two immediate predecessors `0` and `1`, which is no out-tree. -/
example : ¬ WellFormed ((2, [([1, 1], (9, 0)), ([1, 1], (9, 0)), ([1, 1], (9, 0))],
    [(0, 2), (1, 2)], (0, 0)) : UnitFlowShopOutTreeMaxLatenessInstance) := by
  rintro ⟨-, -, -, h⟩
  have := h ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (two_pred_imm _ (by simp))
    (two_pred_imm _ (by simp))
  exact absurd this (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitOpenShopOutTreeMaxLatenessDec [true] = false := by
  have h : bitDecode (α := UnitFlowShopOutTreeMaxLatenessInstance) [true] = none := rfl
  simp [unitOpenShopOutTreeMaxLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopOutTreeMaxLateness
