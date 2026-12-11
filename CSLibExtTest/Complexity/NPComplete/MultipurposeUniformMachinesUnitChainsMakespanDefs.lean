/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespanDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespan

open MultiPurposeJobShopThreeJobs (Operation opLength eligible)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultipurposeParallelPrecedenceMakespan (MultipurposeParallelPrecedenceMakespanInstance)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeUniformMachinesUnitChainsMakespanInstance) :
    multipurposeUniformMachinesUnitChainsMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeUniformMachinesUnitChainsMakespanFeasible i := by
  simp [multipurposeUniformMachinesUnitChainsMakespanDec, bitDecode_bitEncode]

/-- No pairs give no precedence cycle. -/
private theorem precWellFormed_nil (n : ℕ) : UnitFlowShopPrecedenceMakespan.PrecWellFormed n [] :=
  ⟨by simp, fun j h => by
    obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
    simp [UnitFlowShopPrecedenceMakespan.Prec] at hc⟩

/-- No pairs give no path of pairs. -/
private theorem not_transGen_nil {n : ℕ} (x y : Fin n) :
    ¬ Relation.TransGen (UnitFlowShopPrecedenceMakespan.Prec []) x y := fun h => by
  obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
  simp [UnitFlowShopPrecedenceMakespan.Prec] at hc

/-- One machine `1` of speed `s = s.1 / s.2`, two unit jobs, no pairs, and the bound `1`. -/
private abbrev two (s : ℕ × ℕ) : MultipurposeUniformMachinesUnitChainsMakespanInstance :=
  (((1, [[(1, [1])], [(1, [1])]], 1), []), [s])

/-- The operation of job `0`. -/
private abbrev op0 (s : ℕ × ℕ) : Operation (two s).1.1 := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-- The operation of job `1`. -/
private abbrev op1 (s : ℕ × ℕ) : Operation (two s).1.1 := ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩

/-- Every operation of `two s` is one of the two. -/
private theorem ops (s : ℕ × ℕ) (t : Operation (two s).1.1) : t = op0 s ∨ t = op1 s := by
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := t
  dsimp only [two] at hj
  simp at hj
  interval_cases j <;> simp at hk <;> subst hk <;> simp

/-- Every operation of `two s` has length `1`. -/
private theorem len (s : ℕ × ℕ) (t : Operation (two s).1.1) : opLength (two s).1.1 t = 1 := by
  rcases ops s t with rfl | rfl <;> rfl

/-- Every operation of `two s` is eligible on machine `1` only. -/
private theorem elig (s : ℕ × ℕ) (t : Operation (two s).1.1) : eligible (two s).1.1 t = [1] := by
  rcases ops s t with rfl | rfl <;> rfl

/-- `two s` is well formed for a positive speed. -/
private theorem two_wellFormed (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : WellFormed (two (a, b)) := by
  refine ⟨⟨by dsimp only [two]; decide, ?_, ?_, precWellFormed_nil 2⟩,
    ⟨fun _ x _ h _ => absurd h.1 (not_transGen_nil _ x), fun _ x _ h _ =>
      absurd h.1 (not_transGen_nil x _)⟩, rfl, by simp [ha, hb]⟩
  · dsimp only [two, MultiPurposeJobShopThreeJobs.MPMWellFormed]; decide
  · dsimp only [two]; decide

/-- At speed `2` each job takes `1/2`: the jobs at `0` and `1/2` both complete by `1`. -/
private theorem fast_feasible : MultipurposeUniformMachinesUnitChainsMakespanFeasible (two (2,
    1)) := by
  have hs : speed (two (2, 1)) 1 = 2 := by simp [speed]
  have hl : ∀ t, opLength (1, [[(1, [1])], [(1, [1])]], 1) t = 1 := fun t => len (2, 1) t
  refine ⟨fun _ => 1, fun t => ((t.1 : ℕ) : ℚ) / 2, fun t => by rw [elig]; simp,
    fun t => by positivity,
    fun t t' hne _ => ?_, fun t t' hp => by simp [Prec] at hp, fun t => ?_⟩
  · rcases ops _ t with rfl | rfl <;> rcases ops _ t' with rfl | rfl
    · exact absurd rfl hne
    · left; simp [completion, hs, hl]
    · right; simp [completion, hs, hl]
    · exact absurd rfl hne
  · rcases ops _ t with rfl | rfl <;> simp [completion, hs, hl] <;> norm_num

/-- At speed `1` both jobs take `1` on the one machine and do not fit by `1`. -/
private theorem slow_infeasible : ¬ MultipurposeUniformMachinesUnitChainsMakespanFeasible (two (1,
    1)) := by
  rintro ⟨a, σ, ha, h0, hd, -, hK⟩
  have hs : speed (two (1, 1)) 1 = 1 := by simp [speed]
  have hl : ∀ t, opLength (1, [[(1, [1])], [(1, [1])]], 1) t = 1 := fun t => len (1, 1) t
  have he : ∀ t, eligible (1, [[(1, [1])], [(1, [1])]], 1) t = [1] := fun t => elig (1, 1) t
  have a0 : a (op0 _) = 1 := by simpa [he] using ha (op0 _)
  have a1 : a (op1 _) = 1 := by simpa [he] using ha (op1 _)
  have k0 := hK (op0 _)
  have k1 := hK (op1 _)
  have z0 := h0 (op0 _)
  have z1 := h0 (op1 _)
  have h := hd (op0 _) (op1 _) (by decide) (a0.trans a1.symm)
  simp only [completion, a0, a1, hs, hl] at k0 k1 h
  norm_num at k0 k1 h
  rcases h with h | h <;> linarith

/-- The decision problem accepts the encoding of `two (2, 1)`. -/
example : multipurposeUniformMachinesUnitChainsMakespanDec (bitEncode (two (2, 1))) = true := by
  simp [multipurposeUniformMachinesUnitChainsMakespanDec, bitDecode_bitEncode,
    two_wellFormed 2 1 (by decide) (by decide), fast_feasible]

/-- It rejects the encoding of the well-formed instance `two (1, 1)`. -/
example : WellFormed (two (1, 1)) ∧
    multipurposeUniformMachinesUnitChainsMakespanDec (bitEncode (two (1, 1))) = false :=
  ⟨two_wellFormed 1 1 (by decide) (by decide), by
    simp [multipurposeUniformMachinesUnitChainsMakespanDec, bitDecode_bitEncode,
      slow_infeasible]⟩

/-- Convention: a missing speed reads as `(1, 1)`, speed `1` (`getD`). -/
example : speed (two (2, 1)) 5 = 1 := by simp [speed]

/-- Malformed: speed `0 / 1`. Division by zero makes every operation take no time, so the
feasibility predicate alone accepts the instance. -/
example : MultipurposeUniformMachinesUnitChainsMakespanFeasible (two (0, 1)) ∧
    ¬ WellFormed (two (0, 1)) := by
  have hs : speed (two (0, 1)) 1 = 0 := by simp [speed]
  refine ⟨⟨fun _ => 1, fun _ => 0, fun t => by rw [elig]; simp, fun _ => le_rfl,
    fun t t' _ _ => Or.inl (by simp [completion, hs]), fun t t' hp => by simp [Prec] at hp,
    fun t => by simp [completion, hs]⟩, fun h => absurd (h.2.2.2 (0, 1) (by simp)).1 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeUniformMachinesUnitChainsMakespanDec [true] = false := by
  have h : bitDecode (α := MultipurposeUniformMachinesUnitChainsMakespanInstance) [true] =
      none := rfl
  simp [multipurposeUniformMachinesUnitChainsMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespan
