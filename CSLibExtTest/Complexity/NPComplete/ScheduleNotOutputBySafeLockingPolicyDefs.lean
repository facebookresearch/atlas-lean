/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ScheduleNotOutputBySafeLockingPolicyDefs

namespace MetaMathlibExt.Complexity.NPComplete.ScheduleNotOutputBySafeLockingPolicy

open MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability
  (Schedule MultiversionSerializabilityInstance standard finalValue serial)
open MetaMathlibExt.Complexity.NPComplete.UnsafeLockingPolicy (IsSerializable)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MultiversionSerializabilityInstance) :
    scheduleNotOutputBySafeLockingPolicyDec (bitEncode i) = true ↔
      WellFormed i ∧ ScheduleNotOutputBySafeLockingPolicyFeasible i := by
  simp [scheduleNotOutputBySafeLockingPolicyDec, bitDecode_bitEncode]

/-- `r₀(x₀) w₀(x₀) r₁(x₁) w₁(x₁) r₁(x₀) w₁(x₀) r₀(x₁) w₀(x₁)`: transaction `0` touches `x₀`
before transaction `1`, and `x₁` after it. -/
private abbrev crossS : Schedule :=
  [(0, 0, false), (0, 0, true), (1, 1, false), (1, 1, true), (1, 0, false), (1, 0, true),
    (0, 1, false), (0, 1, true)]

/-- In either serial order one transaction reads a different version, so `crossS` is not
serializable. -/
private theorem crossS_not_serializable : ¬ IsSerializable 2 crossS := by
  rintro ⟨π, hπ, hfin⟩
  have hlen : π.length = 2 := by simpa using hπ.length_eq
  have hnd : π.Nodup := hπ.nodup_iff.mpr List.nodup_range
  have hmem : ∀ a ∈ π, a < 2 := fun a ha => by simpa using hπ.subset ha
  match π, hlen, hnd, hmem, hfin with
  | [a, b], _, hnd, hmem, hfin =>
    have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    have hab : a ≠ b := by simpa using hnd
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
    · have h := hfin 0
      have e₁ : finalValue crossS (standard crossS) 0 =
          .app 1 3 [.init 1, .app 0 1 [.init 0]] := by rfl
      have e₂ : finalValue (serial crossS [0, 1]) (standard (serial crossS [0, 1])) 0 =
          .app 1 3 [.app 0 3 [.init 0, .init 1], .app 0 1 [.init 0]] := by rfl
      rw [e₁, e₂] at h
      simp at h
    · have h := hfin 0
      have e₁ : finalValue crossS (standard crossS) 0 =
          .app 1 3 [.init 1, .app 0 1 [.init 0]] := by rfl
      have e₂ : finalValue (serial crossS [1, 0]) (standard (serial crossS [1, 0])) 0 =
          .app 0 1 [.app 1 3 [.init 1, .init 0]] := by rfl
      rw [e₁, e₂] at h
      simp at h

/-- `txn` projects a transaction's actions, and `deleteLocks` keeps only the actions of a locked
interleaving. -/
example : txn crossS 1 = [(1, false), (1, true), (0, false), (0, true)] ∧
    deleteLocks ([[.lock () (), .act (0, true), .unlock () ()]] :
      List (List (LockedStep Unit Unit))) [0, 0, 0] = [(0, 0, true)] := ⟨rfl, rfl⟩

/-- A transaction may not act on a variable after writing it. -/
example : TxnOK [(0, false), (0, true), (1, true)] ∧ ¬ TxnOK [(0, true), (0, false)] := by
  unfold TxnOK; decide

/-- Every non-serializable schedule with well-formed transactions is out of reach of safe
policies: a policy producing it would output it, a non-serializable schedule. -/
private theorem not_output_of_not_serializable (i : MultiversionSerializabilityInstance)
    (hw : WellFormed i) (hns : ¬ IsSerializable i.1 i.2) :
    ScheduleNotOutputBySafeLockingPolicyFeasible i := by
  rintro LV M compat P - ⟨Ls, hlen, hLs, σ, hleg, hdel⟩ hsafe
  have hget : ∀ j < i.1, ((List.range i.1).map (txn i.2)).getD j [] = txn i.2 j := fun j hj => by
    simp [List.getD_eq_getElem?_getD, hj]
  have := hsafe ((List.range i.1).map (txn i.2)) hw.2.1
    (fun T hT => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hT
      exact hw.2.2 t (List.mem_range.mp ht))
    Ls (by simp [hlen]) (fun j hj => by
      simp only [List.length_map, List.length_range] at hj
      rw [hget j hj]
      exact hLs j hj) σ hleg
  rw [hdel] at this
  exact hns (by simpa using this)

/-- `crossS` is not serializable, so no safe policy outputs it. -/
example : scheduleNotOutputBySafeLockingPolicyDec (bitEncode ((2, crossS) :
    MultiversionSerializabilityInstance)) = true := by
  have hw : WellFormed ((2, crossS) : MultiversionSerializabilityInstance) := by
    unfold WellFormed TxnOK; decide
  exact (dec_bitEncode _).2 ⟨hw, not_output_of_not_serializable _ hw crossS_not_serializable⟩

/-- The policy that admits no locked transaction is safe, since no transaction can run; with no
transactions it still outputs the empty schedule. -/
private theorem empty_infeasible :
    ¬ ScheduleNotOutputBySafeLockingPolicyFeasible ((0, []) :
      MultiversionSerializabilityInstance) := by
  intro h
  refine h Unit Unit (fun _ _ => True) (fun _ => ∅) (fun _ L hL => absurd hL (by simp))
    ⟨[], rfl, fun t ht => absurd ht (Nat.not_lt_zero _), [], ⟨by simp [IsInterleaving], ?_⟩, rfl⟩
    ?_
  · intro p _ t t' _ v m m' hH
    obtain ⟨k, hk, hlk, -⟩ := hH
    simp at hlk
  · intro Ts _ _ Ls hlen hLs σ hσ
    cases Ts with
    | cons T Ts =>
      have := hLs 0 (by simp)
      simp at this
    | nil =>
      obtain rfl : Ls = [] := List.eq_nil_of_length_eq_zero hlen
      obtain rfl : σ = [] := by simpa [IsInterleaving] using hσ.1
      exact ⟨[], by simp, fun x => rfl⟩

/-- The decision problem rejects the well-formed empty schedule. -/
example : WellFormed ((0, []) : MultiversionSerializabilityInstance) ∧
    scheduleNotOutputBySafeLockingPolicyDec (bitEncode ((0, []) :
      MultiversionSerializabilityInstance)) = false :=
  ⟨by unfold WellFormed TxnOK; decide,
    by simp [scheduleNotOutputBySafeLockingPolicyDec, bitDecode_bitEncode, empty_infeasible]⟩

/-- Two identical transactions are malformed: the transactions must be distinct. -/
example : ¬ WellFormed ((2, [(0, 0, true), (1, 0, true)]) :
    MultiversionSerializabilityInstance) := by
  unfold WellFormed TxnOK; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : scheduleNotOutputBySafeLockingPolicyDec [true] = false := by
  have h : bitDecode (α := MultiversionSerializabilityInstance) [true] = none := rfl
  simp [scheduleNotOutputBySafeLockingPolicyDec, h]

end MetaMathlibExt.Complexity.NPComplete.ScheduleNotOutputBySafeLockingPolicy
