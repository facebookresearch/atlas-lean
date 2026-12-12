/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnsafeLockingPolicyDefs
import Mathlib.Data.List.Permutation

namespace MetaMathlibExt.Complexity.NPComplete.UnsafeLockingPolicy

open MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability
  (Schedule standard finalValue serial)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : UnsafeLockingPolicyInstance) :
    unsafeLockingPolicyDec (bitEncode i) = true ↔ WellFormed i ∧ UnsafeLockingPolicyFeasible i := by
  simp [unsafeLockingPolicyDec, bitDecode_bitEncode]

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

/-- Transaction `0` locks, accesses and unlocks `x₀`, then `x₁`; transaction `1` does the same
with `x₁` first. Neither holds two locks at once, so the policy is not two-phase. -/
private abbrev early : UnsafeLockingPolicyInstance :=
  [[(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)],
    [(0, 1), (1, 1), (2, 1), (0, 0), (1, 0), (2, 0)]]

/-- Running transaction `1` between the two halves of transaction `0`. -/
private abbrev earlyσ : List ℕ := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0]

/-- An access `(1, x)` becomes a read and a write of `x`; locks and unlocks are dropped. -/
example : readWriteSchedule early earlyσ = crossS := by decide

/-- `earlyσ` never has both transactions hold a lock on the same variable. -/
private theorem earlyσ_legal : IsLegal early earlyσ := by
  unfold IsLegal
  set_option synthInstance.maxSize 1024 in decide

/-- That interleaving respects the locks and is not serializable, so the decision problem
accepts the policy. -/
example : unsafeLockingPolicyDec (bitEncode early) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed TxnWellFormed; decide, earlyσ, by
    unfold IsSchedule; decide, earlyσ_legal, by
    rw [show readWriteSchedule early earlyσ = crossS by decide]; exact crossS_not_serializable⟩

/-- A single transaction accessing `x₀` under its lock. -/
private abbrev alone : UnsafeLockingPolicyInstance := [[(0, 0), (1, 0), (2, 0)]]

/-- Every schedule of a single transaction is serial. -/
private theorem alone_infeasible : ¬ UnsafeLockingPolicyFeasible alone := by
  rintro ⟨σ, hσ, -, hns⟩
  have hp : σ ∈ ([0, 0, 0] : List ℕ).permutations' := List.mem_permutations'.mpr hσ
  have key : ∀ σ ∈ ([0, 0, 0] : List ℕ).permutations',
      readWriteSchedule alone σ = [(0, 0, false), (0, 0, true)] := by decide
  rw [key σ hp] at hns
  exact hns ⟨[0], by decide, fun x => by
    rw [show serial [(0, 0, false), (0, 0, true)] [0] = [(0, 0, false), (0, 0, true)] by decide]⟩

/-- The decision problem rejects the well-formed single transaction. -/
example : WellFormed alone ∧ unsafeLockingPolicyDec (bitEncode alone) = false :=
  ⟨by unfold WellFormed TxnWellFormed; decide,
    by simp [unsafeLockingPolicyDec, bitDecode_bitEncode, alone_infeasible]⟩

/-- Without locks the same interleaving is legal and not serializable, but accesses must be
locked. -/
example : UnsafeLockingPolicyFeasible [[(1, 0), (1, 1)], [(1, 1), (1, 0)]] ∧
    ¬ WellFormed [[(1, 0), (1, 1)], [(1, 1), (1, 0)]] := by
  refine ⟨⟨[0, 1, 1, 0], by unfold IsSchedule; decide, by
    unfold IsLegal
    set_option synthInstance.maxSize 1024 in decide, by
    rw [show readWriteSchedule [[(1, 0), (1, 1)], [(1, 1), (1, 0)]] [0, 1, 1, 0] = crossS by
      decide]
    exact crossS_not_serializable⟩, ?_⟩
  unfold WellFormed TxnWellFormed; decide

/-- Overlapping locks on `x₀` are not legal. -/
example : ¬ IsLegal [[(0, 0), (2, 0)], [(0, 0), (2, 0)]] [0, 1, 0, 1] := by
  unfold IsLegal
  set_option synthInstance.maxSize 1024 in decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : unsafeLockingPolicyDec [true] = false := by
  have h : bitDecode (α := UnsafeLockingPolicyInstance) [true] = none := rfl
  simp [unsafeLockingPolicyDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnsafeLockingPolicy
