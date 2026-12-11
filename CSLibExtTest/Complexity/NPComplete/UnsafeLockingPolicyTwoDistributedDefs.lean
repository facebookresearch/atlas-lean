/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnsafeLockingPolicyTwoDistributedDefs
import Mathlib.Data.List.Permutation

namespace MetaMathlibExt.Complexity.NPComplete.UnsafeLockingPolicyTwoDistributed

open MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability
  (Schedule standard finalValue serial)
open MetaMathlibExt.Complexity.NPComplete.UnsafeLockingPolicy (Step TxnWellFormed IsSerializable)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : UnsafeLockingPolicyTwoDistributedInstance) :
    unsafeLockingPolicyTwoDistributedDec (bitEncode i) = true ↔
      WellFormed i ∧ UnsafeLockingPolicyTwoDistributedFeasible i := by
  simp [unsafeLockingPolicyTwoDistributedDec, bitDecode_bitEncode]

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

/-- The steps on each variable, ordered within their site. -/
private abbrev sitePairs : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)]

/-- `x₀` lives at site `0` and `x₁` at site `1`; transaction `0` locks, accesses and unlocks
`x₀`, then `x₁`, and transaction `1` does the same with `x₁` first. -/
private abbrev early (pairs : List (ℕ × ℕ)) : UnsafeLockingPolicyTwoDistributedInstance :=
  ([0, 1], ([(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)], pairs),
    ([(0, 1), (1, 1), (2, 1), (0, 0), (1, 0), (2, 0)], pairs))

/-- Running transaction `1` between the two halves of transaction `0`. -/
private abbrev earlyσ : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (0, 3), (0, 4), (0, 5)]

/-- `siteOf` reads a variable's site, `txn` picks the first transaction for `0` and the second
otherwise, and `readWriteSchedule` turns accesses into a read and a write. -/
example : siteOf [0, 1] (1, 1) = 1 ∧ siteOf [0, 1] (1, 5) = 0 ∧
    txn (early []) 3 = (early []).2.2 ∧ readWriteSchedule (early sitePairs) earlyσ = crossS := by
  decide

/-- `earlyσ` follows each transaction's site order and is legal, whatever the precedence. -/
private theorem earlyσ_ok (pairs : List (ℕ × ℕ)) (hp : pairs = sitePairs ∨ pairs = []) :
    IsSchedule (early pairs) earlyσ ∧ IsLegal (early pairs) earlyσ := by
  rcases hp with rfl | rfl <;>
    exact ⟨by unfold IsSchedule; decide, by
      unfold IsLegal stepAt
      set_option synthInstance.maxSize 1024 in decide⟩

/-- The interleaving is not serializable. -/
private theorem early_feasible (pairs : List (ℕ × ℕ)) (hp : pairs = sitePairs ∨ pairs = []) :
    UnsafeLockingPolicyTwoDistributedFeasible (early pairs) := by
  refine ⟨earlyσ, (earlyσ_ok pairs hp).1, (earlyσ_ok pairs hp).2, ?_⟩
  rw [show readWriteSchedule (early pairs) earlyσ = crossS by rcases hp with rfl | rfl <;> decide]
  exact crossS_not_serializable

/-- With the site order, `early` is well formed. -/
private theorem early_wf : WellFormed (early sitePairs) := by
  unfold WellFormed DistTxnWellFormed TxnWellFormed siteOf
  set_option synthInstance.maxSize 1024 in decide

/-- The decision problem accepts the policy that releases each lock before taking the next. -/
example : unsafeLockingPolicyTwoDistributedDec (bitEncode (early sitePairs)) = true :=
  (dec_bitEncode _).2 ⟨early_wf, early_feasible _ (Or.inl rfl)⟩

/-- One transaction accessing `x₀` under its lock, and an empty one. -/
private abbrev alone : UnsafeLockingPolicyTwoDistributedInstance :=
  ([0], ([(0, 0), (1, 0), (2, 0)], [(0, 1), (0, 2), (1, 2)]), ([], []))

/-- Every schedule has a single access, which is serial. -/
private theorem alone_infeasible : ¬ UnsafeLockingPolicyTwoDistributedFeasible alone := by
  rintro ⟨σ, ⟨hσ, -⟩, -, hns⟩
  have hp : σ ∈ ([(0, 0), (0, 1), (0, 2)] : List (ℕ × ℕ)).permutations' :=
    List.mem_permutations'.mpr (hσ.trans (by decide))
  have key : ∀ σ ∈ ([(0, 0), (0, 1), (0, 2)] : List (ℕ × ℕ)).permutations',
      readWriteSchedule alone σ = [(0, 0, false), (0, 0, true)] := by decide
  rw [key σ hp] at hns
  exact hns ⟨[0, 1], by decide, fun x => by
    rw [show serial [(0, 0, false), (0, 0, true)] [0, 1] = [(0, 0, false), (0, 0, true)] by
      decide]⟩

/-- `alone` is well formed. -/
private theorem alone_wf : WellFormed alone := by
  unfold WellFormed DistTxnWellFormed TxnWellFormed siteOf
  set_option synthInstance.maxSize 1024 in decide

/-- The decision problem rejects the well-formed lone access. -/
example : WellFormed alone ∧ unsafeLockingPolicyTwoDistributedDec (bitEncode alone) = false :=
  ⟨alone_wf, by simp [unsafeLockingPolicyTwoDistributedDec, bitDecode_bitEncode, alone_infeasible]⟩

/-- Without the site order, `early` is malformed. -/
private theorem early_nil_not_wf : ¬ WellFormed (early []) := by
  unfold WellFormed DistTxnWellFormed TxnWellFormed siteOf
  set_option synthInstance.maxSize 1024 in decide

/-- Without the site order the same interleaving is still unsafe, but steps at one site must be
ordered. -/
example : UnsafeLockingPolicyTwoDistributedFeasible (early []) ∧ ¬ WellFormed (early []) :=
  ⟨early_feasible _ (Or.inr rfl), early_nil_not_wf⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : unsafeLockingPolicyTwoDistributedDec [true] = false := by
  have h : bitDecode (α := UnsafeLockingPolicyTwoDistributedInstance) [true] = none := rfl
  simp [unsafeLockingPolicyTwoDistributedDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnsafeLockingPolicyTwoDistributed
