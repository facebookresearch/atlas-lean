/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartialOrderDimensionFixedDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionFixed

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (K : ℕ) (M : List (List Bool)) :
    partialOrderDimensionFixedDec K (bitEncode M) = true ↔
      WellFormed K M ∧ PartialOrderDimension.PartialOrderDimensionFeasible (M, K) := by
  simp [partialOrderDimensionFixedDec, bitDecode_bitEncode]

/-- Any two indices into a one-element list are equal. -/
private theorem fin1 {α : Type} (l : List α) (h : l.length = 1) (u v : Fin l.length) : u = v :=
  Fin.ext (by have := u.isLt; have := v.isLt; omega)

/-- Without arcs no vertex reaches itself. -/
private theorem acyclic_nil (M : List (List Bool)) (K : ℕ)
    (h : ∀ u v : Fin M.length, ¬ PartialOrderDimension.Arc (M, K) u v)
    (v : Fin M.length) : ¬ Relation.TransGen (PartialOrderDimension.Arc (M, K)) v v := by
  intro hv
  cases hv with
  | single h' => exact h _ _ h'
  | tail _ h' => exact h _ _ h'

/-- Two incomparable elements need two linear orders: one order makes them comparable. -/
private theorem antichain_not_feasible : ¬ PartialOrderDimension.PartialOrderDimensionFeasible
    ([[false, false], [false, false]], 1) := by
  rintro ⟨k, hk, σ, h⟩
  have h00 : ¬ PartialOrderDimension.Arc ([[false, false], [false, false]], 1) 0 1 := by
    simp [PartialOrderDimension.Arc]
  have h10 : ¬ PartialOrderDimension.Arc ([[false, false], [false, false]], 1) 1 0 := by
    simp [PartialOrderDimension.Arc]
  rcases Nat.lt_or_ge k 1 with hk0 | hk1
  · obtain rfl : k = 0 := by omega
    exact h00 ((h 0 1).2 fun j => j.elim0)
  · obtain rfl : k = 1 := by change k ≤ 1 at hk; omega
    have hne : σ 0 0 ≠ σ 0 1 := fun e => absurd ((σ 0).injective e) (by decide)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h00 ((h 0 1).2 fun j => by rw [Subsingleton.elim j 0]; exact hlt)
    · exact h10 ((h 1 0).2 fun j => by rw [Subsingleton.elim j 0]; exact hlt)

/-- One element is ordered by one linear order. -/
private theorem one_feasible (K : ℕ) (hK : 1 ≤ K) :
    PartialOrderDimension.PartialOrderDimensionFeasible ([[false]], K) :=
  ⟨1, hK, fun _ => 1, fun u v => by
    rw [fin1 _ rfl u v]
    simp [PartialOrderDimension.Arc]⟩

/-- A self-loop holds in zero linear orders: with no order the arc condition is vacuous. -/
private theorem loop_feasible (K : ℕ) :
    PartialOrderDimension.PartialOrderDimensionFeasible ([[true]], K) :=
  ⟨0, Nat.zero_le _, fun j => j.elim0, fun u v => by
    rw [fin1 _ rfl u 0, fin1 _ rfl v 0]
    simp [PartialOrderDimension.Arc]⟩

/-- A self-loop is a cycle. -/
private theorem loop_cyclic (K : ℕ) :
    Relation.TransGen (PartialOrderDimension.Arc ([[true]], K)) 0 0 :=
  Relation.TransGen.single (by simp [PartialOrderDimension.Arc])

/-- The one-element order is well formed with `K = 1`. -/
private theorem one_wellFormed : PartialOrderDimension.WellFormed ([[false]], 1) :=
  ⟨by decide, acyclic_nil _ _ (fun u v => by
    rw [fin1 _ rfl u 0, fin1 _ rfl v 0]; simp [PartialOrderDimension.Arc]),
    fun u v w h => by simp [PartialOrderDimension.Arc, fin1 _ rfl u 0,
      fin1 _ rfl v 0] at h, by decide, by decide⟩

/-- The two-element antichain is well formed with `K = 1`. -/
private theorem antichain_wellFormed :
    PartialOrderDimension.WellFormed ([[false, false], [false, false]], 1) :=
  ⟨by decide, acyclic_nil _ _ (fun u v => by
    fin_cases u <;> fin_cases v <;> simp [PartialOrderDimension.Arc]),
    fun u v w h => by fin_cases u <;> fin_cases v <;> simp [PartialOrderDimension.Arc] at h,
    by decide, by decide⟩

/-- With `K = 1` the decision problem accepts one element. -/
example : partialOrderDimensionFixedDec 1 (bitEncode [[false]]) = true :=
  (dec_bitEncode _ _).2 ⟨one_wellFormed, one_feasible 1 le_rfl⟩

/-- With `K = 1` it rejects the two-element antichain, a well-formed order of dimension `2`. -/
example : WellFormed 1 [[false, false], [false, false]] ∧
    partialOrderDimensionFixedDec 1 (bitEncode [[false, false], [false, false]]) = false :=
  ⟨antichain_wellFormed, by
    simp [partialOrderDimensionFixedDec, bitDecode_bitEncode, antichain_not_feasible]⟩

/-- With `K = 1` it rejects a self-loop, feasible with zero orders but not acyclic. -/
example : PartialOrderDimension.PartialOrderDimensionFeasible ([[true]], 1) ∧
    partialOrderDimensionFixedDec 1 (bitEncode [[true]]) = false := by
  have hw : ¬ WellFormed 1 [[true]] := fun h => h.2.1 0 (loop_cyclic 1)
  exact ⟨loop_feasible 1, by simp [partialOrderDimensionFixedDec, bitDecode_bitEncode, hw]⟩

/-- With `K = 0` every instance is malformed, as `0 < K` fails. -/
example (M : List (List Bool)) : partialOrderDimensionFixedDec 0 (bitEncode M) = false := by
  have hw : ¬ WellFormed 0 M := fun h => absurd h.2.2.2.1 (lt_irrefl 0)
  simp [partialOrderDimensionFixedDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example (K : ℕ) : partialOrderDimensionFixedDec K [true] = false := by
  have h : bitDecode (α := List (List Bool)) [true] = none := rfl
  simp [partialOrderDimensionFixedDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionFixed
