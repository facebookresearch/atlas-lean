/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionDemand
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Tests for finite bundle demand: ties, zero goods, a genuine complement and its price change. -/

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

private theorem bundles_bool : (Finset.univ : Finset (Finset Bool)) =
    {∅, {false}, {true}, {false, true}} := by decide

private noncomputable def pairValue (S : Finset Bool) : ℝ :=
  if false ∈ S ∧ true ∈ S then 8 else 0

private def low (_ : Bool) : ℝ := 4
private def high (j : Bool) : ℝ := if j then 6 else 4

-- An additive good whose value is exactly its price is optional, not forbidden or compulsory.
example : (∅ : Finset Unit) ∈ demand (fun S => ∑ _j ∈ S, (2 : ℝ)) (fun _ => 2) ∧
    {()} ∈ demand (fun S => ∑ _j ∈ S, (2 : ℝ)) (fun _ => 2) := by
  have check : ∀ T : Finset Unit, (∑ _j ∈ T, (2 : ℝ)) - ∑ _j ∈ T, (2 : ℝ) = 0 :=
    fun _ => sub_self _
  exact ⟨fun T => (check T).le.trans (check _).ge, fun T => (check T).le.trans (check _).ge⟩

-- At a zero starting price, a GS valuation must still retain the unchanged good.
example (v : Finset Bool → ℝ) (hg : IsGrossSubstitutes v)
    (hs : {false, true} ∈ demand v (fun _ => 0)) :
    ∃ T ∈ demand v (fun j => if j then 3 else 0), false ∈ T := by
  obtain ⟨T, hT, hkeep⟩ := hg (fun _ => 0) (fun j => if j then 3 else 0)
    (by simp) (by intro j; cases j <;> norm_num) _ hs
  exact ⟨T, hT, hkeep false (by decide) (by norm_num)⟩

-- The signs of strictly nonzero margins matter on either side of the price.
example : ¬ (∅ : Finset Unit) ∈ demand (fun S => ∑ _j ∈ S, (2 : ℝ)) (fun _ => 1) := by
  intro h
  have h₁ := h {()}
  norm_num at h₁

example : ¬ ({()} : Finset Unit) ∈ demand (fun S => ∑ _j ∈ S, (2 : ℝ)) (fun _ => 3) := by
  intro h
  have h₀ := h ∅
  norm_num at h₀

-- The empty market still has a demand, whatever value the empty bundle receives.
example (v : Finset Empty → ℝ) (p : Empty → ℝ) : ∅ ∈ demand v p := by
  intro T
  have h : T = ∅ := Subsingleton.elim _ _
  rw [h]

private theorem all_bundles (P : Finset Bool → Prop) : (∀ S, P S) ↔
    P ∅ ∧ P {false} ∧ P {true} ∧ P {false, true} := by
  constructor
  · intro h
    exact ⟨h _, h _, h _, h _⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩ S
    have hs := Finset.mem_univ S
    rw [bundles_bool] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> assumption

private theorem old_pair : {false, true} ∈ demand pairValue low := by
  change ∀ T, _ ≤ _
  rw [all_bundles]
  norm_num [pairValue, low]

private theorem new_empty (T : Finset Bool) (h : T ∈ demand pairValue high) : T = ∅ := by
  have hx := h ∅
  have hT := Finset.mem_univ T
  rw [bundles_bool] at hT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl <;> norm_num [pairValue, high] at *

-- The unchanged good is lost: demand of this complement valuation is not gross substitutes.
example : ¬ IsGrossSubstitutes pairValue := by
  intro h
  obtain ⟨T, hT, hkeep⟩ := h low high (by intro j; norm_num [low])
    (by intro j; cases j <;> norm_num [low, high]) _ old_pair
  have hf := hkeep false (by decide) (by norm_num [low, high])
  simp [new_empty T hT] at hf

-- Concrete calls on a mixed-margin market: one strict gain, one tie and one strict loss.
private def mixedWeight : Fin 3 → ℝ := fun j => if j = 0 then 5 else if j = 1 then 3 else 1

example : IsGrossSubstitutes (fun S : Finset (Fin 3) => ∑ j ∈ S, mixedWeight j) :=
  isGrossSubstitutes_sum mixedWeight

example (S : Finset (Fin 3)) :
    S ∈ demand (fun T => ∑ j ∈ T, mixedWeight j) (fun _ => 3) ↔ 0 ∈ S ∧ 2 ∉ S := by
  rw [mem_demand_sum_iff]
  constructor
  · rintro ⟨hi, ho⟩
    constructor
    · by_contra hn
      have h := ho 0 hn
      norm_num [mixedWeight] at h
    · intro h₂
      have h := hi 2 h₂
      norm_num [mixedWeight] at h
  · rintro ⟨h₀, h₂⟩
    constructor <;> intro j hj <;> fin_cases j <;> simp_all [mixedWeight]; norm_num

example : (demand pairValue low).Nonempty := demand_nonempty _ _

example : ∅ ∈ demand (fun _ : Finset Empty => (0 : ℝ)) (fun _ => 0) := by
  let h : IsWalrasian (fun (_ : Unit) (_ : Finset Empty) => (0 : ℝ)) (fun _ => ∅)
      (fun _ => 0) := { disjoint := fun i _ j _ hij => (hij (Subsingleton.elim i j)).elim,
                        price_nonneg := by simp,
                         demand := by simp, unallocated_price_eq_zero := by simp }
  exact h.mem_demand ()

-- A normalized nonmonotone valuation can satisfy the nonnegative-price substitutes test while
-- violating submodularity: at all admissible prices only the empty bundle can maximize surplus.
private def negativeValue (S : Finset Bool) : ℝ :=
  if S = ∅ then 0 else if S = {false, true} then -3 else -2

private theorem negative_demand {p : Bool → ℝ} (hp : ∀ j, 0 ≤ p j) (S : Finset Bool) :
    S ∈ demand negativeValue p ↔ S = ∅ := by
  have neg : ∀ T : Finset Bool, T ≠ ∅ → negativeValue T < 0 := by
    intro T hT
    simp only [negativeValue, hT, ↓reduceIte]
    split <;> norm_num
  have cost : ∀ T : Finset Bool, 0 ≤ ∑ j ∈ T, p j :=
    fun T => Finset.sum_nonneg fun j _ => hp j
  constructor
  · intro h
    by_contra hn
    have he := h ∅
    simp [negativeValue] at he
    have hneg := neg S hn
    unfold negativeValue at hneg
    linarith [cost S]
  · rintro rfl T
    by_cases he : T = ∅
    · subst T; exact le_rfl
    · have hv := neg T he
      change negativeValue T - _ ≤ negativeValue ∅ - _
      simp only [show negativeValue ∅ = 0 by simp [negativeValue], Finset.sum_empty, sub_zero]
      linarith [cost T]

example : IsGrossSubstitutes negativeValue ∧
    ¬ (negativeValue ({false, true} : Finset Bool) + negativeValue ∅ ≤
      negativeValue {false} + negativeValue {true}) := by
  constructor
  · intro p q hp hpq S hs
    have hq : ∀ j, 0 ≤ q j := fun j => (hp j).trans (hpq j)
    rw [(negative_demand hp S).1 hs]
    exact ⟨∅, (negative_demand hq _).2 rfl, by simp⟩
  · norm_num [negativeValue, Finset.ext_iff]

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
