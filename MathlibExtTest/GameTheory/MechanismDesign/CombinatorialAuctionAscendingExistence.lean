/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionAscendingExistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

private theorem unitBundles (T : Finset Unit) : T = ∅ ∨ T = {()} := by
  revert T
  decide

/-- Two bidders who each value the single item at `1`. -/
private noncomputable def twin (_ : Bool) (S : Finset Unit) : ℝ := if () ∈ S then 1 else 0

private theorem twin_eq_sum (i : Bool) : twin i = fun S => ∑ _j ∈ S, (1 : ℝ) := by
  funext S
  rcases unitBundles S with rfl | rfl <;> simp [twin]

private theorem twin_isGrossSubstitutes (i : Bool) : IsGrossSubstitutes (twin i) := by
  rw [twin_eq_sum]
  exact isGrossSubstitutes_sum fun _ => 1

private theorem twin_monotone (i : Bool) : Monotone (twin i) := by
  intro S T hST
  rcases unitBundles S with rfl | rfl <;> rcases unitBundles T with rfl | rfl <;>
    simp_all [twin]

private theorem twin_empty (i : Bool) : twin i ∅ = 0 := by simp [twin]

-- The theorem applies, with prices at most `∑ i, v i univ = 2`.
example : ∃ A p, IsWalrasian twin A p ∧ ∀ j, p j ≤ 2 := by
  obtain ⟨A, p, h, hb⟩ :=
    exists_isWalrasian_of_isGrossSubstitutes twin twin_empty twin_monotone
      twin_isGrossSubstitutes
  refine ⟨A, p, h, fun j => (hb j).trans (le_of_eq ?_)⟩
  norm_num [twin]

-- Give the good to `true`. At price `1/2` the losing bidder can gain `1/2` by taking it:
-- exactly the allowed error at `1/2`, but strictly more than the allowed error at `1/4`.
example : let A : Bool → Finset Unit := fun i => if i then {()} else ∅
    let p : Unit → ℝ := fun _ => 1 / 2
    p ∈ approxEquilibriumPrices twin 2 A (1 / 2) ∧
      p ∉ approxEquilibriumPrices twin 2 A (1 / 4) := by
  dsimp only
  constructor
  · refine ⟨fun _ => by constructor <;> norm_num, fun _ hu => ?_, fun i T => ?_⟩
    · exact (hu true (by simp)).elim
    · cases i <;> rcases unitBundles T with rfl | rfl <;> norm_num [twin]
  · intro hp
    have h := hp.2.2 false {()}
    norm_num [twin] at h

-- Equilibria are not unique: either bidder may take the item at price `1`.
example : IsWalrasian twin (fun i => if i then {()} else ∅) (fun _ => 1) := by
  refine ⟨?_, fun _ => by norm_num, fun i S => ?_, fun j hj => absurd (hj true) (by simp)⟩
  · intro a _ b _ hab
    cases a <;> cases b <;> simp_all [Function.onFun]
  · cases i <;> rcases unitBundles S with rfl | rfl <;> norm_num [twin]

example : IsWalrasian twin (fun i => if i then ∅ else {()}) (fun _ => 1) := by
  refine ⟨?_, fun _ => by norm_num, fun i S => ?_, fun j hj => absurd (hj false) (by simp)⟩
  · intro a _ b _ hab
    cases a <;> cases b <;> simp_all [Function.onFun]
  · cases i <;> rcases unitBundles S with rfl | rfl <;> norm_num [twin]

-- Not every tie choice clears at price `1`: if both bidders choose the empty bundle the item
-- is unsold at a positive price, and if both choose the item the allocation is infeasible.
example : ¬IsWalrasian twin (fun _ => ∅) (fun _ => 1) := by
  intro h
  have := h.unallocated_price_eq_zero () (fun _ => by simp)
  norm_num at this

example : ¬Set.univ.PairwiseDisjoint (fun _ : Bool => ({()} : Finset Unit)) := by
  intro h
  have := h (Set.mem_univ true) (Set.mem_univ false) (by decide)
  simp [Function.onFun] at this

-- At price `0` the losing bidder strictly demands the item.
example : ¬IsWalrasian twin (fun i => if i then {()} else ∅) (fun _ => 0) := by
  intro h
  have := h.demand false {()}
  norm_num [twin] at this

-- Every Walrasian price of this market is exactly `1`, independently of the existence proof.
example (A : Bool → Finset Unit) (p : Unit → ℝ) (h : IsWalrasian twin A p) : p () = 1 := by
  have dt := h.demand true
  have df := h.demand false
  rcases unitBundles (A true) with ht | ht <;> rcases unitBundles (A false) with hf | hf
  · have := h.unallocated_price_eq_zero () (fun i => by cases i <;> simp [ht, hf])
    have := dt {()}
    simp [twin, ht] at this
    linarith
  · have h1 := dt {()}
    have h2 := df ∅
    simp [twin, ht, hf] at h1 h2
    linarith
  · have h1 := dt ∅
    have h2 := df {()}
    simp [twin, ht, hf] at h1 h2
    linarith
  · have := h.disjoint (Set.mem_univ true) (Set.mem_univ false) (by decide)
    simp [Function.onFun, ht, hf] at this

-- No bidders: the theorem applies, and every Walrasian price vector is zero.
example : ∃ (A : Empty → Finset Bool) (p : Bool → ℝ), IsWalrasian (fun e => e.elim) A p :=
  let ⟨A, p, h, _⟩ := exists_isWalrasian_of_isGrossSubstitutes (ι := Empty) (M := Bool)
    (fun e => e.elim) (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
  ⟨A, p, h⟩

example (A : Empty → Finset Bool) (p : Bool → ℝ) (h : IsWalrasian (fun e => e.elim) A p) :
    p = 0 :=
  funext fun j => h.unallocated_price_eq_zero j (fun e => e.elim)

-- No goods: the theorem applies to a constant valuation.
example : ∃ (A : Bool → Finset Empty) (p : Empty → ℝ),
    IsWalrasian (fun _ _ => (0 : ℝ)) A p := by
  have hgs : ∀ _ : Bool, IsGrossSubstitutes (fun _ : Finset Empty => (0 : ℝ)) :=
    fun _ _ _ _ _ S _ => ⟨S, fun T => by simp [Subsingleton.elim T S], fun j => j.elim⟩
  obtain ⟨A, p, h, -⟩ := exists_isWalrasian_of_isGrossSubstitutes (fun _ _ => (0 : ℝ))
    (fun _ => rfl) (fun _ => monotone_const) hgs
  exact ⟨A, p, h⟩

-- Nonnegative additive valuations on two goods are covered.
example (w : Bool → Bool → ℝ) (hw : ∀ i j, 0 ≤ w i j) :
    ∃ A p, IsWalrasian (fun i S => ∑ j ∈ S, w i j) A p := by
  obtain ⟨A, p, h, -⟩ := exists_isWalrasian_of_isGrossSubstitutes
    (fun i S => ∑ j ∈ S, w i j) (fun _ => by simp)
    (fun i _ _ hST => Finset.sum_le_sum_of_subset_of_nonneg hST (fun j _ _ => hw i j))
    (fun i => isGrossSubstitutes_sum (w i))
  exact ⟨A, p, h⟩

-- The approximate equilibrium welfare bound holds for every feasible comparison allocation.
example : ∃ A : Bool → Finset Unit, Set.univ.PairwiseDisjoint A ∧
    ∀ T : Bool → Finset Unit, Set.univ.PairwiseDisjoint T →
      ∑ i, twin i (T i) ≤ ∑ i, twin i (A i) + 1 / 10 := by
  obtain ⟨A, -, hA, -, -, -, hw⟩ := exists_approxEquilibrium_of_isGrossSubstitutes twin
    twin_empty twin_monotone twin_isGrossSubstitutes (ε := 1 / 10) (by norm_num)
  exact ⟨A, hA, fun T hT => by simpa using hw T hT⟩

-- Only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
#print axioms exists_isWalrasian_of_isGrossSubstitutes

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
