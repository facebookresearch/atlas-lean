/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionAllocation
public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionDemand
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exercises for weeks 1–6 of the graduate combinatorial auctions course

General results and small worked markets from the exercise set for bundles, demand and winner
determination.

* Week 1: a normalized monotone valuation is nonnegative, neither hypothesis can be dropped, and
  the three-good coverage valuation of Exercise 1.1 with its table and marginal values.
* Week 2: demand is unchanged by adding a constant to the valuation and by scaling valuation and
  prices by the same positive factor (Exercise 2.2); a demand answer does not determine the
  optimal surplus, and a tied singleton has two legal answers; item prices cannot leave every
  bundle of a complementary pair at zero surplus, while the pair is demanded at nonnegative item
  prices exactly when each price is at most `3` and their sum at most `4` (Exercise 2.3).
* Week 6: feasible allocations correspond to maps sending each good to its owner or to nobody,
  so there are `(n + 1) ^ m` of them (Exercise 6.2); a lone bidder who dislikes the only good has
  optimal welfare `0`, not the `-1` a total assignment would force (Exercise 6.3).
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.MechanismDesign.CombinatorialAuctionEarlyExercises

open Finset
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

/-! ### Week 1: bundles and free disposal -/

/-- **Normalized monotone valuations are nonnegative** (Exercise 1.2). -/
theorem nonneg_of_monotone {M : Type*} {v : Finset M → ℝ} (hv : Monotone v) (h0 : v ∅ = 0)
    (S : Finset M) : 0 ≤ v S :=
  h0 ▸ hv (Finset.empty_subset S)

/-- **Normalization alone does not give nonnegativity** (Exercise 1.3). -/
theorem exists_normalized_neg :
    ∃ v : Finset (Fin 1) → ℝ, v ∅ = 0 ∧ v {0} < 0 :=
  ⟨fun S => if S = ∅ then 0 else -1, by simp, by norm_num⟩

/-- **Monotonicity alone does not give nonnegativity** (Exercise 1.3). -/
theorem exists_monotone_neg :
    ∃ v : Finset (Fin 1) → ℝ, Monotone v ∧ v ∅ < 0 :=
  ⟨fun _ => -1, fun _ _ _ => le_rfl, by norm_num⟩

/-- The sets covered by the three goods of Exercise 1.1: good `0` covers `{0, 1}`, good `1`
covers `{1, 2}` and good `2` covers `{2}`. -/
def cover : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {2}]

/-- **Coverage valuation.** The number of elements covered by a bundle. -/
def coverage (S : Finset (Fin 3)) : ℕ := (S.biUnion cover).card

/-- **The coverage table of Exercise 1.1.** -/
theorem coverage_table :
    coverage ∅ = 0 ∧ coverage {0} = 2 ∧ coverage {1} = 2 ∧ coverage {2} = 1 ∧
      coverage {0, 1} = 3 ∧ coverage {0, 2} = 3 ∧ coverage {1, 2} = 2 ∧
      coverage {0, 1, 2} = 3 := by
  decide

/-- **Coverage is monotone.** -/
theorem coverage_monotone : Monotone coverage := fun _ _ h =>
  Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ h)

/-- **Marginal values of good `2`.** It adds `1` to the empty bundle and nothing to `{1}`. -/
theorem coverage_marginal :
    coverage {2} = coverage ∅ + 1 ∧ coverage {1, 2} = coverage {1} := by
  decide

/-- **Coverage has diminishing marginal values.** Checked over all bundles of the three goods. -/
theorem coverage_diminishing :
    ∀ S T : Finset (Fin 3), S ⊆ T → ∀ j ∉ T,
      coverage (insert j T) + coverage S ≤ coverage (insert j S) + coverage T := by
  decide

/-! ### Week 2: demand and queries -/

section Demand

variable {M : Type*}

/-- **Adding a constant to the valuation leaves demand unchanged** (Exercise 2.2). -/
theorem demand_add_const (v : Finset M → ℝ) (c : ℝ) (p : M → ℝ) :
    demand (fun S => v S + c) p = demand v p := by
  ext S
  simp only [demand, Set.mem_ofPred_eq]
  exact forall_congr' fun T => by constructor <;> intro h <;> linarith

/-- **Scaling valuation and prices by the same positive factor leaves demand unchanged**
(Exercise 2.2). -/
theorem demand_smul (v : Finset M → ℝ) (p : M → ℝ) {r : ℝ} (hr : 0 < r) :
    demand (fun S => r * v S) (fun j => r * p j) = demand v p := by
  ext S
  simp only [demand, Set.mem_ofPred_eq, ← Finset.mul_sum, ← mul_sub]
  exact forall_congr' fun T =>
    ⟨fun h => le_of_mul_le_mul_left h hr, fun h => mul_le_mul_of_nonneg_left h hr.le⟩

/-- **Demand is invariant under positive affine maps of the surplus** (Exercise 2.2). -/
theorem demand_affine (v : Finset M → ℝ) (p : M → ℝ) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    demand (fun S => r * v S + c) (fun j => r * p j) = demand v p := by
  rw [demand_add_const (fun S => r * v S) c, demand_smul v p hr]

end Demand

/-- **A tied singleton has two legal answers** (Exercise 2.1). One good worth `2` at price `2`:
both the empty bundle and the good are demanded. -/
theorem demand_singleton_tie :
    demand (fun S : Finset (Fin 1) => if (0 : Fin 1) ∈ S then (2 : ℝ) else 0) (fun _ => 2) =
      {∅, {0}} := by
  have hS : ∀ S : Finset (Fin 1), S = ∅ ∨ S = {0} := by decide
  ext S
  simp only [demand, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro _
    exact hS S
  · rintro (rfl | rfl) T <;> rcases hS T with rfl | rfl <;> norm_num

/-- Demand for an additive valuation with constant weight `w` on one good at price `1`. -/
private theorem demand_const_weight {w : ℝ} (hw : 1 < w) :
    demand (fun S : Finset (Fin 1) => ∑ _j ∈ S, w) (fun _ => 1) = {Finset.univ} := by
  ext S
  rw [mem_demand_sum_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, hout⟩
    by_contra hne
    obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
      by_contra h
      push Not at h
      exact hne (Finset.eq_univ_iff_forall.2 h)
    linarith [hout j hj]
  · rintro rfl
    exact ⟨fun _ _ => hw.le, fun j hj => absurd (Finset.mem_univ j) hj⟩

/-- **A demand answer does not determine the objective** (Exercise 2.3). Additive valuations with
weight `2` and weight `3` on one good have the same demand at price `1`, but different optimal
surpluses. -/
theorem demand_answer_not_objective :
    ∃ S : Finset (Fin 1),
      demand (fun T => ∑ _j ∈ T, (2 : ℝ)) (fun _ => 1) = {S} ∧
      demand (fun T => ∑ _j ∈ T, (3 : ℝ)) (fun _ => 1) = {S} ∧
      (∑ _j ∈ S, (2 : ℝ)) - ∑ _j ∈ S, (1 : ℝ) ≠ (∑ _j ∈ S, (3 : ℝ)) - ∑ _j ∈ S, (1 : ℝ) :=
  ⟨Finset.univ, demand_const_weight (by norm_num), demand_const_weight (by norm_num), by
    simp⟩

/-- The complementary pair of Exercise 2.3: each good alone is worth `1`, both together `4`. -/
def pairValue (S : Finset (Fin 2)) : ℝ :=
  if S = {0, 1} then 4 else if S = ∅ then 0 else 1

private theorem bundles2 (S : Finset (Fin 2)) : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  revert S
  decide

/-- **When the pair is demanded at item prices** (Exercise 2.3). The pair is demanded exactly when
each price is at most `3` and the two sum to at most `4`; no sign condition on prices is needed. -/
theorem pair_mem_demand_iff (p : Fin 2 → ℝ) :
    ({0, 1} : Finset (Fin 2)) ∈ demand pairValue p ↔ p 0 ≤ 3 ∧ p 1 ≤ 3 ∧ p 0 + p 1 ≤ 4 := by
  have h01 : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
  have h0 : ({0} : Finset (Fin 2)) ≠ {0, 1} := by decide
  have h1 : ({1} : Finset (Fin 2)) ≠ {0, 1} := by decide
  have hpair : ∑ j ∈ ({0, 1} : Finset (Fin 2)), p j = p 0 + p 1 := by
    rw [Finset.sum_pair (by decide)]
  simp only [demand, Set.mem_ofPred_eq]
  constructor
  · intro h
    have ha := h {0}
    have hb := h {1}
    have he := h ∅
    simp only [pairValue, h0, h1, h01, h01.symm, ite_true, ite_false, Finset.singleton_ne_empty,
      Finset.sum_singleton, Finset.sum_empty, hpair] at ha hb he
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨ha, hb, hs⟩ T
    rcases bundles2 T with rfl | rfl | rfl | rfl <;>
      simp only [pairValue, h0, h1, h01, h01.symm, ite_true, ite_false, Finset.singleton_ne_empty,
        Finset.sum_singleton, Finset.sum_empty, hpair] <;> linarith

/-- **Item prices cannot price the pair like a bundle tariff** (Exercise 2.3). The personalized
bundle tariff `P = pairValue` leaves every bundle at surplus `0`; no item prices do. -/
theorem not_item_prices_zero_surplus :
    ¬ ∃ p : Fin 2 → ℝ, ∀ S, pairValue S - ∑ j ∈ S, p j = 0 := by
  rintro ⟨p, hp⟩
  have ha := hp {0}
  have hb := hp {1}
  have hab := hp {0, 1}
  have h0 : ({0} : Finset (Fin 2)) ≠ {0, 1} := by decide
  have h1 : ({1} : Finset (Fin 2)) ≠ {0, 1} := by decide
  rw [Finset.sum_pair (by decide)] at hab
  simp only [pairValue, h0, h1, ite_true, ite_false, Finset.singleton_ne_empty,
    Finset.sum_singleton] at ha hb hab
  linarith

/-- **The bundle tariff leaves every bundle at surplus zero.** -/
theorem bundle_tariff_zero_surplus (S : Finset (Fin 2)) : pairValue S - pairValue S = 0 :=
  sub_self _

/-! ### Week 6: winner determination -/

namespace Allocation

variable {ι M : Type*} [Fintype ι] [Fintype M] [DecidableEq ι] [DecidableEq M]

open Classical in
/-- The owner of good `j` in the allocation `A`, or `none` if `j` is unallocated. -/
noncomputable def owner (A : Allocation ι M) (j : M) : Option ι :=
  if h : ∃ i, j ∈ A.bundle i then some (Classical.choose h) else none

omit [Fintype M] in
/-- **The owner map determines membership.** -/
theorem owner_eq_some_iff (A : Allocation ι M) (j : M) (i : ι) :
    owner A j = some i ↔ j ∈ A.bundle i := by
  classical
  unfold owner
  constructor
  · intro h
    split_ifs at h with hex
    rw [← Option.some_injective _ h]
    exact Classical.choose_spec hex
  · intro hj
    have hex : ∃ i, j ∈ A.bundle i := ⟨i, hj⟩
    split_ifs
    congr 1
    by_contra hne
    exact A.notMem_of_mem hne (Classical.choose_spec hex) hj

/-- The allocation whose bundle for bidder `i` is the set of goods `f` sends to `i`. -/
def ofOwner (f : M → Option ι) : Allocation ι M :=
  ⟨fun i => Finset.univ.filter fun j => f j = some i, by
    intro i _ k _ hik
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hi hk
    simp only [Finset.mem_filter] at hi hk
    exact hik (Option.some_injective _ (hi.2.symm.trans hk.2))⟩

omit [Fintype ι] [DecidableEq M] in
theorem mem_ofOwner (f : M → Option ι) (i : ι) (j : M) : j ∈ (ofOwner f).bundle i ↔ f j = some i := by
  simp [ofOwner]

/-- **Allocations as owner maps** (Exercise 6.2). A feasible allocation is the same as a map
sending each good to the bidder holding it, or to `none` if it is unallocated. -/
noncomputable def equivOwner : Allocation ι M ≃ (M → Option ι) where
  toFun A := owner A
  invFun := ofOwner
  left_inv A := by
    ext i j
    rw [mem_ofOwner, owner_eq_some_iff]
  right_inv f := by
    funext j
    show owner (ofOwner f) j = f j
    cases hf : owner (ofOwner f) j with
    | none =>
      cases hfj : f j with
      | none => rfl
      | some i =>
        have := (owner_eq_some_iff (ofOwner f) j i).2 ((mem_ofOwner f i j).2 hfj)
        rw [hf] at this
        simp at this
    | some i =>
      have := (mem_ofOwner f i j).1 ((owner_eq_some_iff (ofOwner f) j i).1 hf)
      exact this.symm

end Allocation

/-- **Counting feasible allocations** (Exercise 6.2). With `n` bidders and `m` goods there are
exactly `(n + 1) ^ m` feasible allocations. -/
theorem card_allocation (ι M : Type*) [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M] :
    Fintype.card (Allocation ι M) = (Fintype.card ι + 1) ^ Fintype.card M := by
  rw [Fintype.card_congr Allocation.equivOwner, Fintype.card_fun, Fintype.card_option]

/-- **Two bidders and two goods give nine allocations.** -/
theorem card_allocation_two_two : Fintype.card (Allocation (Fin 2) (Fin 2)) = 9 := by
  rw [card_allocation]
  simp

/-- **With no bidders there is exactly one allocation.** -/
theorem card_allocation_no_bidders (M : Type*) [Fintype M] [DecidableEq M] :
    Fintype.card (Allocation Empty M) = 1 := by
  rw [card_allocation]
  simp

/-- A lone bidder who values the only good at `-1`. -/
def dislike (_ : Fin 1) (S : Finset (Fin 1)) : ℝ := if (0 : Fin 1) ∈ S then -1 else 0

/-- **Partial allocation versus total assignment** (Exercise 6.3). Leaving the good unsold is
optimal, with welfare `0`; a total assignment would have to give the good away at `-1`. -/
theorem maxWelfare_dislike : maxWelfare dislike = 0 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun A _ => ?_
    simp only [Fin.sum_univ_one, dislike]
    split_ifs <;> norm_num
  · refine le_trans (le_of_eq ?_) (welfare_le_maxWelfare dislike Allocation.empty)
    simp [dislike]

/-- **The total assignment is worse.** Giving the good to the bidder has welfare `-1`. -/
theorem dislike_total : dislike 0 {0} = -1 := by
  simp [dislike]

end MathlibExtTest.GameTheory.MechanismDesign.CombinatorialAuctionEarlyExercises
