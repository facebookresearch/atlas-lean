/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionMatching
public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionGrandBundle
public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionHierarchy
public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionVCG
public import MathlibExt.GameTheory.MechanismDesign.WalrasianWelfare
public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionSeparationsNoWalrasian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Course client: bridges between the combinatorial auction modules

The course modules were written independently. Each states feasibility its own way: raw
bundle families `A : ι → Finset M` with `Set.univ.PairwiseDisjoint A` (demand, Walrasian
equilibria, welfare theorems, matchings, the grand-bundle auction) or the bundled structure
`Allocation ι M` (winner determination and VCG). This client checks that the published
statements fit together:

* a Walrasian allocation is an optimal `Allocation` (`isOptimal_of_isWalrasian`);
* the maximum weight of a matching is `maxWelfare` of the unit-demand profile
  (`isGreatest_matchingWeightValues_maxWelfare`), so unit-demand VCG payments are matching
  pivots (`vcgPayment_unitDemand_eq`);
* for normalized, monotone valuations, maximum welfare is at most the number of bidders times
  the welfare of giving the grand bundle to a highest bidder
  (`maxWelfare_le_card_mul_grandBundleWelfare`);
* the witness `unitDemandPair` is `unitDemand` with all weights one
  (`unitDemandPair_eq_unitDemand`), so it inherits the hierarchy theorems.

Which identifications are definitional is recorded next to each bridge.
-/

public section

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction.CourseClient

open Finset
open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

/-! ### Walrasian equilibria and optimal allocations -/

/-- The bundles of a Walrasian equilibrium as an `Allocation`. The structure's disjointness
field is the same proposition as `IsWalrasian.disjoint`, so this is a repackaging. -/
def walrasianAllocation {ι M : Type*} [Fintype ι] [Fintype M] {v : ι → Finset M → ℝ}
    {A : ι → Finset M} {p : M → ℝ} (h : IsWalrasian v A p) : Allocation ι M :=
  ⟨A, h.disjoint⟩

/-- **First welfare theorem, bundled.** A Walrasian allocation is optimal among all feasible
allocations, in the sense used by winner determination and VCG. -/
theorem isOptimal_of_isWalrasian {ι M : Type*} [Fintype ι] [Fintype M] [DecidableEq M]
    {v : ι → Finset M → ℝ} {A : ι → Finset M} {p : M → ℝ} (h : IsWalrasian v A p) :
    IsOptimal v (walrasianAllocation h) :=
  fun B => h.sum_le B.disjoint

/-- A Walrasian allocation attains `maxWelfare`. -/
theorem welfare_eq_maxWelfare_of_isWalrasian {ι M : Type*} [Fintype ι] [Fintype M]
    [DecidableEq M] {v : ι → Finset M → ℝ} {A : ι → Finset M} {p : M → ℝ}
    (h : IsWalrasian v A p) : ∑ i, v i (A i) = maxWelfare v :=
  (isOptimal_of_isWalrasian h).welfare_eq_maxWelfare

/-! ### Matchings and winner determination -/

/-- **The optimum of winner determination for unit-demand bidders.** `maxWelfare` of the
unit-demand profile is the maximum unit-demand welfare over feasible bundle families. The
welfare `unitDemandWelfare w A` unfolds to `∑ i, unitDemand (w i) (A i)`, the summand of
`maxWelfare`, so only the bundling of feasibility differs. -/
theorem isGreatest_unitDemandWelfareValues_maxWelfare {ι M : Type*} [Fintype ι] [Fintype M]
    (w : ι → M → ℝ) :
    IsGreatest (unitDemandWelfare w '' {A | Set.univ.PairwiseDisjoint A})
      (maxWelfare fun i => unitDemand (w i)) :=
  ⟨⟨(allocate _).bundle, (allocate _).disjoint, welfare_allocate _⟩, by
    rintro _ ⟨A, hA, rfl⟩
    exact welfare_le_maxWelfare (fun i => unitDemand (w i)) ⟨A, hA⟩⟩

/-- **Maximum-weight matching is winner determination.** The maximum weight of a bipartite
matching is `maxWelfare` of the corresponding unit-demand profile. -/
theorem isGreatest_matchingWeightValues_maxWelfare {ι M : Type*} [Fintype ι] [Fintype M]
    (w : ι → M → ℝ) :
    IsGreatest (matchingWeight w '' {B | IsMatching B}) (maxWelfare fun i => unitDemand (w i)) :=
  (isGreatest_unitDemandWelfare_iff w _).1 (isGreatest_unitDemandWelfareValues_maxWelfare w)

/-- **Unit-demand VCG payments are matching pivots.** If `x` is the maximum weight of a
matching of the bidders other than `i`, bidder `i` pays `x` minus the others' welfare in the
chosen allocation. -/
theorem vcgPayment_unitDemand_eq {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    (w : ι → M → ℝ) (i : ι) {x : ℝ}
    (hx : IsGreatest (matchingWeight (fun j : {j // j ≠ i} => w j) '' {B | IsMatching B}) x) :
    vcgPayment (fun j => unitDemand (w j)) i =
      x - ∑ j ∈ univ.erase i, unitDemand (w j) ((allocate fun j => unitDemand (w j)).bundle j) := by
  rw [vcgPayment_eq, (isGreatest_matchingWeightValues_maxWelfare
    (fun j : {j // j ≠ i} => w j)).unique hx]

/-- **Unit-demand VCG payments are bounded.** A bidder pays nothing negative and at most its
value for its own bundle, because unit-demand valuations are normalized. -/
theorem vcgPayment_unitDemand_mem {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    (w : ι → M → ℝ) (i : ι) :
    0 ≤ vcgPayment (fun j => unitDemand (w j)) i ∧
      vcgPayment (fun j => unitDemand (w j)) i ≤
        unitDemand (w i) ((allocate fun j => unitDemand (w j)).bundle i) := by
  refine ⟨vcgPayment_nonneg _ i, ?_⟩
  have := vcgPayment_le (fun j => unitDemand (w j)) i
  simpa using this

/-! ### The grand-bundle auction against the optimum -/

/-- For normalized, monotone valuations, if `w` always picks a highest grand-bundle bid,
maximum feasible welfare is at most the number of bidders times the welfare from giving
the grand bundle to that winner. -/
theorem maxWelfare_le_card_mul_grandBundleWelfare {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype M] {w : (ι → ℝ) → ι} (hw : ∀ (t : ι → ℝ) (j : ι), t j ≤ t (w t))
    {v : ι → Finset M → ℝ} (hmono : ∀ i, Monotone (v i)) (hnorm : ∀ i, v i ∅ = 0) :
    maxWelfare v ≤ Fintype.card ι * ∑ i, v i (grandBundleAllocation w v i) := by
  rw [← welfare_allocate v]
  exact welfare_le_card_mul_grandBundleWelfare hw hmono hnorm _

/-- Unit-demand bidders fit the grand-bundle theorems: no unit-demand misreport `w'` helps a
bidder whose true weights are `t i`, and truthful utilities and payments are nonnegative. -/
example {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [Nontrivial ι]
    {w : (ι → ℝ) → ι} (hw : ∀ (t : ι → ℝ) (j : ι), t j ≤ t (w t)) (t : ι → M → ℝ) (i : ι)
    (w' : M → ℝ) :
    grandBundleUtility w (fun j => unitDemand (t j))
        (Function.update (fun j => unitDemand (t j)) i (unitDemand w')) i ≤
      grandBundleUtility w (fun j => unitDemand (t j)) (fun j => unitDemand (t j)) i ∧
    0 ≤ grandBundleUtility w (fun j => unitDemand (t j)) (fun j => unitDemand (t j)) i ∧
    0 ≤ grandBundlePayment w (fun j => unitDemand (t j)) i :=
  ⟨grandBundle_truthful hw (fun j => unitDemand_mono (t j)) (fun j => unitDemand_empty (t j)) i
      (unitDemand_mono w') (unitDemand_empty w'),
    grandBundleUtility_nonneg hw i (unitDemand_empty (t i)),
    grandBundlePayment_nonneg w (fun j => unitDemand_nonneg (t j) univ) i⟩

/-! ### The witness unit-demand valuation -/

/-- **`unitDemandPair` is unit demand with all weights one.** The two definitions are not
definitionally equal (`if S.Nonempty then 1 else 0` against a fold of `max` from `0`); they
agree on every bundle. -/
theorem unitDemandPair_eq_unitDemand : unitDemandPair = unitDemand fun _ : Fin 2 => (1 : ℝ) := by
  funext S
  unfold unitDemandPair
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact le_antisymm (le_unitDemand_of_mem (fun _ : Fin 2 => (1 : ℝ)) hj)
      (unitDemand_le_iff.2 ⟨zero_le_one, fun _ _ => le_rfl⟩)
  · rw [not_nonempty_iff_eq_empty] at h
    simp [h]

/-- All-ones unit demand on two goods is gross substitutes (witness module) and normalized
monotone (matching module), so the hierarchy makes it XOS. -/
theorem isXOS_unitDemand_one : IsXOS (unitDemand fun _ : Fin 2 => (1 : ℝ)) := by
  rw [← unitDemandPair_eq_unitDemand]
  exact unitDemandPair_isGrossSubstitutes.isXOS unitDemandPair_empty
    fun _ _ h => unitDemandPair_mono h

/-- The hierarchy's diminishing-marginals theorem on a concrete gross-substitutes valuation,
checked against a direct computation: adding good `1` gains `1` at `∅` and `0` at `{0}`. -/
example : unitDemandPair (insert 1 {0}) - unitDemandPair {0} ≤
    unitDemandPair (insert 1 ∅) - unitDemandPair ∅ :=
  unitDemandPair_isGrossSubstitutes.diminishing_marginal (fun _ _ h => unitDemandPair_mono h)
    (empty_subset _) (by decide)

example : unitDemandPair (insert 1 {0}) - unitDemandPair {0} = 0 ∧
    unitDemandPair (insert 1 ∅) - unitDemandPair ∅ = 1 := by
  norm_num [unitDemandPair]

/-- Subadditivity from the hierarchy agrees with the witness module's direct lattice check. -/
example (S T : Finset (Fin 2)) : unitDemandPair (S ∪ T) ≤ unitDemandPair S + unitDemandPair T :=
  unitDemandPair_eq_unitDemand ▸ isXOS_unitDemand_one.subadditive S T

/-! ### The witness XOS statements are `IsXOS` -/

/-- The witness module's expanded XOS statement is the body of `IsXOS`, definitionally. -/
example : IsXOS xosNotSubmodular := xosNotSubmodular_xos

example : ¬ IsXOS subadditiveNotXOS := subadditiveNotXOS_not_xos

/-- The hierarchy's subadditivity of XOS valuations applies to the witness. -/
example (S T : Finset (Fin 3)) :
    xosNotSubmodular (S ∪ T) ≤ xosNotSubmodular S + xosNotSubmodular T :=
  (show IsXOS xosNotSubmodular from xosNotSubmodular_xos).subadditive S T

/-! ### An optimal allocation need not be Walrasian -/

/-- In Example 11.14 the optimum welfare is `3`, an optimal `Allocation` exists, and yet no
prices support any allocation: the converse of `isOptimal_of_isWalrasian` fails. -/
example : maxWelfare noWalrasianValue = 3 ∧
    (∃ A : Allocation (Fin 2) (Fin 2), IsOptimal noWalrasianValue A) ∧
    ∀ (A : Fin 2 → Finset (Fin 2)) (p : Fin 2 → ℝ), ¬ IsWalrasian noWalrasianValue A p := by
  refine ⟨le_antisymm ?_ ?_, exists_isOptimal _, noWalrasianValue_not_isWalrasian⟩
  · rw [← welfare_allocate]
    exact noWalrasianValue_integral_le _ (allocate _).disjoint
  · rw [← noWalrasianValue_integral_opt.2]
    exact welfare_le_maxWelfare _ ⟨_, noWalrasianValue_integral_opt.1⟩

/-! ### A unit-demand market priced by VCG

Two bidders both value item `0` at `3`; bidder `0` values item `1` at `2`, bidder `1` at `0`.
The optimum `5` gives item `1` to bidder `0` and item `0` to bidder `1`. Without bidder `0`,
bidder `1` would get `3`; without bidder `1`, bidder `0` would get `3`. So bidder `0` pays
`3 - 3 = 0` and bidder `1` pays `3 - 2 = 1`. -/

private def conflictW : Fin 2 → Fin 2 → ℝ := ![![3, 2], ![3, 0]]

private abbrev conflictV : Fin 2 → Finset (Fin 2) → ℝ := fun i => unitDemand (conflictW i)

private theorem fin2_cases (S : Finset (Fin 2)) : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  revert S; decide

private theorem univ_fin2 : (univ : Finset (Fin 2)) = {0, 1} := by decide

/-- Every feasible bundle family has welfare at most `5`, and welfare `5` forces bidder `0`
to value its bundle at `2` and bidder `1` at `3`. Checked over all sixteen families. -/
private theorem conflict_cases (A : Fin 2 → Finset (Fin 2)) (hA : Set.univ.PairwiseDisjoint A) :
    conflictV 0 (A 0) + conflictV 1 (A 1) ≤ 5 ∧
      (conflictV 0 (A 0) + conflictV 1 (A 1) = 5 →
        conflictV 0 (A 0) = 2 ∧ conflictV 1 (A 1) = 3) := by
  have hd : Disjoint (A 0) (A 1) := hA (Set.mem_univ _) (Set.mem_univ _) (by decide)
  rcases fin2_cases (A 0) with h0 | h0 | h0 | h0 <;>
  rcases fin2_cases (A 1) with h1 | h1 | h1 | h1 <;>
  rw [h0, h1] at hd ⊢ <;>
  first
    | (exfalso; revert hd; decide)
    | norm_num [conflictV, unitDemand, conflictW]

private def swapAllocation : Allocation (Fin 2) (Fin 2) :=
  ⟨![{1}, {0}], by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | simp [Function.onFun]⟩

private theorem conflict_maxWelfare : maxWelfare conflictV = 5 := by
  apply le_antisymm
  · rw [← welfare_allocate, Fin.sum_univ_two]
    exact (conflict_cases _ (allocate _).disjoint).1
  · have h := welfare_le_maxWelfare conflictV swapAllocation
    rw [Fin.sum_univ_two] at h
    norm_num [swapAllocation, conflictV, unitDemand, conflictW] at h
    linarith

private theorem conflict_allocate :
    conflictV 0 ((allocate conflictV).bundle 0) = 2 ∧
      conflictV 1 ((allocate conflictV).bundle 1) = 3 := by
  have h := welfare_allocate conflictV
  rw [conflict_maxWelfare, Fin.sum_univ_two] at h
  exact (conflict_cases _ (allocate _).disjoint).2 h

/-- With at most one bidder and monotone valuations, assigning every good to that bidder when
present attains maximum welfare. -/
private theorem maxWelfare_subsingleton {ι M : Type*} [Fintype ι] [Fintype M] [Subsingleton ι]
    {b : ι → Finset M → ℝ} (hmono : ∀ i, Monotone (b i)) : maxWelfare b = ∑ i, b i univ := by
  apply le_antisymm
  · rw [← welfare_allocate]
    exact sum_le_sum fun i _ => hmono i (subset_univ _)
  · exact welfare_le_maxWelfare b
      ⟨fun _ => univ, fun i _ j _ hij => absurd (Subsingleton.elim i j) hij⟩

private instance uniqueOther (i : Fin 2) : Unique {j : Fin 2 // j ≠ i} where
  default := ⟨if i = 0 then 1 else 0, by fin_cases i <;> decide⟩
  uniq := fun ⟨j, hj⟩ => by
    apply Subtype.ext
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | rfl

private theorem conflict_others (i : Fin 2) :
    (maxWelfare fun j : {j // j ≠ i} => conflictV j) = 3 := by
  rw [maxWelfare_subsingleton fun j => unitDemand_mono _, Fintype.sum_unique, univ_fin2]
  fin_cases i
  · rw [Unique.default_eq (⟨1, by decide⟩ : {j : Fin 2 // j ≠ 0})]
    norm_num [conflictV, unitDemand, conflictW]
  · rw [Unique.default_eq (⟨0, by decide⟩ : {j : Fin 2 // j ≠ 1})]
    norm_num [conflictV, unitDemand, conflictW]

private theorem erase_zero : (univ : Finset (Fin 2)).erase 0 = {1} := by decide

private theorem erase_one : (univ : Finset (Fin 2)).erase 1 = {0} := by decide

/-- Bidder `0` pays `0`, computed through the published payment formula. -/
example : vcgPayment conflictV 0 = 0 := by
  rw [vcgPayment_eq, conflict_others, erase_zero, sum_singleton, conflict_allocate.2]
  norm_num

/-- Bidder `1` pays `1`. -/
example : vcgPayment conflictV 1 = 1 := by
  rw [vcgPayment_eq, conflict_others, erase_one, sum_singleton, conflict_allocate.1]
  norm_num

/-- The same payment through the matching bridge: the others' maximum matching weight is `3`. -/
example : vcgPayment conflictV 1 = 1 := by
  have hx : IsGreatest
      (matchingWeight (fun j : {j // j ≠ (1 : Fin 2)} => conflictW j) '' {B | IsMatching B}) 3 := by
    have := isGreatest_matchingWeightValues_maxWelfare fun j : {j // j ≠ (1 : Fin 2)} => conflictW j
    rwa [show (maxWelfare fun j : {j // j ≠ (1 : Fin 2)} => unitDemand (conflictW j)) = 3 from
      conflict_others 1] at this
  rw [vcgPayment_unitDemand_eq conflictW 1 hx, erase_one, sum_singleton]
  have := conflict_allocate.1
  simp only [conflictV] at this
  rw [this]
  norm_num

/-- The payment bound from `vcgPayment_le`: bidder `1` pays at most its value `3`. -/
example : vcgPayment conflictV 1 ≤ 3 :=
  conflict_allocate.2 ▸ (vcgPayment_unitDemand_mem conflictW 1).2

/-- The grand-bundle auction on the same market: one bidder takes both goods for welfare `3`,
within the factor `2` of the optimum `5`. -/
example {w : (Fin 2 → ℝ) → Fin 2} (hw : ∀ (t : Fin 2 → ℝ) (j : Fin 2), t j ≤ t (w t)) :
    (5 : ℝ) ≤ 2 * ∑ i, conflictV i (grandBundleAllocation w conflictV i) := by
  have h := maxWelfare_le_card_mul_grandBundleWelfare hw (fun i => unitDemand_mono (conflictW i))
    (fun i => unitDemand_empty (conflictW i))
  rwa [conflict_maxWelfare, Fintype.card_fin, Nat.cast_ofNat] at h

-- Each bidder values either singleton at 4, but the pair at only 1 or 2. The profile is
-- normalized, not monotone: even a highest-bid winner fails the factor-two guarantee.
private def smallerPair (i : Fin 2) (S : Finset (Fin 2)) : ℝ :=
  if S.card = 1 then 4 else if S.card = 2 then (if i = 0 then 1 else 2) else 0

example {w : (Fin 2 → ℝ) → Fin 2} (hw : ∀ (t : Fin 2 → ℝ) (j : Fin 2), t j ≤ t (w t)) :
    (∑ i, smallerPair i (grandBundleAllocation w smallerPair i)) = 2 ∧
      2 * (∑ i, smallerPair i (grandBundleAllocation w smallerPair i)) <
        maxWelfare smallerPair := by
  have hmax : smallerPair 1 univ ≤ smallerPair (w (grandBundleBids smallerPair)) univ :=
    hw (grandBundleBids smallerPair) 1
  have hle (i : Fin 2) : smallerPair i univ ≤ 2 := by fin_cases i <;> norm_num [smallerPair]
  have htwo : (∑ i, smallerPair i (grandBundleAllocation w smallerPair i)) = 2 := by
    rw [grandBundleWelfare_eq w (by simp [smallerPair])]
    exact le_antisymm (hle _) (by simpa [smallerPair] using hmax)
  have hsplit := welfare_le_maxWelfare smallerPair swapAllocation
  rw [Fin.sum_univ_two] at hsplit
  norm_num [swapAllocation, smallerPair] at hsplit
  exact ⟨htwo, by rw [htwo]; linarith⟩

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction.CourseClient
