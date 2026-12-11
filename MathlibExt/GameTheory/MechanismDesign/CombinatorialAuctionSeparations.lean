/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionDemand
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict separations in the valuation hierarchy

Four small valuations, each normalized and monotone, separate adjacent classes of the
hierarchy additive ⊂ gross substitutes ⊂ submodular ⊂ XOS ⊂ subadditive. Each witness is
shown to belong to the weaker class and not to the stronger one, with an independent proof
for each side.

* `unitDemandPair`: two goods, value one for any nonempty bundle. Gross substitutes (proved
  directly for all nonnegative prices, including ties at price zero) but not additive.
* `submodularNotGS`: `min 4 (2a + 2b + 4c)` on three goods. Submodular but not gross
  substitutes: at prices `(0, 1, 2)` the unique demand is `{a, b}`; after the price of `a`
  rises to `2` the unique demand is `{c}`, so `b` is lost although its price is unchanged.
* `xosNotSubmodular`: value `0, 2, 2, 3` by cardinality on three goods. XOS, being the
  maximum of the three singleton clauses of weight two and the all-ones clause, but not
  submodular.
* `subadditiveNotXOS`: value `0, 2, 3, 5` by cardinality on three goods. Subadditive but
  not XOS, since summing the three pair bounds of any supporting clause of the grand bundle
  gives twice its total at most `9`.

Submodularity, XOS and subadditivity appear in expanded form. The XOS form asks, for each
bundle `S`, for nonnegative item weights bounded above by `v` on every bundle and exact on
`S`.

## References

* Liad Blumrosen and Noam Nisan, "Combinatorial Auctions", Chapter 11 of *Algorithmic Game
  Theory*, Cambridge University Press, 2007: Definitions 11.17 and 11.28, Exercise 11.6.
* Benny Lehmann, Daniel Lehmann and Noam Nisan, "Combinatorial auctions with decreasing
  marginal utilities", Games and Economic Behavior 55 (2006), 270–296; author version
  arXiv:cs/0202015v2, Examples 2–4.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

/-- Demand at natural item prices for a natural-valued valuation, as an integer statement
that `decide` can check on a small set of goods. -/
theorem mem_demand_natCast_iff {M : Type*} (n : Finset M → ℕ) (c : M → ℕ) (S : Finset M) :
    S ∈ demand (fun T => (n T : ℝ)) (fun j => (c j : ℝ)) ↔
      ∀ T, (n T : ℤ) - ∑ j ∈ T, (c j : ℤ) ≤ (n S : ℤ) - ∑ j ∈ S, (c j : ℤ) := by
  unfold demand
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun T => ?_
  rw [← Int.cast_le (R := ℝ)]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_sum]

/-! ### Uniform unit demand on two goods -/

/-- **Uniform unit demand on two goods.** Any nonempty bundle is worth one. -/
def unitDemandPair (S : Finset (Fin 2)) : ℝ := if S.Nonempty then 1 else 0

private theorem fin2_bundle_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  revert S
  decide

theorem unitDemandPair_empty : unitDemandPair ∅ = 0 := by simp [unitDemandPair]

theorem unitDemandPair_mono {S T : Finset (Fin 2)} (h : S ⊆ T) :
    unitDemandPair S ≤ unitDemandPair T := by
  unfold unitDemandPair
  by_cases hS : S.Nonempty
  · simp [hS, hS.mono h]
  · simp only [hS, ite_false]
    split <;> norm_num

/-- **Uniform unit demand on two goods is gross substitutes.** When nonnegative item prices
weakly increase, every previously demanded bundle has a new demanded bundle containing all
of its unchanged-price items. Neither demanded bundle has to be unique. -/
theorem unitDemandPair_isGrossSubstitutes : IsGrossSubstitutes unitDemandPair := by
  classical
  intro p q hp hpq S hS
  have hq : ∀ j, 0 ≤ q j := fun j => (hp j).trans (hpq j)
  set U := S.filter (fun j => p j = q j) with hUdef
  by_cases hU : U.Nonempty
  · refine ⟨U, ?_, fun j hj hpj => mem_filter.mpr ⟨hj, hpj⟩⟩
    have hSne : S.Nonempty := hU.mono (filter_subset _ _)
    have hS0 : 0 ≤ 1 - ∑ j ∈ S, p j := by
      have := hS ∅
      simpa [unitDemandPair, hSne] using this
    have hSk : ∀ k, ∑ j ∈ S, p j ≤ p k := fun k => by
      have := hS {k}
      simp [unitDemandPair, hSne] at this
      linarith
    have hUS : ∑ j ∈ U, q j ≤ ∑ j ∈ S, p j := by
      calc ∑ j ∈ U, q j = ∑ j ∈ U, p j :=
            sum_congr rfl fun j hj => ((mem_filter.mp hj).2).symm
        _ ≤ ∑ j ∈ S, p j :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => hp j
    intro T
    simp only [unitDemandPair, hU, ite_true]
    by_cases hT : T.Nonempty
    · obtain ⟨t, ht⟩ := hT
      have hqt : q t ≤ ∑ j ∈ T, q j := single_le_sum (fun j _ => hq j) ht
      simp only [show T.Nonempty from ⟨t, ht⟩, ite_true]
      linarith [hSk t, hpq t]
    · rw [not_nonempty_iff_eq_empty] at hT
      subst hT
      simp only [sum_empty]
      simp
      linarith
  · obtain ⟨T, hT⟩ := demand_nonempty unitDemandPair q
    exact ⟨T, hT, fun j hj hpj => (hU ⟨j, mem_filter.mpr ⟨hj, hpj⟩⟩).elim⟩

/-- **Uniform unit demand is not additive.** The pair is worth one, the singletons two in
total. -/
theorem unitDemandPair_not_additive :
    ¬ ∀ S : Finset (Fin 2), unitDemandPair S = ∑ j ∈ S, unitDemandPair {j} := by
  intro h
  have := h univ
  norm_num [unitDemandPair, Fin.sum_univ_two] at this

/-- **Tie at price zero.** Every nonempty bundle, the pair included, is demanded. -/
theorem mem_demand_unitDemandPair_zero (S : Finset (Fin 2)) :
    S ∈ demand unitDemandPair 0 ↔ S.Nonempty := by
  unfold demand unitDemandPair
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sum_const_zero, sub_zero]
  constructor
  · intro h
    by_contra hS
    have := h univ
    simp only [hS, ite_false, show (univ : Finset (Fin 2)).Nonempty from univ_nonempty,
      ite_true] at this
    norm_num at this
  · intro hS T
    simp only [hS, ite_true]
    split <;> norm_num

/-- **Breaking the tie.** Raising only the price of good `1` to any positive amount leaves
good `0` as the only demanded bundle. -/
theorem mem_demand_unitDemandPair_raise {t : ℝ} (ht : 0 < t) (S : Finset (Fin 2)) :
    S ∈ demand unitDemandPair ![0, t] ↔ S = {0} := by
  constructor
  · intro h
    have h0 := h {0}
    rcases fin2_bundle_cases S with rfl | rfl | rfl | rfl
    · norm_num [unitDemandPair] at h0
    · rfl
    · norm_num [unitDemandPair] at h0
      linarith
    · norm_num [unitDemandPair] at h0
      linarith
  · rintro rfl T
    rcases fin2_bundle_cases T with rfl | rfl | rfl | rfl <;>
      norm_num [unitDemandPair] <;> linarith

/-- Uniform unit demand satisfies the submodular inequality for every pair of bundles. -/
theorem unitDemandPair_submodular (S T : Finset (Fin 2)) :
    unitDemandPair (S ∪ T) + unitDemandPair (S ∩ T) ≤ unitDemandPair S + unitDemandPair T := by
  rcases fin2_bundle_cases S with rfl | rfl | rfl | rfl <;>
    rcases fin2_bundle_cases T with rfl | rfl | rfl | rfl <;>
    simp [unitDemandPair]

/-! ### Submodular but not gross substitutes -/

/-- Natural-number values of `submodularNotGS`. -/
def submodularNotGSNat (S : Finset (Fin 3)) : ℕ :=
  min 4 (∑ j ∈ S, (if j = 2 then 4 else 2))

/-- **A submodular valuation that is not gross substitutes.** Weights `2, 2, 4` capped at
`4`, from Lehmann, Lehmann and Nisan, Example 2. -/
def submodularNotGS (S : Finset (Fin 3)) : ℝ := submodularNotGSNat S

theorem submodularNotGS_empty : submodularNotGS ∅ = 0 := by
  simp [submodularNotGS, submodularNotGSNat]

theorem submodularNotGS_mono {S T : Finset (Fin 3)} (h : S ⊆ T) :
    submodularNotGS S ≤ submodularNotGS T := by
  have key : ∀ S T : Finset (Fin 3), S ⊆ T → submodularNotGSNat S ≤ submodularNotGSNat T := by
    decide
  unfold submodularNotGS
  exact_mod_cast key S T h

/-- `submodularNotGS` is submodular in the lattice form. -/
theorem submodularNotGS_submodular (S T : Finset (Fin 3)) :
    submodularNotGS (S ∪ T) + submodularNotGS (S ∩ T) ≤ submodularNotGS S + submodularNotGS T := by
  have key : ∀ S T : Finset (Fin 3), submodularNotGSNat (S ∪ T) + submodularNotGSNat (S ∩ T) ≤
      submodularNotGSNat S + submodularNotGSNat T := by
    decide
  unfold submodularNotGS
  exact_mod_cast key S T

/-- Old prices of the probe: `(0, 1, 2)`. -/
def submodularNotGSOldPrice : Fin 3 → ℕ := ![0, 1, 2]

/-- New prices of the probe: the price of good `0` rises to `2`. -/
def submodularNotGSNewPrice : Fin 3 → ℕ := ![2, 1, 2]

/-- At the old prices the unique demanded bundle is `{0, 1}`. -/
theorem mem_demand_submodularNotGS_old (S : Finset (Fin 3)) :
    S ∈ demand submodularNotGS (fun j => (submodularNotGSOldPrice j : ℝ)) ↔ S = {0, 1} := by
  rw [show submodularNotGS = fun T => (submodularNotGSNat T : ℝ) from rfl,
    mem_demand_natCast_iff]
  revert S
  decide

/-- At the new prices the unique demanded bundle is `{2}`. -/
theorem mem_demand_submodularNotGS_new (S : Finset (Fin 3)) :
    S ∈ demand submodularNotGS (fun j => (submodularNotGSNewPrice j : ℝ)) ↔ S = {2} := by
  rw [show submodularNotGS = fun T => (submodularNotGSNat T : ℝ) from rfl,
    mem_demand_natCast_iff]
  revert S
  decide

/-- **`submodularNotGS` is not gross substitutes.** Good `1` keeps its price but leaves the
only demanded bundle. -/
theorem submodularNotGS_not_isGrossSubstitutes : ¬ IsGrossSubstitutes submodularNotGS := by
  intro h
  obtain ⟨T, hT, hkeep⟩ := h (fun j => (submodularNotGSOldPrice j : ℝ))
    (fun j => (submodularNotGSNewPrice j : ℝ)) (fun j => Nat.cast_nonneg _)
    (fun j => by fin_cases j <;> norm_num [submodularNotGSOldPrice, submodularNotGSNewPrice])
    {0, 1} ((mem_demand_submodularNotGS_old _).mpr rfl)
  rw [mem_demand_submodularNotGS_new] at hT
  subst hT
  have := hkeep 1 (by decide) (by norm_num [submodularNotGSOldPrice, submodularNotGSNewPrice])
  exact absurd this (by decide)

/-! ### XOS but not submodular -/

/-- Values `0, 2, 2, 3` indexed by bundle size. -/
def xosNotSubmodularNat (k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | 1 => 2
  | 2 => 2
  | _ => 3

/-- **Cardinality valuation on three goods.** Bundles of size `0, 1, 2, 3` have values
`0, 2, 2, 3`, respectively (Lehmann, Lehmann and Nisan, Example 3). -/
def xosNotSubmodular (S : Finset (Fin 3)) : ℝ := xosNotSubmodularNat S.card

/-- The four clauses of `xosNotSubmodular`: weight two on one good (`c = 0, 1, 2`), or weight
one on every good (`c = 3`). -/
def xosNotSubmodularClause (c : Fin 4) (j : Fin 3) : ℕ :=
  if c = 3 then 1 else if j.val = c.val then 2 else 0

/-- The clause supporting a bundle: a weight-two clause on a member when the bundle has one or
two goods, and the all-ones clause otherwise. -/
def xosNotSubmodularSupport (S : Finset (Fin 3)) : Fin 4 :=
  if S.card = 1 ∨ S.card = 2 then (if 0 ∈ S then 0 else if 1 ∈ S then 1 else 2) else 3

theorem xosNotSubmodular_empty : xosNotSubmodular ∅ = 0 := by
  simp [xosNotSubmodular, xosNotSubmodularNat]

theorem xosNotSubmodular_mono {S T : Finset (Fin 3)} (h : S ⊆ T) :
    xosNotSubmodular S ≤ xosNotSubmodular T := by
  have key : ∀ S T : Finset (Fin 3), S ⊆ T →
      xosNotSubmodularNat S.card ≤ xosNotSubmodularNat T.card := by
    decide
  unfold xosNotSubmodular
  exact_mod_cast key S T h

/-- **Maximum of four additive clauses.** Each clause is bounded by `xosNotSubmodular` on
every bundle and some clause attains it. -/
theorem xosNotSubmodular_eq_max_clauses (S : Finset (Fin 3)) :
    (∀ c, ∑ j ∈ S, (xosNotSubmodularClause c j : ℝ) ≤ xosNotSubmodular S) ∧
      ∃ c, ∑ j ∈ S, (xosNotSubmodularClause c j : ℝ) = xosNotSubmodular S := by
  have hle : ∀ (c : Fin 4) (S : Finset (Fin 3)),
      ∑ j ∈ S, xosNotSubmodularClause c j ≤ xosNotSubmodularNat S.card := by
    decide
  have heq : ∀ S : Finset (Fin 3),
      ∑ j ∈ S, xosNotSubmodularClause (xosNotSubmodularSupport S) j =
        xosNotSubmodularNat S.card := by
    decide
  refine ⟨fun c => ?_, xosNotSubmodularSupport S, ?_⟩
  · unfold xosNotSubmodular
    exact_mod_cast hle c S
  · unfold xosNotSubmodular
    exact_mod_cast heq S

/-- **`xosNotSubmodular` is XOS.** Every bundle has a nonnegative supporting additive
valuation that is bounded by `xosNotSubmodular` everywhere. -/
theorem xosNotSubmodular_xos (S : Finset (Fin 3)) :
    ∃ w : Fin 3 → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ T : Finset (Fin 3), ∑ j ∈ T, w j ≤ xosNotSubmodular T) ∧
      ∑ j ∈ S, w j = xosNotSubmodular S := by
  refine ⟨fun j => xosNotSubmodularClause (xosNotSubmodularSupport S) j,
    fun j => Nat.cast_nonneg _, fun T => ?_, ?_⟩
  · exact (xosNotSubmodular_eq_max_clauses T).1 _
  · have heq : ∀ S : Finset (Fin 3),
        ∑ j ∈ S, xosNotSubmodularClause (xosNotSubmodularSupport S) j =
          xosNotSubmodularNat S.card := by
      decide
    unfold xosNotSubmodular
    beta_reduce
    exact_mod_cast heq S

/-- **`xosNotSubmodular` is not submodular (lattice form).** For `{0, 1}` and `{0, 2}` the
union and intersection are worth `3 + 2 = 5 > 2 + 2`. -/
theorem xosNotSubmodular_not_submodular :
    ¬ ∀ S T : Finset (Fin 3), xosNotSubmodular (S ∪ T) + xosNotSubmodular (S ∩ T) ≤
      xosNotSubmodular S + xosNotSubmodular T := by
  intro h
  have h' := h {0, 1} {0, 2}
  unfold xosNotSubmodular at h'
  have hn : xosNotSubmodularNat ({0, 1} ∪ {0, 2} : Finset (Fin 3)).card +
      xosNotSubmodularNat ({0, 1} ∩ {0, 2} : Finset (Fin 3)).card ≤
      xosNotSubmodularNat ({0, 1} : Finset (Fin 3)).card +
        xosNotSubmodularNat ({0, 2} : Finset (Fin 3)).card := by
    exact_mod_cast h'
  exact absurd hn (by decide)

/-- **Increasing marginal value.** Good `2` adds nothing to `{0}` but adds one to `{0, 1}`. -/
theorem xosNotSubmodular_marginal_increase :
    xosNotSubmodular (insert 2 {0}) - xosNotSubmodular {0} <
      xosNotSubmodular (insert 2 {0, 1}) - xosNotSubmodular {0, 1} := by
  have h1 : ((insert 2 {0} : Finset (Fin 3))).card = 2 := by decide
  have h2 : (({0} : Finset (Fin 3))).card = 1 := by decide
  have h3 : ((insert 2 {0, 1} : Finset (Fin 3))).card = 3 := by decide
  have h4 : (({0, 1} : Finset (Fin 3))).card = 2 := by decide
  simp only [xosNotSubmodular, h1, h2, h3, h4, xosNotSubmodularNat]
  norm_num

/-- `xosNotSubmodular` is subadditive. -/
theorem xosNotSubmodular_subadditive (S T : Finset (Fin 3)) :
    xosNotSubmodular (S ∪ T) ≤ xosNotSubmodular S + xosNotSubmodular T := by
  have key : ∀ S T : Finset (Fin 3), xosNotSubmodularNat (S ∪ T).card ≤
      xosNotSubmodularNat S.card + xosNotSubmodularNat T.card := by
    decide
  unfold xosNotSubmodular
  exact_mod_cast key S T

/-! ### Subadditive but not XOS -/

/-- Values `0, 2, 3, 5` indexed by bundle size. -/
def subadditiveNotXOSNat (k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | _ => 5

/-- **Cardinality valuation on three goods.** Bundles of size `0, 1, 2, 3` have values
`0, 2, 3, 5`, respectively (Lehmann, Lehmann and Nisan, Example 4). -/
def subadditiveNotXOS (S : Finset (Fin 3)) : ℝ := subadditiveNotXOSNat S.card

theorem subadditiveNotXOS_empty : subadditiveNotXOS ∅ = 0 := by
  simp [subadditiveNotXOS, subadditiveNotXOSNat]

theorem subadditiveNotXOS_mono {S T : Finset (Fin 3)} (h : S ⊆ T) :
    subadditiveNotXOS S ≤ subadditiveNotXOS T := by
  have key : ∀ S T : Finset (Fin 3), S ⊆ T →
      subadditiveNotXOSNat S.card ≤ subadditiveNotXOSNat T.card := by
    decide
  unfold subadditiveNotXOS
  exact_mod_cast key S T h

/-- `subadditiveNotXOS` is subadditive. -/
theorem subadditiveNotXOS_subadditive (S T : Finset (Fin 3)) :
    subadditiveNotXOS (S ∪ T) ≤ subadditiveNotXOS S + subadditiveNotXOS T := by
  have key : ∀ S T : Finset (Fin 3), subadditiveNotXOSNat (S ∪ T).card ≤
      subadditiveNotXOSNat S.card + subadditiveNotXOSNat T.card := by
    decide
  unfold subadditiveNotXOS
  exact_mod_cast key S T

/-- **The grand bundle has no supporting clause.** No nonnegative additive clause is bounded
above by this valuation on every bundle and attains it on all three goods together. -/
theorem subadditiveNotXOS_no_support_univ :
    ¬ ∃ w : Fin 3 → ℝ, (∀ j, 0 ≤ w j) ∧
      (∀ T : Finset (Fin 3), ∑ j ∈ T, w j ≤ subadditiveNotXOS T) ∧
        ∑ j, w j = subadditiveNotXOS univ := by
  rintro ⟨w, -, hle, heq⟩
  have h01 := hle {0, 1}
  have h02 := hle {0, 2}
  have h12 := hle {1, 2}
  have c01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have c02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have c12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have cu : (univ : Finset (Fin 3)).card = 3 := by decide
  simp only [subadditiveNotXOS, c01, c02, c12, cu, subadditiveNotXOSNat] at h01 h02 h12 heq
  rw [sum_pair (by decide)] at h01 h02 h12
  rw [Fin.sum_univ_three] at heq
  norm_num at h01 h02 h12 heq
  linarith

/-- **Failure of XOS.** Not every bundle has a nonnegative additive clause that is bounded
above by this valuation on every bundle and exact on that bundle. -/
theorem subadditiveNotXOS_not_xos :
    ¬ ∀ S : Finset (Fin 3), ∃ w : Fin 3 → ℝ, (∀ j, 0 ≤ w j) ∧
      (∀ T : Finset (Fin 3), ∑ j ∈ T, w j ≤ subadditiveNotXOS T) ∧
        ∑ j ∈ S, w j = subadditiveNotXOS S :=
  fun h => subadditiveNotXOS_no_support_univ (h univ)

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
