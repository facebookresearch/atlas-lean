/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionSeparations
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A market with no Walrasian equilibrium

Two goods and two bidders: a unit-demand bidder worth `2` for any nonempty bundle and a
single-minded bidder worth `3` for the pair only. Both valuations are normalized and monotone,
and integer valued. The best integral allocation is worth `3`, but the configuration LP has
a feasible fractional point worth `7 / 2`: half of each singleton for the first bidder and
half of the pair for the second. There is no Walrasian equilibrium, proved here directly from
the demand, disjointness and market-clearing conditions. The pair-only bidder is not gross
substitutes.

The example is one market; it does not say that every market with a valuation outside gross
substitutes lacks an equilibrium.

## References

* Liad Blumrosen and Noam Nisan, "Combinatorial Auctions", Chapter 11 of *Algorithmic Game
  Theory*, Cambridge University Press, 2007: Example 11.14 and Definition 11.12.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

/-- Natural-number values of `noWalrasianValue`: bidder `0` is unit demand with value `2`,
bidder `1` wants the pair only, at value `3`. -/
def noWalrasianValueNat (i : Fin 2) (S : Finset (Fin 2)) : ℕ :=
  if i = 0 then (if S.Nonempty then 2 else 0) else (if S = univ then 3 else 0)

/-- **The valuation profile of Example 11.14.** -/
def noWalrasianValue (i : Fin 2) (S : Finset (Fin 2)) : ℝ := noWalrasianValueNat i S

private theorem empty_ne_univ_fin2 : (∅ : Finset (Fin 2)) ≠ univ := by decide

theorem noWalrasianValue_empty (i : Fin 2) : noWalrasianValue i ∅ = 0 := by
  fin_cases i <;> simp [noWalrasianValue, noWalrasianValueNat, empty_ne_univ_fin2]

theorem noWalrasianValue_mono (i : Fin 2) {S T : Finset (Fin 2)} (h : S ⊆ T) :
    noWalrasianValue i S ≤ noWalrasianValue i T := by
  have key : ∀ (i : Fin 2) (S T : Finset (Fin 2)), S ⊆ T →
      noWalrasianValueNat i S ≤ noWalrasianValueNat i T := by
    decide
  unfold noWalrasianValue
  exact_mod_cast key i S T h

/-- **Integral welfare is at most three.** -/
theorem noWalrasianValue_integral_le (A : Fin 2 → Finset (Fin 2))
    (hA : Set.univ.PairwiseDisjoint A) : ∑ i, noWalrasianValue i (A i) ≤ 3 := by
  have hd : Disjoint (A 0) (A 1) := hA (Set.mem_univ 0) (Set.mem_univ 1) (by decide)
  have key : ∀ S T : Finset (Fin 2), Disjoint S T →
      noWalrasianValueNat 0 S + noWalrasianValueNat 1 T ≤ 3 := by
    decide
  rw [Fin.sum_univ_two]
  unfold noWalrasianValue
  exact_mod_cast key _ _ hd

/-- **Integral optimum.** Giving the pair to the second bidder attains three. -/
theorem noWalrasianValue_integral_opt :
    Set.univ.PairwiseDisjoint (![∅, univ] : Fin 2 → Finset (Fin 2)) ∧
      ∑ i, noWalrasianValue i ((![∅, univ] : Fin 2 → Finset (Fin 2)) i) = 3 := by
  refine ⟨?_, ?_⟩
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun]
  · rw [Fin.sum_univ_two]
    norm_num [noWalrasianValue, noWalrasianValueNat]

/-- Twice the fractional point: the first bidder's singletons and the second bidder's pair. -/
def noWalrasianHalfNat (i : Fin 2) (S : Finset (Fin 2)) : ℕ :=
  if (i = 0 ∧ S.card = 1) ∨ (i = 1 ∧ S = univ) then 1 else 0

/-- **The fractional point.** Weight one half on each singleton for the unit-demand bidder and
one half on the pair for the pair-only bidder. -/
noncomputable def noWalrasianFractional (i : Fin 2) (S : Finset (Fin 2)) : ℝ :=
  (noWalrasianHalfNat i S : ℝ) / 2

theorem noWalrasianFractional_feasible :
    noWalrasianFractional ∈ (configurationLP noWalrasianValue).primalFeasible := by
  have hbidder : ∀ i : Fin 2, ∑ S, noWalrasianHalfNat i S ≤ 2 := by decide
  have hitem : ∀ j : Fin 2,
      ∑ i, ∑ S ∈ univ.filter (j ∈ ·), noWalrasianHalfNat i S ≤ 2 := by decide
  rw [mem_primalFeasible_iff]
  refine ⟨fun i S => by unfold noWalrasianFractional; positivity, fun i => ?_, fun j => ?_⟩
  · unfold noWalrasianFractional
    rw [← Finset.sum_div, div_le_one two_pos]
    exact_mod_cast hbidder i
  · unfold noWalrasianFractional
    simp_rw [← Finset.sum_div]
    rw [div_le_one two_pos]
    exact_mod_cast hitem j

/-- **The fractional point is worth seven halves.** -/
theorem noWalrasianFractional_objective :
    (configurationLP noWalrasianValue).primalObjective noWalrasianFractional = 7 / 2 := by
  have key : ∑ i : Fin 2, ∑ S, noWalrasianHalfNat i S * noWalrasianValueNat i S = 7 := by
    decide
  rw [primalObjective_eq_welfare]
  unfold VCG.welfare noWalrasianFractional noWalrasianValue
  have h : ∑ i : Fin 2, ∑ S, (noWalrasianHalfNat i S : ℝ) / 2 * noWalrasianValueNat i S =
      ((∑ i : Fin 2, ∑ S, noWalrasianHalfNat i S * noWalrasianValueNat i S : ℕ) : ℝ) / 2 := by
    push_cast
    simp_rw [div_mul_eq_mul_div, Finset.sum_div]
  rw [h, key]
  norm_num

/-- **Integrality gap.** The fractional point beats every integral allocation. -/
theorem noWalrasianValue_integral_lt_fractional (A : Fin 2 → Finset (Fin 2))
    (hA : Set.univ.PairwiseDisjoint A) :
    ∑ i, noWalrasianValue i (A i) <
      (configurationLP noWalrasianValue).primalObjective noWalrasianFractional := by
  rw [noWalrasianFractional_objective]
  linarith [noWalrasianValue_integral_le A hA]

/-- **No Walrasian equilibrium.** If the pair-only bidder holds the pair, the unit-demand
bidder holds nothing and each price is at least two, so the pair costs more than three.
Otherwise the pair-only bidder gets nothing of value, so each good outside the unit-demand
bidder's bundle is free while the pair costs at least three; the unit-demand bidder's
preference over singletons then forces every price to zero. -/
theorem noWalrasianValue_not_isWalrasian (A : Fin 2 → Finset (Fin 2)) (p : Fin 2 → ℝ) :
    ¬ IsWalrasian noWalrasianValue A p := by
  intro h
  have hp := h.price_nonneg
  have hd : Disjoint (A 0) (A 1) := h.disjoint (Set.mem_univ 0) (Set.mem_univ 1) (by decide)
  have e0 := h.demand 0 {0}
  have e1 := h.demand 0 {1}
  have f0 := h.demand 1 ∅
  have fu := h.demand 1 univ
  have hpair : ∀ q : Fin 2 → ℝ, ∑ j ∈ ({0, 1} : Finset (Fin 2)), q j = q 0 + q 1 :=
    fun q => sum_pair (by decide)
  by_cases hA1 : A 1 = univ
  · have hA0 : A 0 = ∅ := by
      rw [hA1] at hd
      exact eq_empty_of_forall_notMem fun x hx => disjoint_left.mp hd hx (mem_univ x)
    rw [hA0] at e0 e1
    rw [hA1] at f0
    simp [noWalrasianValue, noWalrasianValueNat, Fin.sum_univ_two, empty_ne_univ_fin2] at e0 e1 f0
    linarith
  · have hv1 : noWalrasianValue 1 (A 1) = 0 := by
      simp [noWalrasianValue, noWalrasianValueNat, hA1]
    have hs1 : ∑ j ∈ A 1, p j ≤ 0 := by
      rw [hv1] at f0
      simp [noWalrasianValue, noWalrasianValueNat, empty_ne_univ_fin2] at f0
      linarith
    have hP : 3 ≤ p 0 + p 1 := by
      rw [hv1] at fu
      simp [noWalrasianValue, noWalrasianValueNat, Fin.sum_univ_two] at fu
      linarith [sum_nonneg (fun j (_ : j ∈ A 1) => hp j)]
    have hzero : ∀ j, j ∉ A 0 → p j = 0 := by
      intro j hj
      by_cases hj1 : j ∈ A 1
      · exact le_antisymm ((single_le_sum (fun k _ => hp k) hj1).trans hs1) (hp j)
      · exact h.unallocated_price_eq_zero j (fun i => by fin_cases i <;> assumption)
    rcases fin2_bundle_cases (A 0) with h0 | h0 | h0 | h0
    · linarith [hzero 0 (by simp [h0]), hzero 1 (by simp [h0])]
    · rw [h0] at e1
      simp [noWalrasianValue, noWalrasianValueNat] at e1
      linarith [hzero 1 (by simp [h0])]
    · rw [h0] at e0
      simp [noWalrasianValue, noWalrasianValueNat] at e0
      linarith [hzero 0 (by simp [h0])]
    · rw [h0] at e0 e1
      simp [noWalrasianValue, noWalrasianValueNat, hpair] at e0 e1
      linarith

/-- Old prices for the pair-only probe: both goods at one. -/
def noWalrasianOldPrice : Fin 2 → ℕ := ![1, 1]

/-- New prices for the pair-only probe: only good `1` rises, to three. -/
def noWalrasianNewPrice : Fin 2 → ℕ := ![1, 3]

/-- **The pair-only bidder is not gross substitutes.** At prices `(1, 1)` the pair is the only
demand; after the price of good `1` rises to `3` only the empty bundle is demanded, so good
`0` is dropped at an unchanged price. -/
theorem noWalrasianValue_pairBidder_not_isGrossSubstitutes :
    ¬ IsGrossSubstitutes (noWalrasianValue 1) := by
  have hv : noWalrasianValue 1 = fun T => (noWalrasianValueNat 1 T : ℝ) := rfl
  have hold : ∀ S, S ∈ demand (noWalrasianValue 1) (fun j => (noWalrasianOldPrice j : ℝ)) ↔
      S = univ := by
    rw [hv]
    intro S
    rw [mem_demand_natCast_iff]
    revert S
    decide
  have hnew : ∀ S, S ∈ demand (noWalrasianValue 1) (fun j => (noWalrasianNewPrice j : ℝ)) ↔
      S = ∅ := by
    rw [hv]
    intro S
    rw [mem_demand_natCast_iff]
    revert S
    decide
  intro h
  obtain ⟨T, hT, hkeep⟩ := h (fun j => (noWalrasianOldPrice j : ℝ))
    (fun j => (noWalrasianNewPrice j : ℝ)) (fun j => Nat.cast_nonneg _)
    (fun j => by fin_cases j <;> norm_num [noWalrasianOldPrice, noWalrasianNewPrice])
    univ ((hold _).mpr rfl)
  rw [hnew] at hT
  subst hT
  exact notMem_empty 0 (hkeep 0 (mem_univ 0) (by norm_num [noWalrasianOldPrice,
    noWalrasianNewPrice]))

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
