/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.GameTheory.MechanismDesign.CombinatorialAuctionCapstone
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Walrasian price region of the capstone market

Solutions to the capstone price exercise for the market `value` of
`MathlibExtTest.GameTheory.MechanismDesign.CombinatorialAuctionCapstone`: bidder `0` values any
bundle containing `a = 0` at `5`, bidder `1` any bundle containing `b = 1` at `5`, and bidder
`2` the pair at `8`. The item prices supporting the welfare-maximizing allocation `optimum`,
which is `(a, b, ∅)`, are exactly the nonnegative `p` with `p a ≤ 5`, `p b ≤ 5` and
`p a + p b ≥ 8` (`isWalrasian_optimum_iff`). This set has no least element
(`not_exists_least_isWalrasian_optimum`), and the VCG charges `(3, 3)` of the two winners are
not in it (`not_isWalrasian_optimum_vcgPayment`): Clarke payments are externalities, not
supporting item prices.

## References

* L. Blumrosen and N. Nisan, "Combinatorial auctions", Chapter 11 of N. Nisan, T. Roughgarden,
  É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press,
  2007, Definitions 11.11 and 11.12.
* N. Nisan, "Introduction to mechanism design (for computer scientists)", Chapter 9 of the same
  volume, Definition 9.19.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.MechanismDesign.CombinatorialAuctionPriceRegion

open Finset
open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
open MathlibExtTest.GameTheory.MechanismDesign.CombinatorialAuctionCapstone

/-- Every bundle of the two goods. -/
private theorem bundles (S : Finset (Fin 2)) : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  revert S
  decide

/-- **The supporting prices of the optimum.** The item prices `p` make `(a, b, ∅)` a Walrasian
equilibrium of the capstone market exactly when they are nonnegative, each at most `5`, and
together at least `8`. -/
theorem isWalrasian_optimum_iff (p : Fin 2 → ℝ) :
    IsWalrasian value optimum.bundle p ↔ (∀ j, 0 ≤ p j) ∧ p 0 ≤ 5 ∧ p 1 ≤ 5 ∧ 8 ≤ p 0 + p 1 := by
  constructor
  · intro h
    have h0 := h.demand 0 ∅
    have h1 := h.demand 1 ∅
    have h2 := h.demand 2 {0, 1}
    simp [value, optimum] at h0 h1 h2
    exact ⟨h.price_nonneg, by linarith, by linarith, by linarith⟩
  · rintro ⟨hp, ha, hb, hab⟩
    have hp0 := hp 0
    have hp1 := hp 1
    refine ⟨optimum.disjoint, hp, fun i S => ?_, fun j hj => ?_⟩
    · rcases bundles S with rfl | rfl | rfl | rfl <;> fin_cases i <;>
        simp [value, optimum] <;> linarith
    · fin_cases j
      · exact absurd (by simp [optimum]) (hj 0)
      · exact absurd (by simp [optimum]) (hj 1)

/-- **No least supporting price vector.** No Walrasian price vector for `(a, b, ∅)` lies below
every other: it would lie below `(3, 5)` and `(5, 3)`, so its total would be at most `6 < 8`. -/
theorem not_exists_least_isWalrasian_optimum :
    ¬ ∃ q : Fin 2 → ℝ, IsWalrasian value optimum.bundle q ∧
      ∀ p, IsWalrasian value optimum.bundle p → q ≤ p := by
  rintro ⟨q, hq, hle⟩
  have h35 := hle ![3, 5] ((isWalrasian_optimum_iff _).2 ⟨fun j => by fin_cases j <;> norm_num,
    by norm_num, by norm_num, by norm_num⟩)
  have h53 := hle ![5, 3] ((isWalrasian_optimum_iff _).2 ⟨fun j => by fin_cases j <;> norm_num,
    by norm_num, by norm_num, by norm_num⟩)
  have ha := h35 0
  have hb := h53 1
  have hsum := ((isWalrasian_optimum_iff q).1 hq).2.2.2
  simp at ha hb
  linarith

/-- **The VCG charges are not supporting prices.** Pricing each good at the Clarke payment of
its winner, `(3, 3)`, leaves the pair bidder a surplus of `2`, so `(a, b, ∅)` does not clear. -/
theorem not_isWalrasian_optimum_vcgPayment :
    ¬ IsWalrasian value optimum.bundle fun j => vcgPayment value (Fin.castSucc j) := by
  intro h
  have hsum := ((isWalrasian_optimum_iff _).1 h).2.2.2
  obtain ⟨p0, p1, -⟩ := vcgPayments
  have e0 : vcgPayment value (Fin.castSucc (0 : Fin 2)) = 3 := p0
  have e1 : vcgPayment value (Fin.castSucc (1 : Fin 2)) = 3 := p1
  simp only [e0, e1] at hsum
  norm_num at hsum

end MathlibExtTest.GameTheory.MechanismDesign.CombinatorialAuctionPriceRegion
