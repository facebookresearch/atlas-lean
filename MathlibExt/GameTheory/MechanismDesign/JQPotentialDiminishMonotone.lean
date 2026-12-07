/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQPotential
import MathlibExt.GameTheory.MechanismDesign.JQPotentialDiminish
import Mathlib.Tactic.Linarith

/-! # Subtracting from the pricing potential across prices

Algorithm 3 (DIMINISH) of Jin, Lu, Qi, Tang and Xiao, *Tight approximation ratio of anonymous
pricing* (arXiv:1811.00763v1), defines a new CDF `F̄` by `Ψ(p, F̄) = Ψ(p, F) - ∆` for every price
`p ∈ (0, ū]` (lines 4 and 8; Eq. (3) of §5.5, an equality of potentials), where
`Ψ(p, F) = pricingPotential F p`. Rearranging it at one price, as in the proof of Lemma 33
(Appendix H), gives the new value `p F(p) / (p e^{-∆} + (p - 1) F(p) (1 - e^{-∆}))`, whose
potential and range are `pricingPotential_sub_of_le` and `mem_Icc_of_le_pricingPotential`. This
file adds two facts:

* `monotoneOn_of_antitoneOn_pricingPotential`: on a set of positive prices where `0 < F ≤ 1`, the
  potential of `F` is antitone and one fixed `∆` satisfies `∆ ≤ Ψ(p, F)`, the new values are
  nondecreasing in the price;
* `eq_one_of_eq_pricingPotential`: subtracting exactly the whole potential at a price gives the
  value `1`.

DIMINISH subtracts a nonnegative assigned amount. The monotonicity statement allows any fixed
`∆ ≤ Ψ(p, F)`, including `∆ < 0`, where the potential grows; it compares new values at two prices
and does not claim that a new value is at least the old one, which `mem_Icc_of_le_pricingPotential`
proves only for `∆ ≥ 0`.

Both are statements about values at prices. They do not show that the new values form a CDF:
left-continuity, limits at `0` and `∞`, regularity and the existence of a probability law are not
addressed.
-/

@[expose] public section

open Real Set

namespace MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

variable {F F' : ℝ → ℝ} {p D : ℝ}

/-- **The new values are nondecreasing across prices.** Let `S` be a set of positive prices with
`0 < F(p) ≤ 1` on `S`, let the potential `p ↦ Ψ(p, F)` be antitone on `S`, let `∆` be one number
with `∆ ≤ Ψ(p, F)` for every `p ∈ S`, and let
`F'(p) = p F(p) / (p e^{-∆} + (p - 1) F(p) (1 - e^{-∆}))` on `S`. Then `F'` is monotone on `S`.

In the normalized setting of Jin, Lu, Qi, Tang and Xiao, Lemma 5 describes a potential that is
constant on `(0, v_i]` and strictly decreasing on `[v_i, u_i]`. Here antitonicity on `S` is a
hypothesis. Algorithm 3 assigns a nonnegative decrement to the buyer; here `∆` may be negative.
The new values can then lie below the old ones while remaining nondecreasing across prices.
This is an order statement about values, not the construction of a CDF.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Algorithm 3 (lines 4 and 8) and Eq. (3)
(§5.5), rearranged as in the proof of Lemma 33 (Appendix H), with Lemma 5 (§3.3). -/
theorem monotoneOn_of_antitoneOn_pricingPotential {S : Set ℝ} (hS : S ⊆ Ioi 0)
    (hF0 : ∀ p ∈ S, 0 < F p) (hF1 : ∀ p ∈ S, F p ≤ 1)
    (hanti : AntitoneOn (pricingPotential F) S)
    (hD : ∀ p ∈ S, D ≤ pricingPotential F p)
    (hF' : ∀ p ∈ S,
      F' p = p * F p / (p * Real.exp (-D) + (p - 1) * F p * (1 - Real.exp (-D)))) :
    MonotoneOn F' S := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hS hx
  have hX1 : 1 ≤ Real.exp (pricingPotential F y - D) := Real.one_le_exp (by linarith [hD y hy])
  have hXX : Real.exp (pricingPotential F y - D) ≤ Real.exp (pricingPotential F x - D) :=
    Real.exp_le_exp.2 (by linarith [hanti hx hy hxy])
  rw [eq_div_exp_pricingPotential_sub hx0 (hF0 x hx) (hF1 x hx) (hD x hx) (hF' x hx),
    eq_div_exp_pricingPotential_sub (hS hy) (hF0 y hy) (hF1 y hy) (hD y hy) (hF' y hy),
    div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Subtracting the whole potential gives the value `1`.** Let `p > 0`, `0 < F(p) ≤ 1`,
`∆ = Ψ(p, F)` and `F'(p) = p F(p) / (p e^{-∆} + (p - 1) F(p) (1 - e^{-∆}))`. Then `F'(p) = 1`.

For a buyer without an atom at `ū`, Algorithm 3 assigns `∆_i = Ψ(ū, {F_i})`. The result here
identifies the updated value at one price. It does not say that this price is a support endpoint.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Algorithm 3 (lines 3 and 4) and Eq. (3)
(§5.5), rearranged as in the proof of Lemma 33 (Appendix H). -/
theorem eq_one_of_eq_pricingPotential (hp : 0 < p) (hF0 : 0 < F p) (hF1 : F p ≤ 1)
    (hD : D = pricingPotential F p)
    (hF' : F' p = p * F p / (p * Real.exp (-D) + (p - 1) * F p * (1 - Real.exp (-D)))) :
    F' p = 1 := by
  rw [eq_div_exp_pricingPotential_sub hp hF0 hF1 hD.le hF', hD, sub_self, Real.exp_zero,
    add_sub_cancel_left]
  exact div_self hp.ne'

end MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
