/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.MechanismDesign.UniformKPlusOnePrice

@[expose] public section

/-!
# Welfare and VCG payments of the uniform (k+1)-st price auction

The truthfulness, individual rationality and order-statistic description of the critical bids are
proved in `MathlibExt.GameTheory.MechanismDesign.UniformPrice`; this file states the two remaining
claims of the page.
-/

open Finset MathlibExt.GameTheory.MechanismDesign.UniformPrice

namespace WantedExt.GameTheory.UniformKPlusOnePriceWanted

/-- **The `k` highest bids maximize reported welfare.** With nonnegative bids, no set of at most
`k` bidders has a larger total bid than the winners.

Source: W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", J. Finance 16
(1961), 8–37, §IV, p. 24 and §V, p. 26 (the units go to the highest bids). -/
theorem_wanted wins_maximize_welfare {n : ℕ} (k : ℕ) (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j)
    (S : Finset (Fin n)) (hS : S.card ≤ k) :
    ∑ j ∈ S, b j ≤ ∑ j ∈ univ.filter (fun j => Wins k b j), b j

/-- **The critical bids are the VCG payments.** With nonnegative bids and `k > 0`, every bidder's
payment in the uniform `(k+1)`-st price auction equals its VCG (Clarke pivot) payment.

Source: N. Nisan, "Introduction to mechanism design (for computer scientists)", in Algorithmic
Game Theory, Cambridge University Press (2007), pp. 209–242, Section 9.3 "Mechanisms with Money",
p. 216 (background on VCG payments); the coincidence is the page's claim. -/
theorem_wanted price_eq_vcgPayment {n : ℕ} {k : ℕ} (hk : 0 < k) (b : Fin n → ℝ)
    (hb : ∀ j, 0 ≤ b j) (i : Fin n) :
    price k b i = vcgPayment k b i

end WantedExt.GameTheory.UniformKPlusOnePriceWanted
