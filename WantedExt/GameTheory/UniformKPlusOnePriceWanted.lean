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

Source: N. Nisan, "Introduction to mechanism design (for computer scientists)", in Algorithmic
Game Theory, Cambridge University Press (2007), Section 9.4 (awarding the units to the `k` highest
bids maximizes social welfare). -/
theorem_wanted wins_maximize_welfare {n : ℕ} (k : ℕ) (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j)
    (S : Finset (Fin n)) (hS : S.card ≤ k) :
    ∑ j ∈ S, b j ≤ ∑ j ∈ univ.filter (fun j => Wins k b j), b j

/-- **The critical bids are the VCG payments.** With nonnegative bids and `k > 0`, every bidder's
payment in the uniform `(k+1)`-st price auction equals its VCG (Clarke pivot) payment.

Source: N. Nisan, "Introduction to mechanism design (for computer scientists)", in Algorithmic
Game Theory, Cambridge University Press (2007), Sections 9.3.3–9.4 (the uniform price is the VCG
payment of the `k`-unit auction). -/
theorem_wanted price_eq_vcgPayment {n : ℕ} {k : ℕ} (hk : 0 < k) (b : Fin n → ℝ)
    (hb : ∀ j, 0 ≤ b j) (i : Fin n) :
    price k b i = vcgPayment k b i

end WantedExt.GameTheory.UniformKPlusOnePriceWanted
