/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.ReadabilityBoundsTendstoCardBipOverlapLabelingLtOfFinite
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Short Boolean overlap labelings are rare

The finite-alphabet theorem gives an eventual counting bound for every positive tolerance
over the two-letter alphabet `Bool`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 4.1 (constant-size alphabet; proof in
Section 4.1).
-/

open Filter Topology

namespace MathlibExtTest.Combinatorics.Digraph.ReadabilityBoundsTendstoCardBipOverlapLabelingLtOfFinite
open MathlibExt.Combinatorics.Digraph.OverlapReadability
example :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        (Nat.card {G : Fin n → Fin n → Prop //
          ∃ (ℓs ℓp : Fin n → List Bool) (r : ℕ),
            (r : ℝ) < c * n ∧ IsBipOverlapLabeling G ℓs ℓp r} : ℝ) < ε * 2 ^ (n ^ 2) := by
  obtain ⟨c, hc, hlim⟩ := tendsto_card_bipOverlapLabeling_lt_of_finite Bool
  refine ⟨c, hc, fun ε hε => ?_⟩
  filter_upwards [(tendsto_order.mp hlim).2 ε hε] with n hn
  exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (n ^ 2))).mp hn
end MathlibExtTest.Combinatorics.Digraph.ReadabilityBoundsTendstoCardBipOverlapLabelingLtOfFinite
