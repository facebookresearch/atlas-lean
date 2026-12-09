/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.MultichannelPartnerStrategies

/-! # Partner strategies in linked multichannel donation games

A linked reactive partner that forgives one game after its co-player defected in two games,
stated over the model of `Domains.Biology.Ecology.MultichannelGameDistribution` and the partner
notions of `Domains.Biology.Ecology.MultichannelPartnerStrategies`, which prove the partner
characterizations themselves.
-/

@[expose] public section

namespace WantedExt.Biology.PartnerStrategiesWanted

open Domains.Biology.Ecology.MultichannelGameDistribution
open Domains.Biology.Ecology.MultichannelPartnerStrategies

/-- **A linked partner forgiving one game after defections in two.** In `m ≥ 2` donation games
with `0 < c k < b k`, some linked reactive strategy `p` is a partner for every first move and,
after some profile `a` in which the co-player defected in two distinct games `i` and `j`,
cooperates in game `i` with probability above `1 - c i / b i`, the bound that every unlinked
partner obeys in game `i`, and in game `j` with probability below `1 - c j / b j`.

Source: K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, "Evolving cooperation in multichannel
games", Nature Communications 11 (2020), 3885, https://doi.org/10.1038/s41467-020-17730-3,
Results, "Characterization of partners, semi-partners, and defectors", after Eqs. (4)–(5). The
source does not prove this statement; it says informally, for two games, that players can afford
to be more forgiving in one game by being more restrictive in the other. -/
public theorem_wanted linked_partner_forgiving_after_two_defections (m : ℕ) (hm : 2 ≤ m)
    (b c : Fin m → ℝ) (hbc : ∀ k, 0 < c k ∧ c k < b k) :
    ∃ (p : Fin m → (Fin m → Bool) → ℝ) (hp : ∀ k a, p k a ∈ Set.Icc (0 : ℝ) 1)
      (a : Fin m → Bool) (i j : Fin m),
      (∀ (p₀ : Fin m → ℝ) (hp₀ : ∀ k, p₀ k ∈ Set.Icc (0 : ℝ) 1),
        IsPartner b c (reactive p p₀ hp hp₀)) ∧
      i ≠ j ∧ a i = false ∧ a j = false ∧
      1 - c i / b i < p i a ∧ p j a < 1 - c j / b j

end WantedExt.Biology.PartnerStrategiesWanted
