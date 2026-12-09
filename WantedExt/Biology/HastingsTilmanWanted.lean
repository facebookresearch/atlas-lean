/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Hastings–Tilman competition–colonization metacommunity model
-/

@[expose] public section

namespace WantedExt.Biology.HastingsTilmanWanted

open scoped BigOperators

abbrev Occupancy (n : ℕ) :=
  {p : Fin n → ℝ // (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ ∑ i, p i ≤ 1}

/-- The **Hastings–Tilman competition–colonization metacommunity model** with `n ≥ 1`
species, positive colonization rates `c` and positive local extinction rates `m`, is the
vector field on `Δ = {p ∈ [0, 1]^n | ∑ i, p i ≤ 1}` defined by
`F(p)_i = c_i p_i (1 - ∑_{j ≤ i} p_j) - m_i p_i - (∑_{j < i} c_j p_j) p_i`.
Its values lie in the ambient real vector space. Species are indexed by `Fin n`, from
strongest (`0`) to weakest (`n - 1`), so Lean index `i` represents the page's species `i + 1`.
The first sum includes `i`, the displacement sum excludes it, and empty sums are zero.
The competitive ranking places no numerical ordering on the colonization rates.

A. Hastings, "Disturbance, coexistence, history, and competition for space", Sec. 2,
https://doi.org/10.1016/0040-5809(80)90059-3; D. Tilman, "Competition and Biodiversity in
Spatially Structured Habitats", Eq. (6), https://doi.org/10.2307/1939377. -/
def_wanted hastingsTilman (n : ℕ) (hn : 1 ≤ n) (c m : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (hm : ∀ i, 0 < m i) :
    {F : Occupancy n → (Fin n → ℝ) //
      ∀ (p : Occupancy n) (i : Fin n),
        F p i = c i * p.val i * (1 - ∑ j ∈ Finset.Iic i, p.val j) - m i * p.val i -
          (∑ j ∈ Finset.Iio i, c j * p.val j) * p.val i}

end WantedExt.Biology.HastingsTilmanWanted
