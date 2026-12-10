/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.LeafDepthMetaconcept
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.Monotone.Defs

/-! # The star minimizes increasing leaf depth metaconcepts -/

@[expose] public section

namespace WantedExt.Biology.StarTreeLeafDepthMetaconceptWanted

open WantedExt.Biology.LeafDepthMetaconceptWanted
open scoped NNReal

/-- Star vertices: the root `none` and `n` leaves, or only the root when `n = 1`. -/
abbrev StarVertex (n : ℕ) :=
  Option (Fin (if n = 1 then 0 else n))

/-- The rooted star, with an edge from `none` to every other vertex. -/
def starTree (n : ℕ) : Digraph (StarVertex n) where
  Adj u v := u = none ∧ v ≠ none

instance (n : ℕ) : DecidableRel (starTree n).Adj :=
  fun u v => inferInstanceAs (Decidable (u = none ∧ v ≠ none))

/-- For every `n ≥ 1`, the star minimizes the first-order leaf depth metaconcept
among finite rooted trees with `n` leaves and no vertex having exactly one child.
Its value is `n * f 1` when `n ≥ 2` and `f 0` when `n = 1`. If `f` is strictly
increasing on `[1, ∞)`, equality holds exactly for trees root-preservingly
isomorphic to the star, expressing uniqueness of the minimizing tree shape.

Depth counts edges. Monotonicity is required only on `[1, ∞)` in `ℝ≥0`;
values of `f` may be negative, and no condition relating `f 0` to `f 1` is imposed.
The one-leaf star consists of the root alone.

Source: M. Fischer, T. N. Hamann and K. Wicke, "Metaconcepts of rooted tree balance", Bulletin of
Mathematical Biology 87(9) (2025), 134, Proposition 3.32 (p. 42), stated there for `f` (strictly)
increasing on `[1, ∞)` when `n ≥ 2` (Section 2.1, p. 8), and Proposition 3.33(3) (p. 43), which
prints the minimum value `n * f 1` for every `n`; at `n = 1` the one-vertex tree gives `f 0`.
doi:10.1007/s11538-025-01509-y. -/
public theorem_wanted starTree_minimizes_leafDepthMetaconcept (n : ℕ)
    (hn : 1 ≤ n) (f : ℝ≥0 → ℝ) (hf : MonotoneOn f (Set.Ici (1 : ℝ≥0))) :
    (starTree n).IsRootedTree none ∧
    (∀ v, (Finset.univ.filter ((starTree n).Adj v)).card ≠ 1) ∧
    (starTree n).leaves.card = n ∧
    (n = 1 → leafDepthMetaconcept (starTree n) none f = f 0) ∧
    (2 ≤ n → leafDepthMetaconcept (starTree n) none f = (n : ℝ) * f 1) ∧
    (∀ {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r : V)
      (hrooted : G.IsRootedTree r)
      (hbranch : ∀ v, (Finset.univ.filter (G.Adj v)).card ≠ 1)
      (hleaves : G.leaves.card = n),
      leafDepthMetaconcept (starTree n) none f ≤ leafDepthMetaconcept G r f ∧
      (StrictMonoOn f (Set.Ici (1 : ℝ≥0)) →
        (leafDepthMetaconcept G r f = leafDepthMetaconcept (starTree n) none f ↔
          ∃ e : V ≃ StarVertex n, e r = none ∧
            ∀ u v, G.Adj u v ↔ (starTree n).Adj (e u) (e v))))

end WantedExt.Biology.StarTreeLeafDepthMetaconceptWanted
