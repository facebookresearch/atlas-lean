/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Networking.RateAllocation
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

namespace NetworkModel

open Cslib.Algorithms.Networking
open scoped Matrix

/-- **Geometry of the feasible rate allocations.** For a rate network `N` (finitely many
sources and links, strictly positive capacities, nonnegative real routing coefficients), the
feasible set `N.feasible` is convex and is an intersection of finitely many closed linear
half-spaces. If every source's route is nonempty, it is bounded and is the convex hull of
finitely many allocations. It contains an allocation with every source rate strictly
positive. A source with empty route can be assigned any nonnegative rate in any feasible
allocation without changing the link loads `N.routing *ᵥ x`. The finite index sets may be
empty.

Source: J.-Y. Le Boudec, *Rate adaptation, congestion control and fairness: a tutorial*,
EPFL, version of 1 November 2021, §1.2.1, paragraph “Network model”, for the model; the
statements here are consequences of that model, not results stated in that paragraph. -/
theorem_wanted feasible_geometry {L S : ℕ} (N : RateNetwork L S) :
    Convex ℝ N.feasible ∧
    (∃ (m : ℕ) (f : Fin m → (Fin S → ℝ) →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
      N.feasible = ⋂ i, {x | f i x ≤ b i}) ∧
    ((∀ s, (N.route s).Nonempty) →
      Bornology.IsBounded N.feasible ∧
        ∃ V : Finset (Fin S → ℝ), N.feasible = convexHull ℝ (V : Set (Fin S → ℝ))) ∧
    (∃ x ∈ N.feasible, ∀ s, 0 < x s) ∧
    (∀ s, N.route s = ∅ → ∀ x ∈ N.feasible, ∀ r : ℝ, 0 ≤ r →
      Function.update x s r ∈ N.feasible ∧
        N.routing *ᵥ Function.update x s r = N.routing *ᵥ x)

end NetworkModel
