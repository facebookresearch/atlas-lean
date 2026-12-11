/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.OptimalHarvestingSeeding
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Order.LocalExtr

/-!
# The stochastic harvesting and seeding value equation with two bounded rates

The supremum ranges over admissible harvesting and seeding controls and their uniquely
specified nonnegative states. The diffusion is tested on the open orthant; continuity of the
value extends to the closed orthant. Neither box truncation nor convergence of a discretization
is part of this statement.

Sources: A. Hening and K. Tran, *Harvesting and seeding of stochastic populations: analysis
and numerical approximation*, [§2.2 and Appendix A](https://arxiv.org/abs/1911.00734).
-/

@[expose] public section

namespace OptimalHarvestingSeeding

open MeasureTheory Set
open scoped NNReal

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]

local notation "VEC" => (Fin d → ℝ)
local notation "PROC" => (ℝ≥0 → Ω → VEC)

/-- With at least one species, a probability measure and a complete right-continuous filtration,
assume the standing Brownian, diffusion and price assumptions, including absorption of each
extinct coordinate in the absence of seeding. Given a positive discount and componentwise
nonnegative finite harvest and seeding caps, attainable profits are nonempty and bounded above
at every nonnegative initial state. Their supremum `V` is continuous on the closed orthant.
At a strictly positive `x`, a `C²` test agreeing with `V` and touching it from below has
`hjbResidual ≤ 0`; touching from above gives `hjbResidual ≥ 0`. These are interior tests, not
boundary conditions. The control box is `[-μ, lam]` for `q = C - R`, as in (2.16)–(2.18).

Sources: Hening and Tran, [Theorem 2.6 and Proposition A.2](https://arxiv.org/abs/1911.00734).
Equations (2.19) and (2.21) print the caps in the opposite order to (2.18). -/
theorem_wanted boundedRateValueViscosity [NeZero d] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous] (W : PROC)
    (b : VEC → VEC) (σ : VEC → Fin d → VEC) (f g : VEC → VEC) (δ : ℝ) (μ lam : VEC)
    (hmodel : PopulationAssumptions P F W b σ f g) (hδ : 0 < δ) (hμ : 0 ≤ μ) (hl : 0 ≤ lam) :
    let A := attainableProfits P F W b σ f g δ (some μ) (some lam) none
    let V := fun x => sSup (A x)
    let S := {x : VEC | ∀ i, 0 < x i}
    (∀ x : VEC, 0 ≤ x → (A x).Nonempty ∧ BddAbove (A x)) ∧ ContinuousOn V (Ici 0) ∧
      ∀ x ∈ S, ∀ φ : VEC → ℝ, ContDiffOn ℝ 2 φ S → φ x = V x →
        (IsLocalMinOn (V - φ) S x → hjbResidual b σ δ μ lam f g φ x ≤ 0) ∧
        (IsLocalMaxOn (V - φ) S x → 0 ≤ hjbResidual b σ δ μ lam f g φ x)

end OptimalHarvestingSeeding
