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
# Stochastic harvesting and seeding: truncation and the value equation

The supremum ranges over adapted nondecreasing controls and their uniquely determined states,
not over an unspecified family of payoffs. The Stieltjes controls are extended by zero to
negative times so that the reward includes an initial harvest. Time in the dynamics starts at
zero. The Brownian integral is specified by left-point sums converging in probability; this
avoids imposing global square integrability on locally Lipschitz noise coefficients.

Sources: A. Hening and K. Tran, *Harvesting and seeding of stochastic populations: analysis
and numerical approximation*, [§2 and Appendix A](https://arxiv.org/abs/1911.00734).
-/

@[expose] public section

namespace OptimalHarvestingSeeding

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]

local notation "VEC" => (Fin d → ℝ)
local notation "PROC" => (ℝ≥0 → Ω → VEC)

/-- With at least one species, a probability measure and a complete right-continuous filtration,
the standing Brownian, diffusion and price assumptions, positive discount and componentwise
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

/-- With a positive number of species on a filtered probability space satisfying the usual
conditions, the standing Brownian, diffusion and price assumptions, constant harvest prices `f`,
positive discount `δ`, nonnegative seeding caps `lam` and no bound on harvesting, suppose
`U > 0` and `∑ᵢ (bᵢ(x) - δ(xᵢ - U)) fᵢ < 0` for every nonnegative `x` of Euclidean norm `> U`.
Then outside the box, immediate harvesting to `zᵢ = min(xᵢ,U)` gives the value
`V(x) = V(z) + ∑ᵢ fᵢ(xᵢ - zᵢ)`. On the box `V` equals the value with box-confined strategies.
The clipping point depends on the starting state, exactly as in the proof of Proposition A.1.

Sources: Hening and Tran, [Propositions 2.3 and A.1](https://arxiv.org/abs/1911.00734), (A.1)–(A.5).
-/
theorem_wanted unboundedHarvestTruncation [NeZero d] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous] (W : PROC)
    (b : VEC → VEC) (σ : VEC → Fin d → VEC) (f lam : VEC) (g : VEC → VEC) (δ U : ℝ)
    (hmodel : PopulationAssumptions P F W b σ (fun _ => f) g) (hδ : 0 < δ) (hl : 0 ≤ lam)
    (hU : 0 < U) (hdrift : ∀ x : VEC, 0 ≤ x → U < Real.sqrt (∑ i, (x i) ^ 2) →
      (∑ i, (b x i - δ * (x i - U)) * f i) < 0) :
    let A := attainableProfits P F W b σ (fun _ => f) g δ none (some lam)
    let V := fun x => sSup (A none x)
    let box := Icc (0 : VEC) (fun _ => U)
    (∀ x : VEC, 0 ≤ x → (A none x).Nonempty ∧ BddAbove (A none x)) ∧
      (∀ x : VEC, 0 ≤ x → x ∉ box → let z := fun i => min (x i) U
        V x = V z + ∑ i, f i * (x i - z i)) ∧
      ∀ x ∈ box, (A (some U) x).Nonempty ∧ BddAbove (A (some U) x) ∧
        V x = sSup (A (some U) x)

end OptimalHarvestingSeeding
