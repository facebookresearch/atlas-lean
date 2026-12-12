/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.CommunityInvasion.Diffusion
public import Domains.Biology.Ecology.CommunityInvasion.DiscreteAverages
public import Domains.Biology.Ecology.CommunityInvasion.Limits
public import WantedExt.Biology.WeightedInvasionExtinctionWanted

/-! # Attracting subcommunities of an i.i.d.-driven ecological chain -/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
open Domains.Biology.Ecology.CommunityInvasion

@[expose] public section

namespace WantedExt.Biology.CommunityInvasionDiscrete

namespace Model

/-- Ecological fitnesses, auxiliary update and common law of the independent environments.
The transition uses the coefficients at the old state, including its old auxiliary variables.
There is at least one species, as required by the maximum in the source's fitness control.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §2 and equation (2.1)](https://arxiv.org/abs/2007.09025v2). -/
structure Data (n k : ℕ) (Ξ : Type*) [MeasurableSpace Ξ] where
  /-- There is a nonempty species index set for the weighted moment bound. -/
  species_count : 0 < n
  /-- Common law of the independent environments. -/
  ν : ProbabilityMeasure Ξ
  /-- Per-species fitness multiplier. -/
  F : Domains.Biology.Ecology.CommunityInvasion.State n k → Ξ → Fin n → ℝ≥0
  /-- Next auxiliary state. -/
  G : Domains.Biology.Ecology.CommunityInvasion.State n k → Ξ → Fin k → ℝ

variable {n k : ℕ} {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
variable (D : Data n k Ξ)

/-- Assumption 2.1, including its weighted Lyapunov drift condition. The nonnegative extended
integral keeps the moment condition meaningful without assuming the moment finite in advance.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Assumption 2.1 and equation (2.2)](https://arxiv.org/abs/2007.09025v2). -/
structure Assumption21 (V : State n k → ℝ) : Prop where
  /-- Fitness must be strictly positive and measurable, and continuous in state. -/
  fitness : (∀ z e i, 0 < D.F z e i) ∧ (∀ i, Measurable (fun q : State n k × Ξ => D.F q.1 q.2 i)) ∧
    ∀ e i, Continuous (fun z => D.F z e i)
  /-- The auxiliary update is measurable and continuous in state. -/
  auxiliary : Measurable (fun q : State n k × Ξ => D.G q.1 q.2) ∧ ∀ e, Continuous (fun z => D.G z e)
  /-- Measurability of the Lyapunov function in the displayed expectation. -/
  measurable : Measurable V
  /-- Positive moment control and coercivity. -/
  size : (∃ p : ℝ, 0 < p ∧ ∀ z, densityLength z ^ p + 1 ≤ V z) ∧
    Tendsto V (comap stateLength atTop) atTop
  /-- The moment estimate uses the maximum of fitness and reciprocal fitness. -/
  weighted_drift : ∃ γ ρ C : ℝ, 0 < γ ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ ∀ z,
    (∫⁻ e, ENNReal.ofReal (V (WeightedInvasionExtinctionWanted.update D.F D.G z e) *
      WeightedInvasionExtinctionWanted.fitnessControl D.F γ z e) ∂(D.ν : Measure Ξ)) ≤
      ENNReal.ofReal (ρ * V z + C)

/-- The expected Lyapunov value after one step. The first moment is finite under Assumption 2.1.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §2.1 transition operator and (2.6)](https://arxiv.org/abs/2007.09025v2). -/
noncomputable def nextV (V : State n k → ℝ) (z : State n k) : ℝ :=
  let V' := fun e => V (WeightedInvasionExtinctionWanted.update D.F D.G z e)
  (∫⁻ e, ENNReal.ofReal (V' e) ∂(D.ν : Measure Ξ)).toReal

/-- The additional discrete extinction hypotheses: a Lyapunov drift and control of both
centered squared increments (the fitness term uses the full vector's squared Euclidean norm).

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Assumption 2.2, equations (2.6)–(2.7)](https://arxiv.org/abs/2007.09025v2).

The penalty need not be coercive as printed. With Assumption 2.1 and at least one species,
the fitness control is at least one, so `PV ≤ ρV + C₁`. Averaging that bound with (2.6)
allows the coercive penalty `(φ + (1 − ρ)V)/2` and doubles the variance constant in (2.7). -/
def Assumption22 (V : State n k → ℝ) : Prop :=
  ∃ (φ : State n k → ℝ) (C δ : ℝ), 0 < C ∧ 0 < δ ∧ ∀ z, 0 < φ z ∧
    nextV D V z ≤ V z - φ z + C ∧
    (∫⁻ e, ENNReal.ofReal ((V (WeightedInvasionExtinctionWanted.update D.F D.G z e) -
      nextV D V z) ^ 2 + ∑ i, (Real.log (D.F z e i : ℝ) -
        WeightedInvasionExtinctionWanted.meanLogFitness (D.ν : Measure Ξ) D.F z i) ^ 2)
      ∂(D.ν : Measure Ξ)) ≤ ENNReal.ofReal (δ * φ z)

/-- One-step invariance under the joint law of the initial state and independent environment.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §2.1 invariant probability measures](https://arxiv.org/abs/2007.09025v2). -/
def Invariant (μ : ProbabilityMeasure (State n k)) : Prop :=
  Measure.map (fun q : State n k × Ξ => WeightedInvasionExtinctionWanted.update D.F D.G q.1 q.2)
    ((μ : Measure (State n k)).prod (D.ν : Measure Ξ)) = (μ : Measure (State n k))

/-- Stationary ergodicity via the time shift on paths, equivalent to extremality of the
stationary initial law for this Markov system.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §2.1, invariant and ergodic measures](https://arxiv.org/abs/2007.09025v2). -/
def Ergodic (μ : ProbabilityMeasure (State n k)) : Prop :=
  WeightedInvasionExtinctionWanted.IsErgodicInvariant (D.ν : Measure Ξ) D.F D.G
    (μ : Measure (State n k))

/-- The discrete invasion rate, averaging log fitness over both the independent environment
and the stationary state distribution.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, equation (2.3)](https://arxiv.org/abs/2007.09025v2). -/
noncomputable def invasion (μ : ProbabilityMeasure (State n k)) (i : Fin n) : ℝ :=
  WeightedInvasionExtinctionWanted.invasionRate (D.ν : Measure Ξ) D.F (μ : Measure (State n k)) i

/-- The path law of the chain started at the specified initial state.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §2 and equation (2.1)](https://arxiv.org/abs/2007.09025v2). -/
noncomputable def pathLaw (z : State n k) : Measure (ℕ → State n k) :=
  WeightedInvasionExtinctionWanted.pathLaw (D.ν : Measure Ξ) D.F D.G z

/-- The normalized logarithmic density at observation `t+1`. The time indexing agrees
with `discreteOccupation`; full initial support ensures densities stay positive.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Theorems 2.5–2.6](https://arxiv.org/abs/2007.09025v2). -/
noncomputable def logRate (q : ℕ → State n k) (t : ℕ) (i : Fin n) : ℝ :=
  Real.log (q (t + 1) |>.1 i : ℝ) / (t + 1 : ℕ)

end Model

open Model
variable {n k : ℕ} {Ξ : Type*} [TopologicalSpace Ξ] [PolishSpace Ξ]
variable [MeasurableSpace Ξ] [BorelSpace Ξ] (D : Data n k Ξ) (V : State n k → ℝ)

/-- Resident stationarity in the i.i.d.-driven model: the expected logarithmic fitness is finite
and a species positive almost surely under the ergodic law has rate zero.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Proposition 2.1](https://arxiv.org/abs/2007.09025v2). -/
theorem_wanted resident_rate_zero (hV : Assumption21 D V)
    (μ : ProbabilityMeasure (State n k)) (hμ : Model.Ergodic D μ) (i : Fin n) :
    Integrable (fun q : State n k × Ξ => Real.log (D.F q.1 q.2 i : ℝ))
      ((μ : Measure (State n k)).prod (D.ν : Measure Ξ)) ∧
    ((μ : Measure (State n k)) {z | 0 < z.1 i} = 1 → invasion D μ i = 0)

/-- Outsiders to an attracting proper face decay exponentially with high probability from
interior starts close to compact subsets of that face.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Theorem 2.5 and proof of Theorem B.1](https://arxiv.org/abs/2007.09025v2).

The local bound is on the limsup. The printed ordinary limit is not implied by exponential
extinction; auxiliary dynamics can have multiple occupation limits with different rates. -/
theorem_wanted local_extinction (hV : Assumption21 D V) (hφ : Assumption22 D V)
    (I : Finset (Fin n)) (hI : I ≠ Finset.univ)
    (hA : Attracting (Invariant D) (Model.Ergodic D) (invasion D) I) :
    LocalExtinction I (pathLaw D) (@logRate n k)

/-- The attracting faces exhaust the possible occupation outcomes when the union is accessible
and every ergodic law on a non-attracting face can be invaded. Exterior log-growth rates are
tracked along occupation subsequences, not claimed to have an ordinary limit.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Theorem 2.6, Appendix B, B.3 and B.2](https://arxiv.org/abs/2007.09025v2).

This records the occupation-limit version. The epoch averages in (B.3) and the pathwise
log-fitness sum identify rates along convergent occupation subsequences; the printed
unconditional convergence of the rates is omitted. -/
theorem_wanted classify (hV : Assumption21 D V) (hφ : Assumption22 D V)
    (hR : Reinvadable (Invariant D) (Model.Ergodic D) (invasion D))
    (hA : AccessibleAttractor (Attracting (Invariant D) (Model.Ergodic D) (invasion D))
      (pathLaw D) (fun q t => q t)) :
    Classification (Invariant D) (Model.Ergodic D) (invasion D)
      (pathLaw D) discreteOccupation (@logRate n k)

end WantedExt.Biology.CommunityInvasionDiscrete
