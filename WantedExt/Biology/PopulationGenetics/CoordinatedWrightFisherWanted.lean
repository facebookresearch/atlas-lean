/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.CoordinatedWrightFisher.Laws

/-! # Bernstein duality, fixation, and ergodicity for the coordinated Wright–Fisher law -/

open Domains.Biology.PopulationGenetics.CoordinatedWrightFisher
open Filter MeasureTheory ProbabilityTheory Set
open scoped unitInterval NNReal ENNReal ProbabilityTheory Topology

@[expose] public section

namespace WantedExt.Biology.CoordinatedWrightFisher

/-- The generator pairing for arbitrary Bernstein coefficients. This includes all four
kinds of ancestral event, not only monomial tests or environments favoring one type.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, §4.2, equation (4.14)](https://arxiv.org/abs/2407.01242v2). -/
theorem_wanted generator_duality (P : Model) (x : I) (v : Coeff) :
    forwardGenerator P (fun y => evaluate y v) x = dualGenerator P (evaluate x) v

/-- Conservative forward and dual transition laws exist for the source's parameter range;
this statement does not impose the recurrence criterion on finite-time evolution.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, §2, Lemmas 4.1 and 4.4](https://arxiv.org/abs/2407.01242v2). -/
theorem_wanted conservative_laws (P : Model) :
    (∃ X, IsForwardLaw P X) ∧ ∃ V, IsDualLaw P V

/-- Finite-time Bernstein expectation duality; recurrence is not needed here.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Theorem 2.2](https://arxiv.org/abs/2407.01242v2). -/
theorem_wanted bernstein_duality (P : Model) (X : MarkovLaw I) (V : MarkovLaw Coeff)
    (hX : IsForwardLaw P X) (hV : IsDualLaw P V) (x : I) (v : Coeff) (t : ℝ≥0) :
    (∫ y : I, evaluate y v ∂X.transition t x) = ∫ w, evaluate x w ∂V.transition t v

/-- Without mutation, endpoint coefficients are preserved. All nonscalar initial
vectors with given endpoints converge to the same invariant law on the active orbit
of the vector with just those two coefficients. Formal zero-rate operations do not
expand the invariant law's support, and a scalar initial vector remains scalar.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Proposition 2.3](https://arxiv.org/abs/2407.01242v2).

The orbit here uses only positive-rate transitions, which is required by the
irreducibility argument. Distributional convergence on this countable orbit implies
convergence of each bounded measurable observable. -/
theorem_wanted dual_stationary_no_mutation (P : Model) (V : MarkovLaw Coeff)
    (hV : IsDualLaw P V) (hr : RecurrenceCriterion P) (hm : NoMutation P) (a b : ℝ) :
    ∃ π : Measure Coeff, Invariant V π ∧
      (∀ᵐ w ∂π, Reachable P (linear a b) w) ∧
      (∀ w, Reachable P (linear a b) w → 0 < π {w}) ∧
      (∀ π', Invariant V π' → (∀ᵐ w ∂π', Reachable P (linear a b) w) → π' = π) ∧
      ∀ v, 0 < v.1 → entry v 0 = a → entry v v.1 = b →
        (∀ t, ∀ᵐ w ∂V.transition t v, entry w 0 = a ∧ entry w w.1 = b) ∧
        ∀ g : Coeff → ℝ, Measurable g → (∃ C : ℝ, ∀ w, |g w| ≤ C) →
          Tendsto (fun t => ∫ w, g w ∂V.transition t v) atTop (𝓝 (∫ w, g w ∂π))

/-- Without mutation, paths started in the interior converge almost surely to one of the
two endpoints. This does not assert finite-time hitting. The probability of tending to
one is obtained from the invariant Bernstein law on the active `(0,1)` orbit.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Theorem 2.4](https://arxiv.org/abs/2407.01242v2). -/
theorem_wanted fixation_no_mutation {Ω : Type*} [MeasurableSpace Ω]
    (P : Model) (X : MarkovLaw I) (V : MarkovLaw Coeff)
    (hX : IsForwardLaw P X) (hV : IsDualLaw P V) (hr : RecurrenceCriterion P) (hm : NoMutation P)
    (path : I → ℝ≥0 → Ω → I) (law : I → Measure Ω) (hp : Realizes X path law)
    (hc : ∀ x, ∀ᵐ ω ∂law x, CadlagPath (fun t => path x t ω))
    (π : Measure Coeff) (hπ : Invariant V π) (hs : ∀ᵐ w ∂π, Reachable P (linear 0 1) w)
    (x : I) (hx : (x : ℝ) ∈ Ioo (0 : ℝ) 1) :
    ∃ endPoint : Ω → I, Measurable endPoint ∧
      (∀ᵐ ω ∂law x, Tendsto (fun t => path x t ω) atTop (𝓝 (endPoint ω)) ∧
        (endPoint ω = 0 ∨ endPoint ω = 1)) ∧
      (law x).real {ω | endPoint ω = 1} = ∫ w, evaluate x w ∂π ∧
      (law x).real {ω | endPoint ω = 1} ∈ Ioo (0 : ℝ) 1

/-- Under the recurrence and bidirectional mutation hypotheses the coefficient process
is absorbed at one random scalar in finite time.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Proposition 2.5](https://arxiv.org/abs/2407.01242v2). -/
theorem_wanted dual_absorbs {Ω : Type*} [MeasurableSpace Ω] (P : Model) (V : MarkovLaw Coeff)
    (hV : IsDualLaw P V) (hr : RecurrenceCriterion P) (hm : BidirectionalMutation P)
    (path : Coeff → ℝ≥0 → Ω → Coeff) (law : Coeff → Measure Ω) (hp : Realizes V path law)
    (hc : ∀ v, ∀ᵐ ω ∂law v, RightStep (fun t => path v t ω)) (v : Coeff) :
    ∃ U : Ω → ℝ, Measurable U ∧ ∀ᵐ ω ∂law v, ∃ T : ℝ≥0,
      ∀ t ≥ T, path v t ω = scalar (U ω)

/-- Bidirectional mutation gives one invariant forward law, weak attraction from every
initial distribution, and zero probability of convergence to either endpoint. Hitting
an endpoint is not excluded, for example when Λ charges one.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Theorem 2.6](https://arxiv.org/abs/2407.01242v2). -/
theorem_wanted forward_ergodicity {Ω : Type*} [MeasurableSpace Ω]
    (P : Model) (X : MarkovLaw I) (hX : IsForwardLaw P X)
    (hr : RecurrenceCriterion P) (hm : BidirectionalMutation P)
    (path : I → ℝ≥0 → Ω → I) (law : I → Measure Ω) (hp : Realizes X path law)
    (hc : ∀ x, ∀ᵐ ω ∂law x, CadlagPath (fun t => path x t ω)) :
    (∀ x, (law x) {ω | Tendsto (fun t => path x t ω) atTop (𝓝 (0 : I))} = 0 ∧
      (law x) {ω | Tendsto (fun t => path x t ω) atTop (𝓝 (1 : I))} = 0) ∧
    ∃ π : Measure I, Invariant X π ∧ (∀ ν, Invariant X ν → ν = π) ∧
      ∀ ν : Measure I, IsProbabilityMeasure ν → ∀ f : I → ℝ, Continuous f →
        Tendsto (fun t => ∫ x, f x ∂(ν.bind (X.transition t))) atTop (𝓝 (∫ x, f x ∂π))

/-- A stationary power moment equals the expected terminal coefficient started at the
last-coordinate vector. Degree zero is included and has moment one.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, formula (2.12) and Theorem 2.6](https://arxiv.org/abs/2407.01242v2). -/
theorem_wanted stationary_moment_absorption {Ω : Type*} [MeasurableSpace Ω]
    (P : Model) (X : MarkovLaw I) (V : MarkovLaw Coeff)
    (hX : IsForwardLaw P X) (hV : IsDualLaw P V) (hr : RecurrenceCriterion P)
    (hm : BidirectionalMutation P) (π : Measure I) (hπ : Invariant X π)
    (path : Coeff → ℝ≥0 → Ω → Coeff) (law : Coeff → Measure Ω) (hp : Realizes V path law)
    (n : ℕ) (U : Ω → ℝ) (hU : Measurable U)
    (ha : ∀ᵐ ω ∂law (momentVector n), ∃ T : ℝ≥0,
      ∀ t ≥ T, path (momentVector n) t ω = scalar (U ω)) :
    (∫ x : I, (x : ℝ) ^ n ∂π) = ∫ ω, U ω ∂law (momentVector n)

/-- The stationary moments satisfy the linear event-sum form of the published recursions.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Proposition 2.7](https://arxiv.org/abs/2407.01242v2). -/
theorem_wanted stationary_moment_balance (P : Model) (X : MarkovLaw I)
    (hX : IsForwardLaw P X) (hr : RecurrenceCriterion P) (hm : BidirectionalMutation P)
    (π : Measure I) (hπ : Invariant X π) (n : ℕ) (hn : 1 ≤ n) :
    MomentBalance P (fun r => ∫ x : I, (x : ℝ) ^ r ∂π) n

end WantedExt.Biology.CoordinatedWrightFisher
