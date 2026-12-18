/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.RandomPreyDiseaseAttractor

/-! # Global well-posedness and pullback attractor targets

Sections are compared almost surely as in the paper's Definition 4. The absorbing
bands can be chosen deterministic; attractor sections are invariant under the
cocycle and can be random. These are pathwise random ODE claims, not claims about
an Itô model or a transition density.

Source: de Jesus, Silva and Vilarinho, <https://arxiv.org/abs/2007.10188v1>,
Theorems 1–4 and Propositions 2–9.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace WantedExt.Biology.RandomPreyDiseaseWanted

open Domains.Biology.Ecology.RandomPreyDisease

/-- The full model has a forward cocycle of globally bounded nonnegative
solutions, unique among viable solutions on nonnegative times.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Theorem 1. -/
theorem_wanted full_wellPosed {Ω : Type*} [MeasurableSpace Ω] (θ : NoiseFlow Ω)
    (q : BoundedRecruitment θ) (p : Rates) (R : Responses) :
    ∃ φ : SolutionCocycle θ viable (fun ω t => field p R.f R.g (q.recruitment (θ.shift t ω))),
      (∀ ω x, x ∈ viable → Bornology.IsBounded (range (fun t : ℝ≥0 => φ.evolve t ω x))) ∧
      ∀ ω x, x ∈ viable → ∀ u : ℝ → State,
        Solves viable (fun t => field p R.f R.g (q.recruitment (θ.shift t ω))) x u →
          ∀ t ≥ 0, u t = φ.evolve t.toNNReal ω x

/-- The bands of Eq. (9) are compact and invariant for nonnegative slack;
positive slack makes them pullback absorbing. The attractor is unique up
to almost-sure equality and each section lies within the zero-slack bound
almost surely.

Derived here for the zero-slack bound by taking positive slacks to zero;
no convergence of either time-varying population total to a constant is assumed.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Theorem 2,
Propositions 2–3, and Corollary 1 (bounds).
-/
theorem_wanted full_attractor {Ω : Type*} [MeasurableSpace Ω] (θ : NoiseFlow Ω)
    (q : BoundedRecruitment θ) (p : Rates) (R : Responses)
    (φ : SolutionCocycle θ viable (fun ω t => field p R.f R.g (q.recruitment (θ.shift t ω)))) :
    (∀ δ ≥ 0, IsCompact (region p q.band δ) ∧
      ∀ t ω, φ.evolve t ω '' region p q.band δ ⊆ region p q.band δ) ∧
    (∀ δ > 0, PullbackAbsorbs θ viable (region p q.band δ) φ.evolve) ∧
    ∃ A : Ω → Set State, IsGlobalAttractor θ viable φ.evolve A ∧
      (∀ᵐ ω ∂θ.law, A ω ⊆ region p q.band 0) ∧
      ∀ B, IsGlobalAttractor θ viable φ.evolve B → A =ᵐ[θ.law] B

/-- Each susceptible value in a global attractor section is at least `ξδ/ζδ`.
A positive numerator gives a strictly positive, realization-independent lower bound.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Proposition 4. -/
theorem_wanted susceptible_prevalence {Ω : Type*} [MeasurableSpace Ω] (θ : NoiseFlow Ω)
    (q : BoundedRecruitment θ) (p : Rates) (R : Responses)
    (φ : SolutionCocycle θ viable (fun ω t => field p R.f R.g (q.recruitment (θ.shift t ω))))
    (A : Ω → Set State) (hA : IsGlobalAttractor θ viable φ.evolve A) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂θ.law, ∀ x ∈ A ω,
      let U := upperMass p q.band + δ
      let ξ := lower q.band - R.f (U / max p.gamma p.r, 0, 0) * U
      let ζ := p.mu + p.beta * (U / p.r)
      ξ / ζ ≤ x.1

/-- Under the two strict mortality margins, the full attractor is the singleton
susceptible pullback equilibrium with no infected prey or predators.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Proposition 5 and Eq. (23)
(with the sign of the exponential fixed by Eq. (8)). -/
theorem_wanted joint_extinction {Ω : Type*} [MeasurableSpace Ω] (θ : NoiseFlow Ω)
    (q : BoundedRecruitment θ) (p : Rates) (R : Responses)
    (φ : SolutionCocycle θ viable (fun ω t => field p R.f R.g (q.recruitment (θ.shift t ω))))
    (A : Ω → Set State) (hA : IsGlobalAttractor θ viable φ.evolve A)
    (hRate : 0 < extinctionRate p R (upperMass p q.band / max p.gamma p.r)) :
    ∀ᵐ ω ∂θ.law, A ω = {(susceptibleEquilibrium q p ω, 0, 0)}

/-- The predator-free SI model gives a globally bounded forward cocycle,
unique among viable solutions on nonnegative times.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Theorem 3. -/
theorem_wanted si_wellPosed {Ω : Type*} [MeasurableSpace Ω] (θ : NoiseFlow Ω)
    (q : BoundedRecruitment θ) (p : Rates) :
    ∃ φ : SolutionCocycle θ (Ici (0 : ℝ × ℝ)) (fun ω t => siField p (q.recruitment (θ.shift t ω))),
      (∀ ω x, 0 ≤ x → Bornology.IsBounded (range (fun t : ℝ≥0 => φ.evolve t ω x))) ∧
      ∀ ω x, 0 ≤ x → ∀ u : ℝ → ℝ × ℝ,
        Solves (Ici 0) (fun t => siField p (q.recruitment (θ.shift t ω))) x u →
          ∀ t ≥ 0, u t = φ.evolve t.toNNReal ω x

/-- The predator-free SI attractor is unique up to almost-sure equality and
has the stated positive susceptible lower bound. Its absorbing bands can be
chosen deterministic, but its singleton extinction section is in general random.

Derived here by distinguishing deterministic absorbing sets from deterministic
attractors; the printed wording of Theorem 4 conflicts with Proposition 9.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Theorem 4,
Propositions 7–9, and Eq. (23) (sign corrected from Eq. (8)).
-/
theorem_wanted si_attractor {Ω : Type*} [MeasurableSpace Ω] (θ : NoiseFlow Ω)
    (q : BoundedRecruitment θ) (p : Rates)
    (φ : SolutionCocycle θ (Ici (0 : ℝ × ℝ)) (fun ω t => siField p (q.recruitment (θ.shift t ω)))) :
    (∀ δ > 0, δ ≤ lower q.band / p.c →
      IsCompact (siRegion p q.band δ) ∧
      PullbackAbsorbs θ (Ici 0) (siRegion p q.band δ) φ.evolve) ∧
    ∃ A : Ω → Set (ℝ × ℝ), IsGlobalAttractor θ (Ici 0) φ.evolve A ∧
      (∀ B, IsGlobalAttractor θ (Ici 0) φ.evolve B → A =ᵐ[θ.law] B) ∧
      (∀ᵐ ω ∂θ.law, ∀ x ∈ A ω, lower q.band / (p.mu + p.beta * (upper q.band / p.mu)) ≤ x.1) ∧
      (p.beta * (upper q.band / p.mu) < p.c →
        ∀ᵐ ω ∂θ.law, A ω = {(susceptibleEquilibrium q p ω, 0)})

end WantedExt.Biology.RandomPreyDiseaseWanted
