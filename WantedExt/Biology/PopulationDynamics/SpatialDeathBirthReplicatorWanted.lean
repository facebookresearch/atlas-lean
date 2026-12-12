/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.SpatialDeathBirthReplicator
public import MathlibExt.Probability.Process.ContinuousPathCoupling
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-!
# Process limits of the spatial death-birth game

The lineage events are specified by Chen's explicit decomposition (5.27), (5.30)–(5.31).
Both process limits allow random initial densities, including a random bracket for fluctuations.
The Gaussian assertion is for deterministic initial density: mixing over initial states need
not preserve Gaussianity. These are limit targets, not inputs to the finite generator calculation.
-/

@[expose] public section

namespace SpatialDeathBirth

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {size : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- The density law of large numbers. Assume at least two finite strategies, growing nonempty
finite irreducible reversible loopless habitats, stationary masses comparable to `1/N`, and
a slow positive time scale satisfying the exponential-tail and gap-or-mixing bounds. The
nonnegative mutation and bounded positive-fitness selection parameters obey (2.10)–(2.11).
Assume the three scaled lineage limits on a slower scale, the finite game martingale problems
with adapted càdlàg paths, and weak convergence of the initial density laws to `ρ`. Then the
combined spatial coefficient is positive and the accelerated densities converge in law on
paths to the extended replicator–mutator ODE with initial law `ρ` and right derivative at zero.
The three event limits use the distinct pairs displayed in (5.30) and (5.31).
Sources: Yu-Ting Chen, arXiv:2010.06025v3, Theorem 2.2(1), (1.4)–(1.5), (2.13)–(2.14),
(5.27), (5.30)–(5.31) and §5.2. -/
theorem_wanted density_replicator_limit
    (G : (n : ℕ) → Habitat (size n)) (P : S → S → ℝ) (θ w : ℕ → ℝ) (μ : ℕ → S → ℝ)
    (wLim a b c : ℝ) (μLim : S → ℝ) (law : (n : ℕ) → ProbabilityMeasure (Ω n))
    (ℱ : (n : ℕ) → Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω n)))
    (ξ : (n : ℕ) → ℝ≥0 → Ω n → Fin (size n) → S) (ρ : ProbabilityMeasure (S → ℝ))
    (hS : 2 ≤ Fintype.card S) (hsc : IntermediateScaling G P θ w μ wLim μLim)
    (hk : LineageLimits G θ a b c) (hgame : ∀ n, IsGameLaw (G n) P (w n) (μ n) (ℱ n) (law n) (ξ n))
    (hinit : Tendsto (fun n => (law n).map (fun ω => density (G n).π (ξ n 0 ω))) atTop (𝓝 ρ)) :
    0 < (a-c) + c + (b-c) ∧ ∃ ν : ProbabilityMeasure C(ℝ≥0, S → ℝ),
      ν.map (fun X => X 0) = ρ ∧
      (∀ᵐ X ∂(ν : Measure C(ℝ≥0, S → ℝ)), ∀ (t : ℝ≥0) i,
        HasDerivWithinAt (fun s : ℝ => X s.toNNReal i)
          (replicatorDrift P a b c wLim μLim (X t) i) (Set.Ici 0) t) ∧
      HasContinuousPathLimit law (fun n t ω => density (G n).π (ξ n ((θ n).toNNReal * t) ω)) ν

/-- Two-strategy donation game: under the same expanding-habitat, stationarity, intermediate
scaling, mutation, selection, lineage-limit, càdlàg game-law and initial weak-convergence
hypotheses, suppose each kernel is symmetric and `γν(1)` times the stationary mass of sites
with `q²(x,x) ≠ r` tends to zero. The cooperator path converges in law to the scalar ODE
with derivative `wLim(br-c)u(1-u)+μ₁(1-u)-μ₀u` and the specified random initial law.
Here real `b,c` are allowed, not just `b>c>0`; convergence of scalar initial laws suffices
because the other density is exactly one minus the cooperator density.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, Corollary 2.3, (2.15)–(2.17), §5.2. -/
theorem_wanted donation_replicator_limit
    (G : (n : ℕ) → Habitat (size n)) (b c r : ℝ) (θ w : ℕ → ℝ) (μ : ℕ → Bool → ℝ)
    (wLim : ℝ) (μLim : Bool → ℝ) (law : (n : ℕ) → ProbabilityMeasure (Ω n))
    (ℱ : (n : ℕ) → Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω n)))
    (ξ : (n : ℕ) → ℝ≥0 → Ω n → Fin (size n) → Bool) (ρ : ProbabilityMeasure ℝ)
    (hsc : IntermediateScaling G (donationPayoff b c) θ w μ wLim μLim)
    (hk : ∃ a d e : ℝ, LineageLimits G θ a d e)
    (hgame : ∀ n, IsGameLaw (G n) (donationPayoff b c) (w n) (μ n) (ℱ n) (law n) (ξ n))
    (hinit : Tendsto (fun n => (law n).map (fun ω => density (G n).π (ξ n 0 ω) true)) atTop (𝓝 ρ))
    (hsym : ∀ n, ((G n).q).IsSymm)
    (hreturn : Tendsto (fun n => (G n).meetingScale * (G n).collisionMass *
      ∑ x, if ((G n).q ^ 2) x x ≠ r then (G n).π x else 0) atTop (𝓝 0)) :
    ∃ ν : ProbabilityMeasure C(ℝ≥0, ℝ), ν.map (fun X => X 0) = ρ ∧
      (∀ᵐ X ∂(ν : Measure C(ℝ≥0, ℝ)), ∀ t : ℝ≥0, HasDerivWithinAt (fun s : ℝ => X s.toNNReal)
        (wLim * (b*r-c) * X t * (1-X t) + μLim true * (1-X t) - μLim false * X t) (Set.Ici 0) t) ∧
      HasContinuousPathLimit law (fun n t ω => density (G n).π (ξ n ((θ n).toNNReal * t) ω) true) ν

/-- In the setting of the density law of large numbers, including arbitrary convergent initial
laws, assume also `γν(1)/θ → 0`. Subtract the initial density and the integrated finite generator
from the density at `θt`, then multiply by `√(γ/θ)`. The joint density and fluctuation limit
has continuous paths. The density solves the limiting ODE with the specified initial law. The
fluctuation starts at zero, is a centered martingale, and has bracket
`∫₀ᵗ Xᵢ(s)(δᵢⱼ-Xⱼ(s)) ds`, expressed by the compensated-product martingale identity. Both
coordinates are adapted to the same filtration. For a deterministic limiting initial density
the fluctuation is a Gaussian process; no unconditional Gaussian assertion is made for an
arbitrary mixture of initial states.

The finite habitats are nonempty, irreducible, reversible and loopless, grow to infinity and
have stationary masses comparable to `1/N`; there are at least two finite strategies. Selection,
mutation and the slow scale satisfy Definition 2.1 and `θ/γ → 0`; the three scaled lineage-event
limits are those of (5.27), and the finite processes solve the càdlàg game martingale problems.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.5), Theorem 2.2 and §5.2, especially the bracket
identification on p. 32. The Gaussian clause is restricted to deterministic initial density. -/
theorem_wanted density_fluctuation_limit
    (G : (n : ℕ) → Habitat (size n)) (P : S → S → ℝ) (θ w : ℕ → ℝ) (μ : ℕ → S → ℝ)
    (wLim a b c : ℝ) (μLim : S → ℝ) (law : (n : ℕ) → ProbabilityMeasure (Ω n))
    (ℱ : (n : ℕ) → Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω n)))
    (ξ : (n : ℕ) → ℝ≥0 → Ω n → Fin (size n) → S) (ρ : ProbabilityMeasure (S → ℝ))
    (hS : 2 ≤ Fintype.card S) (hsc : IntermediateScaling G P θ w μ wLim μLim)
    (hk : LineageLimits G θ a b c) (hgame : ∀ n, IsGameLaw (G n) P (w n) (μ n) (ℱ n) (law n) (ξ n))
    (hinit : Tendsto (fun n => (law n).map (fun ω => density (G n).π (ξ n 0 ω))) atTop (𝓝 ρ))
    (hnoise : Tendsto (fun n => (G n).meetingScale * (G n).collisionMass / θ n) atTop (𝓝 0)) :
    let Path := C(ℝ≥0, (S → ℝ) × (S → ℝ))
    ∃ ν : ProbabilityMeasure Path,
      ν.map (fun z => (z 0).1) = ρ ∧ (∀ᵐ z ∂ν.toMeasure, (z 0).2 = 0) ∧
      (∀ᵐ z ∂ν.toMeasure, ∀ (t : ℝ≥0) i, HasDerivWithinAt (fun s : ℝ => (z s.toNNReal).1 i)
        (replicatorDrift P a b c wLim μLim (z t).1 i) (Set.Ici 0) t) ∧
      (∀ t i, ∫ z, (z t).2 i ∂ν.toMeasure = 0) ∧
      (∃ ℋ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Path),
        StronglyAdapted ℋ (fun t (z : Path) => (z t).1) ∧
        (∀ i, Martingale (fun t (z : Path) => (z t).2 i) ℋ ν.toMeasure) ∧
        ∀ i j, Martingale (fun t (z : Path) => (z t).2 i * (z t).2 j -
          ∫ s in (0 : ℝ)..(t : ℝ), (z s.toNNReal).1 i * ((if i = j then 1 else 0) -
            (z s.toNNReal).1 j)) ℋ ν.toMeasure) ∧
      (∀ p₀, ρ = diracProba p₀ → IsGaussianProcess (fun t (z : Path) => (z t).2) ν.toMeasure) ∧
      HasContinuousPathLimit law (fun n t ω =>
        let u := (θ n).toNNReal * t
        (density (G n).π (ξ n u ω), fun i => Real.sqrt ((G n).meetingScale / θ n) *
          (density (G n).π (ξ n u ω) i - density (G n).π (ξ n 0 ω) i - ∫ s in (0 : ℝ)..(u : ℝ),
            gameGenerator (G n).q P (w n) (μ n) (fun η => density (G n).π η i)
              (ξ n s.toNNReal ω)))) ν

end

end SpatialDeathBirth
