/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SEIR
public import Mathlib.Algebra.Order.Round
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace WantedExt.Biology.ChainBinomialSEIRWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open MathlibExt.Biology.Epidemiology

/-- Unrounded offspring scaled by the susceptible fraction; division is in `ℝ`. -/
noncomputable def scaledOffspring (S N k : ℕ) : ℝ := (S : ℝ) / N * k

/-- New exposures with a supplied integer-rounding convention and susceptible cap.
The source leaves the rounding convention unspecified. -/
noncomputable def exposures (rounding : ℝ → ℕ) (S N k : ℕ) : ℕ :=
  min S (rounding (scaledOffspring S N k))

/-- Simultaneous updates from the old state, in susceptible, exposed, infectious,
and removed order. Binomial support and the exposure cap ensure valid subtraction. -/
def nextState (S E I R ΔE ΔI ΔR : ℕ) : Fin 4 → ℕ :=
  ![S - ΔE, E + ΔE - ΔI, I + ΔI - ΔR, R + ΔR]

/-- Contact-rate calibration with mean onset-to-isolation time `D = 1 / r`, using the
existing SEIR next-generation reproduction number. -/
theorem contactRate_calibration (c ε r : ℝ) (hc : 0 ≤ c) (hε : 0 < ε) (hr : 0 < r) :
    c = NextGenerationMatrix.R0 !![0, c; 0, 0] !![ε, 0; -ε, r] / (1 / r) := by
  rw [SEIR.R0_eq hc hε hr]
  field_simp

/-- **Chain-binomial SEIR day with Poisson transmission.** Fix a positive closed patch
with natural compartment counts summing to its population. The probability space describes
one day conditional on this fixed old state: removal, progression, and every infectious
individual's Poisson offspring are jointly independent. `HasLaw` includes almost-everywhere
measurability. The binomial parameters are `1 - exp (-r)` and `1 - exp (-ε)`.

Round the susceptible-scaled offspring sum with the supplied map `rounding`, then cap by
`S`. No particular rounding convention is imposed on that map. The simultaneous updates
preserve the population almost surely. Removal and progression have the binomial means,
with derivatives at zero equal to the one-day Euler coefficients `I` and `E`. The unrounded
transmission mean is `c S I / N`. The comparison vector is the existing `SEIR.seirField`;
its reproduction number and contact-rate calibration use `SEIR.R0_eq` and
`contactRate_calibration`.

The exposure rule is not Bernoulli thinning: with one offspring and a susceptible fraction
strictly between zero and one half, nearest rounding gives a point mass at zero, different
from the corresponding binomial thinning law. Its mean need not even agree to first order:
in the valid patch `(S, E, I, R, N) = (1, 0, 1, 1, 3)`, the nearest-rounded, capped exposure
mean divided by the contact rate tends to zero as that rate decreases to zero, whereas the
unrounded mean divided by the rate is `1 / 3`. The exposure correspondence is a modelling
analogy, not an equality of conditional means.

Source: S. Lai, N. W. Ruktanonchai, L. Zhou et al., "Effect of non-pharmaceutical interventions
to contain COVID-19 in China", Nature 585 (2020), Methods, "Data analysis", subsection
"Exposure, infection, and recovery", https://doi.org/10.1038/s41586-020-2293-x. -/
theorem_wanted step_and_mean_correspondence
    (S E I R N : ℕ) (hN : 0 < N) (htotal : S + E + I + R = N)
    (c ε r : ℝ) (hc : 0 ≤ c) (hε : 0 < ε) (hr : 0 < r)
    (pR pI : unitInterval)
    (hpR : (pR : ℝ) = 1 - Real.exp (-r))
    (hpI : (pI : ℝ) = 1 - Real.exp (-ε))
    (rounding : ℝ → ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (draw : Fin 2 ⊕ Fin I → Ω → ℕ)
    (hindep : iIndepFun draw P)
    (hΔR : HasLaw (draw (.inl 0)) (binomial I pR) P)
    (hΔI : HasLaw (draw (.inl 1)) (binomial E pI) P)
    (hZ : ∀ m : Fin I, HasLaw (draw (.inr m)) (poissonMeasure ⟨c, hc⟩) P) :
    let ΔR := draw (.inl 0)
    let ΔI := draw (.inl 1)
    let K : Ω → ℕ := fun ω => ∑ m : Fin I, draw (.inr m) ω
    let U : Ω → ℝ := fun ω => scaledOffspring S N (K ω)
    let ΔE : Ω → ℕ := fun ω => exposures rounding S N (K ω)
    let next : Ω → Fin 4 → ℕ := fun ω => nextState S E I R (ΔE ω) (ΔI ω) (ΔR ω)
    let nearest : ℝ → ℕ := fun x => (round x).toNat
    let R₀ := NextGenerationMatrix.R0 !![0, c; 0, 0] !![ε, 0; -ε, r]
    (∀ᵐ ω ∂P, ΔR ω ≤ I ∧ ΔI ω ≤ E ∧ ΔE ω ≤ S ∧
      (fun j => (next ω j : ℝ)) =
        ![(S : ℝ) - ΔE ω, (E : ℝ) + ΔE ω - ΔI ω,
          (I : ℝ) + ΔI ω - ΔR ω, (R : ℝ) + ΔR ω] ∧
      next ω 0 + next ω 1 + next ω 2 + next ω 3 = N) ∧
    Integrable (fun ω => (ΔR ω : ℝ)) P ∧
    Integrable (fun ω => (ΔI ω : ℝ)) P ∧ Integrable U P ∧
    (∫ ω, (ΔR ω : ℝ) ∂P) = I * (1 - Real.exp (-r)) ∧
    (∫ ω, (ΔI ω : ℝ) ∂P) = E * (1 - Real.exp (-ε)) ∧
    (∫ ω, U ω ∂P) = c * S * I / N ∧
    HasDerivAt (fun a : ℝ => I * (1 - Real.exp (-a))) (I : ℝ) 0 ∧
    HasDerivAt (fun a : ℝ => E * (1 - Real.exp (-a))) (E : ℝ) 0 ∧
    (∀ t : ℝ, SEIR.seirField c ε r N t ![(S : ℝ), E, I, R] =
      ![-(c * S * I / N), c * S * I / N - ε * E, ε * E - r * I, r * I]) ∧
    R₀ = c / r ∧ c = R₀ / (1 / r) ∧
    (∀ s n : ℕ, 0 < n → (s : ℝ) / n < 1 / 2 → exposures nearest s n 1 = 0) ∧
    (∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 / 2 →
      (Measure.dirac (nearest p) : Measure ℕ) ≠ binomial 1 p) ∧
    Tendsto (fun a : ℝ =>
      (∫ k : ℕ, (exposures nearest 1 3 k : ℝ)
        ∂poissonMeasure ⟨max a 0, le_max_right a 0⟩) / a)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ (a : ℝ) (ha : 0 < a),
      (∫ k : ℕ, scaledOffspring 1 3 k
        ∂poissonMeasure ⟨a, ha.le⟩) / a = 1 / 3)

end WantedExt.Biology.ChainBinomialSEIRWanted
