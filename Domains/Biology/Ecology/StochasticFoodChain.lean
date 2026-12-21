/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.StochasticFoodChain.Model
public import Domains.Biology.Ecology.StochasticFoodChain.Moments
public import Domains.Biology.Ecology.StochasticFoodChain.Occupation
public import Domains.Biology.Ecology.StochasticFoodChain.StrongPersistence
public import Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesLogRate
public import Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesOccupation

/-!
# Persistence and extinction thresholds of stochastic Lotka–Volterra food chains

The food chain without predator self-limitation, driven by a vector Brownian motion with
environmental covariance `Γᵀ Γ`, as in `Domains.Biology.Ecology.StochasticFoodChain.Model`.
The proof combines:

* the tridiagonal equilibrium algebra and the monotonicity of invasion rates
  (`StochasticFoodChain.Equilibrium`);
* the pathwise solution functional in log coordinates, the Markov and Feller properties of
  `transitionLaw` and a uniform `(1 + δ)`-moment bound (`Flow`, `Markov`, `Moments`);
* occupation-measure limits, which are invariant, and the face decomposition of invariant laws
  (`Occupation`);
* a common minorization on compacts and a total-variation contraction (`Minorization`,
  `TVContraction`, `StrongPersistence`);
* for two species, pathwise logarithmic rates and the prey-only stationary law
  (`TwoSpeciesRates`, `TwoSpeciesLogRate`, `TwoSpeciesOccupation`).
-/

@[expose] public section

open Domains.Biology.Ecology.StochasticFoodChain

namespace WantedExt.Biology.StochasticFoodChainWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal BoundedContinuousFunction

/-- **Persistence and extinction thresholds for stochastic Lotka–Volterra food chains.**
Positive final invasion rate gives time-average persistence and positive equilibrium
means; positive-definite environmental covariance additionally gives strong persistence
and the stationary means. A positive invasion rate followed by a nonpositive one gives
persistence of the truncated chain and extinction of higher predators in averaged mean.
For two species, the two stated invasion regimes determine almost-sure weak limits of
occupation measures and logarithmic extinction rates.

The source's Gard–Hallam threshold inequalities are expressed using invasion rates:
`invasion a Γ j` has the same sign as `tildeκ(j)` and the last coordinate of the
`j`-species equilibrium. Thus both strict and non-strict threshold conditions are
unchanged. The prey-only stationary law is embedded in the full state space on `face n 1`.
`IsFoodChain` supplies the standard measurable, continuous global solution class with
finite-time first moments. Independent Brownian coordinate processes specify a standard
vector Brownian motion, and `covariance Γ = Γ.transpose * Γ` specifies its environmental
covariance. The logarithmic integral equations are equivalent to the displayed Itô SDE
on positive coordinates. No predator self-limitation term is present.

Alexandru Hening and Dang H. Nguyen, "Stochastic Lotka–Volterra food chains",
Journal of Mathematical Biology 77 (2018), 135–163,
https://doi.org/10.1007/s00285-017-1192-8;
arXiv:1703.04809 (2017), Section 1, Theorems 1.1–1.2, Definitions 1.1–1.5,
Remarks 1.3–1.5; Section 3, Lemmas 3.2–3.6; Section 4, Lemma 4.1 and Remark 4.1,
https://doi.org/10.48550/arXiv.1703.04809. -/
theorem persistence_extinction {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : Coefficients n) (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P)
    (X : ℝ≥0 → State n → Ω → State n) (hX : IsFoodChain P a Γ B X) :
    (0 < invasion a Γ n →
      (∀ x ∈ openOrthant n, TimeAveragePersistent P X x n) ∧
      (∀ x ∈ openOrthant n, ∀ k : Fin n,
        0 < equilibrium a Γ n k.val ∧
        Tendsto (averagedMean P X x k.val) atTop (𝓝 (equilibrium a Γ n k.val))) ∧
      ((covariance Γ).PosDef → ∃ π : Measure (State n), StrongPersistence P X π ∧
        ∀ k : Fin n, Integrable (fun y => y k) π ∧
          (∫ y, y k ∂π) = equilibrium a Γ n k.val)) ∧
    (∀ j : ℕ, 1 ≤ j → j < n → 0 < invasion a Γ j → invasion a Γ (j + 1) ≤ 0 →
      (∀ x ∈ openOrthant n, TimeAveragePersistent P X x j) ∧
      ∀ x ∈ openOrthant n,
        (∀ k : Fin n, k.val < j → 0 < equilibrium a Γ j k.val ∧
          Tendsto (averagedMean P X x k.val) atTop (𝓝 (equilibrium a Γ j k.val))) ∧
        (∀ k : Fin n, j ≤ k.val → Tendsto (averagedMean P X x k.val) atTop (𝓝 0))) ∧
    (n = 2 →
      (invasion a Γ 1 ≤ 0 → ∀ x ∈ openOrthant n, ∀ᵐ ω ∂P,
        OccupationConverges X x ω (Measure.dirac (0 : State n)) ∧
        Tendsto (logRate X x ω 0) atTop (𝓝 (preyGrowth a Γ)) ∧
        Tendsto (logRate X x ω 1) atTop (𝓝 (-predatorDeath a Γ 1))) ∧
      (0 < invasion a Γ 1 → invasion a Γ 2 < 0 →
        ∃ π : Measure (State n), InvariantOnFace P X 1 π ∧
          (∀ ν, InvariantOnFace P X 1 ν → ν = π) ∧
          ∀ x ∈ openOrthant n, ∀ᵐ ω ∂P,
            OccupationConverges X x ω π ∧
            Tendsto (logRate X x ω 1) atTop (𝓝 (invasion a Γ 2)))) := by
  have hCK := FoodChainMarkov.chapmanKolmogorov_of_flow (FoodChainFlow.flow a Γ)
    (FoodChainFlow.hmeas a Γ) (fun w x y hw hx hy => FoodChainFlow.hid a Γ w x y hw hx hy)
    (fun w x y t₀ hx hy => FoodChainFlow.hshift a Γ w x y t₀ hx hy) hB hBindep hX
  have hFel := FoodChainMarkov.feller_of_flow (FoodChainFlow.flow a Γ)
    (fun w x y hw hx hy => FoodChainFlow.hid a Γ w x y hw hx hy) (FoodChainFlow.hcont a Γ ha)
    hB hX
  have hMom := FoodChainMoments.moment_bound P a ha Γ B hB hBindep X hX (FoodChainFlow.flow a Γ)
    (FoodChainFlow.hmeas a Γ) (fun w x y hw hx hy => FoodChainFlow.hid a Γ w x y hw hx hy)
  obtain ⟨hA, hT⟩ := FoodChainOcc.occupation_persistence hn P a ha Γ B hB X hX hCK hFel hMom
  refine ⟨fun hI => ⟨(hA hI).1, (hA hI).2.1, fun hPD => ?_⟩, hT, fun hn2 => ?_⟩
  · obtain ⟨π, hπ, hmeans⟩ := (hA hI).2.2
    exact ⟨π, FoodChainStrong.strongPersistence (by omega) ha hPD hB hBindep hX (hA hI).1 hπ,
      hmeans⟩
  · subst hn2
    obtain ⟨h1, h2⟩ := TwoSpeciesOccupation.two_species_occupation P a ha Γ B hB hBindep X hX
    refine ⟨fun hI1 x hx => ?_, fun hI1 hI2 => ?_⟩
    · filter_upwards [h1 hI1 x hx, FoodChainTwo.logRate_prey_not_viable ha hB hX hI1 x hx]
        with ω hocc hrate
      exact ⟨hocc, hrate.1, hrate.2⟩
    · obtain ⟨π, hinv, huniq, hocc⟩ := h2 hI1 hI2
      refine ⟨π, hinv, huniq, fun x hx => ?_⟩
      filter_upwards [hocc x hx,
        FoodChainTwo.logRate_predator_not_invading ha hB hX hI1 hI2 x hx] with ω h h'
      exact ⟨h, h'⟩

end WantedExt.Biology.StochasticFoodChainWanted

end
