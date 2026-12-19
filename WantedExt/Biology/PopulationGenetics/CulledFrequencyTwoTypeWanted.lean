/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.CulledFrequencyTwoType
public import MathlibExt.Probability.Martingale.FunctionalCLT

/-!
# The culled frequency process and its limits

The page's theorems for the model of
`Domains.Biology.PopulationGenetics.CulledFrequencyTwoType`: the frozen-mass frequency
process exists and is the limit of the culling chains; under polynomial interaction terms it
is moment dual to the block-counting chain; and as the total mass grows it converges to the
solution of a deterministic ODE.

Proposition 3.2's `L¹`-Lipschitz dependence is stated as a coupling: from any two initial
frequencies there are solutions on one space whose expected distance is Lipschitz in the
initial distance, with a time-dependent constant, which is what the source's estimate for
solutions driven by the same noise gives. The Feller property is stated as weak continuity
of the law in the initial frequency together with convergence to the initial point as
`t ↓ 0`.

## References

* I. Nuñez and J. L. Pérez, "The Frequency Process in a Non-neutral Two-Type Continuous-State
  Branching Process with Competition and Its Genealogy", in *XIV Symposium on Probability and
  Stochastic Processes*, Progress in Probability, Springer (2025), 241–275,
  <https://doi.org/10.1007/978-3-031-96118-2_11>; numbering of arXiv:2406.04255v1:
  Section 3 (Propositions 3.1–3.3, Theorem 3.1), Section 4 (Theorem 4.1) and Section 5
  (Theorem 5.1).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

open Domains.Biology.PopulationGenetics.CulledFrequencyTwoType
open MathlibExt.Probability.Martingale (SkorokhodSpace)

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.CulledFrequencyTwoTypeWanted

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The culled frequency process: existence, uniqueness in law, Lipschitz dependence, the
Feller property, and the culling limit.** For a fixed total mass `z > 0` and every initial
frequency the martingale problem for `freqGenerator` has a solution on some probability
space; its one-dimensional laws are determined by the initial frequency; two solutions can
be coupled so that their expected distance is Lipschitz in the initial distance; the law at
time `t` depends continuously on the initial frequency and collapses to it as `t ↓ 0`; and
the culling chains of parameter `n`, whose jump kernels are the page's, converge in law in
the Skorokhod space to the process whenever their initial frequencies converge.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275, Section 3: Proposition 3.2 (existence, uniqueness and the
`L¹`-Lipschitz estimate), Proposition 3.3 (the generator) and Theorem 3.1 (the culling
limit); the uniqueness of the martingale problem's laws is derived from the source's strong
uniqueness by Yamada–Watanabe and Kurtz, not stated there (numbering of
arXiv:2406.04255v1). -/
theorem_wanted exists_culledFrequency {M : Model} (hM : M.IsAdmissible) {z ε L : ℝ}
    (hz : 0 < z) (hε : 0 < ε) (hεz : ε < z) (hzL : z < L) {T : ℝ} (hT : 0 < T) :
    (∀ r ∈ Icc (0 : ℝ) 1, ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (prob : Measure Ω')
        (ℱ : @Filtration Ω' ℝ≥0 _ mΩ') (R : ℝ≥0 → Ω' → ℝ),
        IsProbabilityMeasure prob ∧ IsCulledFrequency M z ℱ prob R ∧
          ∀ᵐ ω ∂prob, R 0 ω = r) ∧
      (∀ (Ω₁ : Type) (mΩ₁ : MeasurableSpace Ω₁) (prob₁ : Measure Ω₁)
          (ℱ₁ : @Filtration Ω₁ ℝ≥0 _ mΩ₁) (R₁ : ℝ≥0 → Ω₁ → ℝ)
          (Ω₂ : Type) (mΩ₂ : MeasurableSpace Ω₂) (prob₂ : Measure Ω₂)
          (ℱ₂ : @Filtration Ω₂ ℝ≥0 _ mΩ₂) (R₂ : ℝ≥0 → Ω₂ → ℝ),
          IsProbabilityMeasure prob₁ → IsProbabilityMeasure prob₂ →
          IsCulledFrequency M z ℱ₁ prob₁ R₁ → IsCulledFrequency M z ℱ₂ prob₂ R₂ →
          prob₁.map (R₁ 0) = prob₂.map (R₂ 0) →
          ∀ t : ℝ≥0, prob₁.map (R₁ t) = prob₂.map (R₂ t)) ∧
      (∃ K : ℝ → ℝ, ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (prob : Measure Ω')
          (ℱ : @Filtration Ω' ℝ≥0 _ mΩ') (R R' : ℝ≥0 → Ω' → ℝ),
          IsProbabilityMeasure prob ∧ IsCulledFrequency M z ℱ prob R ∧
            IsCulledFrequency M z ℱ prob R' ∧ (∀ᵐ ω ∂prob, R 0 ω = r) ∧
            (∀ᵐ ω ∂prob, R' 0 ω = s) ∧
            ∀ t : ℝ≥0, (∫ ω, |R t ω - R' t ω| ∂prob) ≤ K t * |r - s|) ∧
      (∀ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (prob : Measure Ω')
          (ℱ : @Filtration Ω' ℝ≥0 _ mΩ') (R : ℝ → ℝ≥0 → Ω' → ℝ),
          IsProbabilityMeasure prob →
          (∀ r ∈ Icc (0 : ℝ) 1, IsCulledFrequency M z ℱ prob (R r) ∧
            ∀ᵐ ω ∂prob, R r 0 ω = r) →
          (∀ t : ℝ≥0, ∀ g : ℝ → ℝ, Continuous g → (∃ c : ℝ, ∀ y, |g y| ≤ c) →
            ContinuousOn (fun r => ∫ ω, g (R r t ω) ∂prob) (Icc (0 : ℝ) 1)) ∧
          ∀ r ∈ Icc (0 : ℝ) 1, ∀ g : ℝ → ℝ, Continuous g → (∃ c : ℝ, ∀ y, |g y| ≤ c) →
            Tendsto (fun t : ℝ≥0 => ∫ ω, g (R r t ω) ∂prob) (nhdsWithin 0 (Ioi 0))
              (𝓝 (g r))) ∧
      ∀ ρ : ℕ → ℝ → Measure ℝ, (∀ n, IsCullKernel M z ε L n (ρ n)) →
        ∀ (prob : Measure Ω) (_ : IsProbabilityMeasure prob) (ℱ : Filtration ℝ≥0 mΩ)
          (Rbar : ℕ → ℝ≥0 → Ω → ℝ) (R : ℝ≥0 → Ω → ℝ),
          IsCulledFrequency M z ℱ prob R →
          (∀ n t ω, Rbar n t ω ∈ Icc (0 : ℝ) 1) →
          (∀ n, Adapted ℱ (Rbar n) ∧
            ∀ f : ℝ → ℝ, Continuous f → (∃ c : ℝ, ∀ y, |f y| ≤ c) →
              Martingale (fun t ω => f (Rbar n t ω) - f (Rbar n 0 ω) -
                ∫ s in (0 : ℝ)..(t : ℝ), (n : ℝ) *
                  ∫ y, (f y - f (Rbar n (Real.toNNReal s) ω))
                    ∂(ρ n (Rbar n (Real.toNNReal s) ω))) ℱ prob) →
          ∀ pathN : ℕ → Ω → SkorokhodSpace T, ∀ pathR : Ω → SkorokhodSpace T,
            (∀ n ω (t : Icc (0 : ℝ) T), pathN n ω t = Rbar n (Real.toNNReal (t : ℝ)) ω) →
            (∀ ω (t : Icc (0 : ℝ) T), pathR ω t = R (Real.toNNReal (t : ℝ)) ω) →
            (∀ G : ℝ → ℝ, Continuous G → (∃ c : ℝ, ∀ y, |G y| ≤ c) →
              Tendsto (fun n => ∫ ω, G (Rbar n 0 ω) ∂prob) atTop
                (𝓝 (∫ ω, G (R 0 ω) ∂prob))) →
            ∀ G : SkorokhodSpace T → ℝ, Continuous G → (∃ c : ℝ, ∀ x, |G x| ≤ c) →
              Tendsto (fun n => ∫ ω, G (pathN n ω) ∂prob) atTop (𝓝 (∫ ω, G (pathR ω) ∂prob))

/-- **The moment duality.** Under polynomial interaction terms and nonnegativity of the
off-diagonal rates, the moments of the culled frequency process are the generating function
of the block-counting chain: `E_r[(R_t)^n] = E_n[r^{N_t}]`, with `r^† = 0`.

The chain lives on `ℕ ∪ {†}`, encoded as `Option ℕ` with `none` the cemetery; `0` and `†` are
absorbing, and the rates are `rateDown` below the current state, `rateUp` on the range the
page corrects, and `rateDagger`.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275, Section 4, Theorem 4.1 with its equation (4.5) (numbering of
arXiv:2406.04255v1). -/
theorem_wanted duality_moment_blockCounting {M : Model} (hM : M.IsAdmissible)
    {a : Fin 2 → Fin 2 → ℕ → ℝ} {deg : Fin 2 → Fin 2 → ℕ}
    (hpoly : IsPolynomialInteraction M a deg) {z : ℝ} (hz : 0 < z)
    (hdown : ∀ n m : ℕ, m < n → 0 ≤ rateDown M a z n m)
    (hup : ∀ n m : ℕ, n < m → m ≤ n + max (deg 0 0 ⊔ deg 0 1 ⊔ deg 1 0 ⊔ deg 1 1) 1 →
      0 ≤ rateUp M a deg z n m)
    (hdagger : ∀ n : ℕ, 0 ≤ rateDagger M a z n)
    {probR probN : Measure Ω} [IsProbabilityMeasure probR] [IsProbabilityMeasure probN]
    {ℱR ℱN : Filtration ℝ≥0 mΩ} {R : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → Option ℕ}
    (hR : IsCulledFrequency M z ℱR probR R)
    (hN : Adapted ℱN (fun t ω => ((N t ω).getD 0 : ℝ)) ∧
      (∀ ω, ∀ t : ℝ≥0, ∃ δ > 0, ∀ s : ℝ≥0, (t : ℝ) ≤ s → (s : ℝ) < t + δ → N s ω = N t ω) ∧
      ∀ h : Option ℕ → ℝ, (Function.support h).Finite →
        Martingale (fun t ω => h (N t ω) - h (N 0 ω) -
          ∫ s in (0 : ℝ)..(t : ℝ),
            (match N (Real.toNNReal s) ω with
              | none => 0
              | some 0 => 0
              | some n =>
                (∑ m ∈ Finset.range n, rateDown M a z n m * (h (some m) - h (some n))) +
                  (∑ m ∈ Finset.Ioc n
                      (n + max (deg 0 0 ⊔ deg 0 1 ⊔ deg 1 0 ⊔ deg 1 1) 1),
                    rateUp M a deg z n m * (h (some m) - h (some n))) +
                  rateDagger M a z n * (h none - h (some n)))) ℱN probN)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {n : ℕ}
    (hR0 : ∀ᵐ ω ∂probR, R 0 ω = r) (hN0 : ∀ᵐ ω ∂probN, N 0 ω = some n) (t : ℝ≥0) :
    ∫ ω, (R t ω) ^ n ∂probR =
      ∫ ω, (match N t ω with | none => 0 | some k => r ^ k) ∂probN

/-- **The large-population limit.** If the rescaled interaction terms converge uniformly on
`[0,1]` to Lipschitz limits, the culled frequency processes — of the same model with only the
interaction terms varying with the total mass — converge to the solution of the limiting ODE,
uniformly on compact time intervals in `L²`.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275, Section 5, Theorem 5.1 (numbering of arXiv:2406.04255v1). -/
theorem_wanted tendsto_limitSolution {M : Model} {bz : ℝ → Fin 2 → Fin 2 → ℝ → ℝ}
    {β : Fin 2 → Fin 2 → ℝ → ℝ}
    (hM : ∀ z, 0 < z → Model.IsAdmissible { M with b := bz z })
    (hβ : ∀ i j, ∃ K : ℝ≥0, LipschitzWith K (β i j))
    (hconv : ∀ i j, TendstoUniformlyOn
      (fun z r => bz z i j (r * z) / z) (β i j) atTop (Icc (0 : ℝ) 1))
    {T : ℝ} (hT : 0 < T) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (prob : Measure Ω) [IsProbabilityMeasure prob] (ℱ : Filtration ℝ≥0 mΩ)
    {R : ℝ → ℝ≥0 → Ω → ℝ}
    (hR : ∀ z, 0 < z → IsCulledFrequency { M with b := bz z } z ℱ prob (R z) ∧
      (∀ ω, ∀ t : ℝ≥0, Tendsto (fun s : ℝ≥0 => R z s ω) (nhdsWithin t (Ici t))
        (nhds (R z t ω))) ∧
      ∀ᵐ ω ∂prob, R z 0 ω = r)
    {Rinf : ℝ → ℝ} (hRinf : IsLimitSolution M β r Rinf) :
    Tendsto (fun z => ∫ ω, (⨆ t ∈ Icc (0 : ℝ) T,
      |R z (Real.toNNReal t) ω - Rinf t| ^ 2) ∂prob) atTop (𝓝 0)

end WantedExt.Biology.PopulationGenetics.CulledFrequencyTwoTypeWanted
