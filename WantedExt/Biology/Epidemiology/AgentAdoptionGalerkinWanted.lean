/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AgentAdoptionGalerkin
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Galerkin projection of an agent-based adoption model onto a metapopulation model

Winkelmann, Zonker, Schütte and Djurdjevac Conrad project the agent-based model of
`Domains.Biology.Epidemiology.AgentAdoptionGalerkin` onto the indicator functions `Φ_N` of count
matrices. The statements below are the matrix representations `Ĥ_{N M} = ⟨Φ_M, H Φ_N⟩ / ⟨Φ_N, 1⟩`
of the projected operators, for count matrices `N, M` of `n_a` agents:

* `pairing_motionOp_div_eq`: for the motion operator, `L̂ = migrationMatrix` of the coarse rates
  `λ_i^{(kl)}` (Theorem 1);
* `pairing_firstOrder_div_eq`: for first-order adoptions, `Ĝ = adoptionMatrix` of the propensities
  `γ_{ij}^{(k)} N_i^{(k)}` (Theorem 2);
* `pairing_secondOrder_div_eq`: for second-order adoptions, `Ĝ = adoptionMatrix` of the propensities
  `c_{ij} b_{kk} N_i^{(k)} N_j^{(k)} + ε_{ij}^{(k)}(N)` (Theorem 3);
* `masterRhs_eq_sum`: the master equation of the stochastic metapopulation model, obtained by
  dropping `ε_{ij}^{(k)}`, is `d P / d t = P (L̂ + Ĝ)`.

In all the statements the measure `μ` on the domain is finite and the sets `A_k` are a measurable
partition into sets of positive measure. The motion operators `𝓛_i` are arbitrary linear operators
on functions of the position such that `𝓛_i 1_{A_k}` is `μ`-integrable and
`∫ 𝓛_i 1_{A_k} dμ = 0` (the single-agent motions conserve probability, as in the source's
Fokker–Planck example); these give the diagonal entries `λ_i^{(kk)} = -∑_{l ≠ k} λ_i^{(kl)}`
(Appendix A.2). The first-order adoption rates `γ_{ij}` are `μ`-integrable. The adoption
propensities and the master equation are written for `i ≠ j`.

## References

* S. Winkelmann, J. Zonker, C. Schütte and N. Djurdjevac Conrad, *Mathematical modeling of
  spatio-temporal population dynamics and application to epidemic spreading*, Mathematical
  Biosciences 336 (2021) 108619, doi:10.1016/j.mbs.2021.108619: Section 2.1, Eqs. (1)–(7), and
  Section 2.2, Theorems 1–3 and Eq. (20), with their proofs in Appendix A.2–A.4.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AgentAdoptionGalerkinWanted

open Domains.Biology.Epidemiology.AgentAdoptionGalerkin MeasureTheory Finset

/-- **Projection of the motion operator** (Winkelmann et al., Theorem 1). For a finite measure `μ`,
a measurable partition `A` of the domain into sets of positive measure, linear motion operators
`𝓛_i` such that each `𝓛_i 1_{A_k}` is `μ`-integrable with `∫ 𝓛_i 1_{A_k} dμ = 0` (probability is
conserved; this gives `λ_i^{(kk)} = -∑_{l ≠ k} λ_i^{(kl)}`), and count matrices `N, M` of `n_a`
agents, `⟨Φ_M, 𝓛 Φ_N⟩ / ⟨Φ_N, 1⟩ = L̂_{N M}`, where `L̂_{N M} = λ_i^{(kl)} N_i^{(k)}` for
`M = N + E_i^{(l)} - E_i^{(k)}` with `k ≠ l`, the diagonal entry is
`L̂_{N N} = -∑_i ∑_k ∑_{l ≠ k} λ_i^{(kl)} N_i^{(k)}` and the other entries vanish.

Source: S. Winkelmann, J. Zonker, C. Schütte and N. Djurdjevac Conrad, "Mathematical modeling of
spatio-temporal population dynamics and application to epidemic spreading", Mathematical
Biosciences 336 (2021) 108619, Section 2.2, Theorem 1 and Appendix A.2
(doi:10.1016/j.mbs.2021.108619). -/
theorem_wanted pairing_motionOp_div_eq {𝕏 : Type*} [MeasurableSpace 𝕏] {ns m na : ℕ}
    (μ : Measure 𝕏) [IsFiniteMeasure μ] {A : Fin m → Set 𝕏} (hA : IsPartition μ A)
    (𝓛 : Fin ns → (𝕏 → ℝ) →ₗ[ℝ] (𝕏 → ℝ))
    (hint : ∀ i k, Integrable (𝓛 i ((A k).indicator fun _ => (1 : ℝ))) μ)
    (hcons : ∀ i k, ∫ x, 𝓛 i ((A k).indicator fun _ => (1 : ℝ)) x ∂μ = 0)
    {N M : Counts ns m} (hN : N ∈ states ns m na) (hM : M ∈ states ns m na) :
    pairing μ (ansatz (na := na) A M) (motionOp 𝓛 (ansatz (na := na) A N)) /
        pairing μ (ansatz (na := na) A N) (fun _ => 1) =
      migrationMatrix (migrationRate μ 𝓛 A) N M

/-- **Projection of the first-order adoption operator** (Winkelmann et al., Theorem 2). For a
finite measure `μ`, a measurable partition `A` of the domain into sets of positive measure,
`μ`-integrable adoption rates `γ_{ij}` and count matrices `N, M` of `n_a` agents,
`⟨Φ_M, 𝒢 Φ_N⟩ / ⟨Φ_N, 1⟩ = Ĝ_{N M}`,
where `Ĝ_{N M} = γ_{ij}^{(k)} N_i^{(k)}` for `M = N - E_i^{(k)} + E_j^{(k)}` with `i ≠ j`, the
diagonal entry is `Ĝ_{N N} = -∑_k ∑_{i ≠ j} γ_{ij}^{(k)} N_i^{(k)}` and the other entries
vanish.

Source: S. Winkelmann, J. Zonker, C. Schütte and N. Djurdjevac Conrad, "Mathematical modeling of
spatio-temporal population dynamics and application to epidemic spreading", Mathematical
Biosciences 336 (2021) 108619, Section 2.2, Theorem 2 and Appendix A.3
(doi:10.1016/j.mbs.2021.108619). -/
theorem_wanted pairing_firstOrder_div_eq {𝕏 : Type*} [MeasurableSpace 𝕏] {ns m na : ℕ}
    (μ : Measure 𝕏) [IsFiniteMeasure μ] {A : Fin m → Set 𝕏} (hA : IsPartition μ A)
    (γ : Fin ns → Fin ns → 𝕏 → ℝ) (hγ : ∀ i j, Integrable (γ i j) μ)
    {N M : Counts ns m} (hN : N ∈ states ns m na) (hM : M ∈ states ns m na) :
    pairing μ (ansatz (na := na) A M) (adoptionOp (firstOrderRate γ) (ansatz (na := na) A N)) /
        pairing μ (ansatz (na := na) A N) (fun _ => 1) =
      adoptionMatrix (firstOrderPropensity (firstOrderCoarse μ γ A)) N M

/-- **Projection of the second-order adoption operator** (Winkelmann et al., Theorem 3). For a
finite measure `μ` on a metric domain that is a second-countable Borel space, a measurable
partition `A` of the domain into sets of positive measure, rate constants `c_{ij}`, an interaction
distance `r` and count matrices `N, M` of `n_a` agents, `⟨Φ_M, 𝒢 Φ_N⟩ / ⟨Φ_N, 1⟩ = Ĝ_{N M}`,
where `Ĝ_{N M} = f̂_{ij}^{(k)}(N) + ε_{ij}^{(k)}(N)` for `M = N - E_i^{(k)} + E_j^{(k)}` with
`i ≠ j`, `f̂_{ij}^{(k)}(N) = c_{ij} b_{kk} N_i^{(k)} N_j^{(k)}` and
`ε_{ij}^{(k)}(N) = c_{ij} ∑_{l ≠ k} b_{kl} N_i^{(k)} N_j^{(l)}`, the diagonal entry is
`Ĝ_{N N} = -∑_k ∑_{i ≠ j} (f̂_{ij}^{(k)}(N) + ε_{ij}^{(k)}(N))` and the other entries vanish.

Source: S. Winkelmann, J. Zonker, C. Schütte and N. Djurdjevac Conrad, "Mathematical modeling of
spatio-temporal population dynamics and application to epidemic spreading", Mathematical
Biosciences 336 (2021) 108619, Section 2.2, Theorem 3 and Appendix A.4
(doi:10.1016/j.mbs.2021.108619). -/
theorem_wanted pairing_secondOrder_div_eq {𝕏 : Type*} [MeasurableSpace 𝕏] [PseudoMetricSpace 𝕏]
    [BorelSpace 𝕏] [SecondCountableTopology 𝕏] {ns m na : ℕ}
    (μ : Measure 𝕏) [IsFiniteMeasure μ] {A : Fin m → Set 𝕏} (hA : IsPartition μ A)
    (c : Fin ns → Fin ns → ℝ) (r : ℝ)
    {N M : Counts ns m} (hN : N ∈ states ns m na) (hM : M ∈ states ns m na) :
    pairing μ (ansatz (na := na) A M) (adoptionOp (secondOrderRate c r) (ansatz (na := na) A N)) /
        pairing μ (ansatz (na := na) A N) (fun _ => 1) =
      adoptionMatrix (fun i j k N =>
        withinPropensity c (contactProbability μ r A) i j k N +
          crossPropensity c (contactProbability μ r A) i j k N) N M

/-- **The master equation of the stochastic metapopulation model** (Winkelmann et al., Eq. (20)).
For migration rates `λ_i^{(kl)}`, within-region propensities `f̂_{ij}^{(k)}` and any `P` that
vanishes outside the count matrices of `n_a` agents, the right-hand side of the master equation
at a count matrix `N` is `(P (L̂ + Ĝ))(N)`, the sum of `P(M) (L̂ + Ĝ)_{M N}` over the count
matrices `M` of `n_a` agents.

Source: S. Winkelmann, J. Zonker, C. Schütte and N. Djurdjevac Conrad, "Mathematical modeling of
spatio-temporal population dynamics and application to epidemic spreading", Mathematical
Biosciences 336 (2021) 108619, Section 2.2, Eq. (20) (doi:10.1016/j.mbs.2021.108619). -/
theorem_wanted masterRhs_eq_sum {ns m na : ℕ} (lam : Fin ns → Fin m → Fin m → ℝ)
    (f : Fin ns → Fin ns → Fin m → Counts ns m → ℝ) (P : Counts ns m → ℝ)
    (hP : ∀ N, N ∉ states ns m na → P N = 0) {N : Counts ns m} (hN : N ∈ states ns m na) :
    masterRhs lam f P N =
      ∑ M ∈ states ns m na, P M * (migrationMatrix lam M N + adoptionMatrix f M N)

end WantedExt.Biology.Epidemiology.AgentAdoptionGalerkinWanted
