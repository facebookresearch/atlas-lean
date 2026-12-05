/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.ContinuousState

/-!
# TMRCA and the bottleneck at the MRCA of a stationary CB population

The theorem uses the Poisson clan representation (Chen–Delmas, (13)–(16)), with the CB path
laws as input. The canonical excursion measure is carried by nonzero paths. The Poisson
hypothesis specifies the point process, not the genealogy's law.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

open MathlibExt.Probability.ContinuousStateBranching

namespace WantedExt.Biology.PopulationGenetics.Coalescent

/-- **TMRCA and the bottleneck at the MRCA of a stationary CB population.** Assume Grey's
strong extinction condition (A1) and the logarithmic moment condition (A2). In the Poisson
clan representation, let `Z` be total population mass and let `A` be the age of the unique
oldest clan alive at time zero. Let `ZA` be the mass just before that clan's birth (the mass
of strictly older clans at that time), `ZI` the present mass contributed by younger clans,
and `ZO` the present mass of the oldest living clan. For nonnegative `l`, `γ`, `η`, the law of
`A` weighted by `exp(-l ZA - γ ZI - η ZO)` has density on positive times

`[F(c(t)) - F(u(η,t))] exp(-∫₀ᵗ F(u(γ,s)) ds - ∫₀^∞ F(u(l+c(t),s)) ds)`,

where `u` is the branching Laplace flow, `c` its extinction exponent, and `F = ψ' - ψ'(0)`.
The density is zero off positive times. In particular:

* The CDF of `A` at `t ≥ 0` is `E[exp(-c(t) Z₀)] = exp(-∫ₜ^∞ F(c(s)) ds)`; its density is
  obtained by setting all three Laplace parameters to zero.
* There is a regular conditional law of `(ZA, ZI, ZO)` given `A` in which the three coordinates
  are independent for each `t > 0`. The `ZA` marginal there is the law of `Z₀` tilted by
  `exp(-c(t) Z₀)` and normalized, and has mean `F(c(t)) / ψ(c(t))`.
* For every `t ≥ 0` the chosen conditional `ZA` distribution is stochastically smaller than
  the law of `Z₀`, as is the unconditional law of `ZA`. The conditional mean is at most
  `E[Z₀]` for positive times, hence almost surely. Almost surely the stationary mass is finite
  at every time, but its expectation `ψ''(0+)/ψ'(0)` need not be finite.

At time zero `c(0) = ∞`: the CDF is zero there, and conditioning there is only a choice of
version. The mean and tilt formulas use `c(t) ∈ (0,∞)` for positive times only. The real-valued
age uses `toReal` on the extended supremum of living ages, which is positive and finite almost
surely. Integrals of nonnegative quantities are extended Lebesgue integrals, with
`exp(-∞) = 0`.

Source: Y.-T. Chen and J.-F. Delmas, *Smaller population size at the MRCA time for stationary
branching processes*, Ann. Probab. 40 (2012), 2034–2068, arXiv:1009.0814, Theorem 4.1,
Corollaries 4.2–4.4 and Proposition 4.5; stationary mean from Corollary 3.9. -/
theorem_wanted stationary_mrca_bottleneck {Path Ω : Type*}
    [MeasurableSpace Path] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Mechanism} (hGrey : B.StrongExtinction) (hLog : B.LogMoment)
    {U : LaplaceFlow B} {C : PathLaws U Path} (cloud : ClanCloud C P) :
    let Z := populationMass C.toMassPaths cloud.birth cloud.mark
    let age := oldestAge C.toMassPaths cloud.birth cloud.mark
    let A := fun ω => (age ω).toReal
    let ZA := fun ω => olderMass C.toMassPaths cloud.birth cloud.mark (A ω) ω
    let ZI := fun ω => youngerMass C.toMassPaths cloud.birth cloud.mark (A ω) ω
    let ZO := fun ω => sameAgeMass C.toMassPaths cloud.birth cloud.mark (A ω) ω
    let c := U.extinction
    let F := B.immigration
    let LT := fun (q : ℝ≥0∞) => ∫⁻ ω, expNeg (q * Z 0 ω) ∂P
    let mean := B.secondMoment / (B.drift : ℝ≥0∞)
    let density := fun (l γ η : ℝ≥0) (t : ℝ) =>
      if 0 < t then
        (F (c t).toReal - F (U.u η t.toNNReal)) * expNeg
          ((∫⁻ s in Ioo (0 : ℝ) t, F (U.u γ s.toNNReal)) +
            ∫⁻ s in Ioi (0 : ℝ), F (U.u (l + (c t).toNNReal) s.toNNReal))
      else 0
    (∀ᵐ ω ∂P, 0 < age ω ∧ age ω < ∞ ∧ ZA ω < ∞ ∧ Z 0 ω = ZI ω + ZO ω ∧
      Filter.Tendsto (fun t => Z t ω) (nhdsWithin (-A ω) (Iio (-A ω))) (nhds (ZA ω)) ∧
      ∃! i : ℕ, cloud.birth i ω = -A ω ∧ 0 < C.mass (A ω) (cloud.mark i ω)) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ, Z t ω < ∞) ∧
    (∀ t : ℝ, (∫⁻ ω, Z t ω ∂P) = mean) ∧
    c 0 = ∞ ∧
    (∀ t : ℝ, 0 < t → 0 < c t ∧ c t < ∞ ∧
      (∫⁻ v in Ioi (c t).toReal, (ENNReal.ofReal (B.psi v))⁻¹) = ENNReal.ofReal t) ∧
    (∀ l γ η : ℝ≥0,
      (P.withDensity (fun ω => expNeg ((l : ℝ≥0∞) * ZA ω + (γ : ℝ≥0∞) * ZI ω +
        (η : ℝ≥0∞) * ZO ω))).map A = volume.withDensity (density l γ η)) ∧
    (∀ t : ℝ, 0 ≤ t → P {ω | A ω ≤ t} = LT (c t) ∧
      LT (c t) = expNeg (∫⁻ s in Ioi t, F ((c s).toReal))) ∧
    P.map A = volume.withDensity (density 0 0 0) ∧
    (∃ K : ProbabilityTheory.Kernel ℝ (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞),
      ProbabilityTheory.IsMarkovKernel K ∧
      (P.map A).compProd K = P.map (fun ω => (A ω, ZA ω, ZI ω, ZO ω)) ∧
      (∀ t : ℝ, 0 < t →
        K t = ((K t).map Prod.fst).prod
          (((K t).map fun z => z.2.1).prod ((K t).map fun z => z.2.2)) ∧
        (K t).map Prod.fst = (LT (c t))⁻¹ •
          (P.map (Z 0)).withDensity (fun z => expNeg (c t * z)) ∧
        (∫⁻ z, z.1 ∂K t) = F (c t).toReal / ENNReal.ofReal (B.psi (c t).toReal) ∧
        (∫⁻ z, z.1 ∂K t) ≤ mean) ∧
      (∀ (t : ℝ) (z : ℝ≥0), 0 ≤ t → P {ω | Z 0 ω ≤ (z : ℝ≥0∞)} ≤
        K t {x | x.1 ≤ (z : ℝ≥0∞)})) ∧
    (∀ z : ℝ≥0, P {ω | Z 0 ω ≤ (z : ℝ≥0∞)} ≤ P {ω | ZA ω ≤ (z : ℝ≥0∞)})

end WantedExt.Biology.PopulationGenetics.Coalescent
