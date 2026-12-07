/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.MutationPairwise
public import MathlibExt.Analysis.SpecialFunctions.IntegralInvAddMulCos
public import MathlibExt.Probability.BranchingProcess.FellerDiffusion
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace WantedExt.Biology.StepwiseMutationIdentityWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The integer state of lineage `i`, starting from ancestral state `a` and taking
its first `K i` mutation steps. -/
def geneState (a : ℤ) (K : Fin 2 → ℕ) (ξ : Fin 2 × ℕ → ℤ) (i : Fin 2) : ℤ :=
  a + ∑ j ∈ Finset.range (K i), ξ (i, j)

/-- **Identity in state of two genes under the stepwise mutation model.** For `θ > 0`,
let `T` have the rate-one exponential law. Given `T`, the two mutation counts are independent
Poisson variables with mean `θ T / 2` each. All mutation steps are mutually independent,
independent of the joint tuple `(T, K)`, and take integer values `+1` and `-1` with probability
`1/2` each. Starting from any common ancestral integer state `a`, the probability that the two
gene states agree is both
`(1 / π) * ∫ ω in 0..π, 1 / (1 + θ * (1 - cos ω))` and `1 / sqrt (1 + 2 * θ)`.

`HasLaw` and `HasCondDistrib` include almost-everywhere measurability of the random variables.
For a pair in the Kingman genealogy, the hypothesis on `T` is supplied by
`MathlibExt.Biology.PopulationGenetics.Coalescent.hasLaw_pairCoalTime_kingmanGenealogyMeasure`.
The cosine integral and exponential Laplace transform are available as
`MathlibExt.Analysis.SpecialFunctions.IntegralInvAddMulCosWanted.integral_one_div_add_mul_cos_eq`
and `MathlibExt.Probability.FellerBranchingDiffusion.lintegral_exp_neg_mul_erlang`.

Sources: T. Ohta and M. Kimura, "A model of mutation appropriate to estimate the number of
electrophoretically detectable alleles in a finite population", Genet. Res. 22 (1973),
201–204, pp. 201–203, https://doi.org/10.1017/S0016672300012994; M. Kimmel et al.,
"Signatures of population expansion in microsatellite repeat data", Genetics 148 (1998),
1921–1930, equations (6)–(13) and Appendix, https://doi.org/10.1093/genetics/148.4.1921.
The evaluation of the displayed integral is included in the statement. -/
theorem_wanted identity_in_state_stepwise_mutation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (hθ : 0 < θ)
    (T : Ω → ℝ) (K : Ω → Fin 2 → ℕ) (ξ : Ω → Fin 2 × ℕ → ℤ) (a : ℤ)
    (hT : HasLaw T (expMeasure 1) P)
    (hK : HasCondDistrib K T
      ((piPoissonKernel (Fin 2)).comap
        (fun t : ℝ => fun _ : Fin 2 => Real.toNNReal (θ * t / 2)) (by fun_prop)) P)
    (hξ : ∀ j : Fin 2 × ℕ,
      HasLaw (fun ω => ξ ω j) (bernoulliMeasure (1 : ℤ) (-1) ⟨1 / 2, by norm_num⟩) P)
    (hξ_indep : iIndepFun (fun j ω => ξ ω j) P)
    (hξ_TK : IndepFun ξ (fun ω => (T ω, K ω)) P) :
    P.real {ω | geneState a (K ω) (ξ ω) 0 = geneState a (K ω) (ξ ω) 1} =
        (1 / Real.pi) * (∫ ω in 0..Real.pi, 1 / (1 + θ * (1 - Real.cos ω))) ∧
      (1 / Real.pi) * (∫ ω in 0..Real.pi, 1 / (1 + θ * (1 - Real.cos ω))) =
        1 / Real.sqrt (1 + 2 * θ)

end WantedExt.Biology.StepwiseMutationIdentityWanted
