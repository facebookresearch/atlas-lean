/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.HaldaneDigitalTwin
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# External confounders in parent-conditioned genetic tests

This module states the transfer from a test valid under the parent-conditioned local null to
validity under the stronger null that also conditions on an external confounder.

## References

S. Bates, M. Sesia, C. Sabatti and E. Candès, “Causal inference in genetic trio studies”,
Proceedings of the National Academy of Sciences 117(39) (2020), 24117–24126, Definition 1
(Eq. 7), Theorem 2 (Eq. 8), and “Connection to Structural Equation Modeling”,
https://doi.org/10.1073/pnas.2007743117, PMCID PMC7533659.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MultipleTesting
open scoped ENNReal ProbabilityTheory

namespace WantedExt.Biology.HaldaneDigitalTwin

/-- **Parent conditioning accounts for an external confounder.** Let `X` be offspring
haplotypes, `A` the parental haplotypes, `Y` the phenotype and `Z` a possible confounder.
The two Markov kernels are regular conditional laws of `(X, Y)`, first given
`(A, X_{-g})` and then given `((A, X_{-g}), Z)`. Here `X_{-g}` is represented by the
canonical retained-allele encoding `outside` from the Haldane digital-twin model.

The equality `h_external` is Definition 1, Eq. 7: the conditional law of `X` given `(A, Z)`
is the conditional law given `A`, pulled back along the first projection, so it does not vary
with `Z`. The kernel independence `h_strong_null` is the stronger null in Eq. 8,
`Y ⟂ X_g | (X_{-g}, A, Z)`. If `pValue` is valid whenever the parent-conditioned local null
`Y ⟂ X_g | (X_{-g}, A)` holds, then it remains a valid p-value under that stronger null.

This is the statistical content of the source's causal interpretation. The further conclusion
that rejection identifies a causal variant uses the source's structural-equation assumptions:
`A` causes `X` and not conversely, `X` may cause `Y` and not conversely, and `Z` may affect
`A` and `Y` but, as an external confounder, does not affect transmission from `A` to `X`.
That causal conclusion is not asserted without those assumptions. Conditioning on `outside`
localizes the null to `g`; a whole-chromosome transmission-disequilibrium test does not provide
that localization when long-range linkage disequilibrium remains. The declaration is for the
trio model; the source separately gives a fixed-unobserved-parent-haplotype analogue for duos.

Source: S. Bates, M. Sesia, C. Sabatti and E. Candès, “Causal inference in genetic trio
studies”, PNAS 117(39) (2020), 24117–24126, Definition 1 (Eq. 7), Theorem 2 (Eq. 8),
“Connection to Structural Equation Modeling”, “Parent–Offspring Duos and Other Pedigrees”,
and “Linkage Disequilibrium in the Trio Design”,
https://doi.org/10.1073/pnas.2007743117. -/
public theorem_wanted isValidPValue_of_externalConfounder
    (n c : ℕ) (p : Fin c → ℕ) (g : Finset (Sites c p))
    {Ω Φ Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Φ] [MeasurableSpace Ψ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Parents n c p) (X : Ω → Haplotypes n c p)
    (Y : Ω → Φ) (Z : Ω → Ψ)
    (κParent : Kernel (Parents n c p × Haplotypes n c p) (Haplotypes n c p × Φ))
    (κConfounder : Kernel ((Parents n c p × Haplotypes n c p) × Ψ)
      (Haplotypes n c p × Φ))
    [IsMarkovKernel κParent] [IsMarkovKernel κConfounder]
    (h_parent_law : HasCondDistrib (fun ω => (X ω, Y ω))
      (fun ω => (A ω, outside n c p g (X ω))) κParent μ)
    (h_confounder_law : HasCondDistrib (fun ω => (X ω, Y ω))
      (fun ω => ((A ω, outside n c p g (X ω)), Z ω)) κConfounder μ)
    (h_external : condDistrib X (fun ω => (A ω, Z ω)) μ
      =ᵐ[μ.map fun ω => (A ω, Z ω)]
        (condDistrib X A μ).comap
          (fun az : Parents n c p × Ψ => az.1) (by fun_prop))
    (h_strong_null : ProbabilityTheory.Kernel.IndepFun Prod.fst Prod.snd κConfounder
      (μ.map fun ω => ((A ω, outside n c p g (X ω)), Z ω)))
    (pValue : Ω → ℝ)
    (h_valid : ProbabilityTheory.Kernel.IndepFun Prod.fst Prod.snd κParent
        (μ.map fun ω => (A ω, outside n c p g (X ω))) →
      IsValidPValue μ pValue) :
    IsValidPValue μ pValue

end WantedExt.Biology.HaldaneDigitalTwin
