/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.FineMapping

/-!
# eCAVIAR colocalization posterior probability

For a locus with binary causal configurations, `inclusionProbability` is the
single-study posterior inclusion probability of a variant and `clpp` is the joint
posterior probability that the variant is causal in both studies. Under
independent priors, a joint likelihood that factors into the two single-study
likelihoods, and positive prior-weighted evidence in each study,
`clpp_eq_mul_inclusionProbability` shows the colocalization posterior is the
product of the two single-study inclusion probabilities, so the locus is called
colocalized exactly when some variant's product is above the threshold.

Sources: F. Hormozdiari et al., "Colocalization of GWAS and eQTL signals detects
target genes", American Journal of Human Genetics 99 (2016), 1245–1260, Material
and Methods, Equations 5–8, https://doi.org/10.1016/j.ajhg.2016.10.003.
-/

@[expose] public section

namespace WantedExt.Biology.EcaviarColocalizationWanted

open MathlibExt.Biology.StatisticalGenetics.FineMapping
open scoped NNReal

/-- Posterior inclusion probability, marginalizing over all binary causal configurations.
The prior may assign mass to configurations with several causal variants. -/
noncomputable def inclusionProbability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prior : PriorWeights (ι → Bool)) (likelihood : (ι → Bool) → ℝ≥0) (i : ι) : ℝ :=
  ∑ c, if c i then pip prior (fun d => (likelihood d : ℝ)) c else 0

/-- Joint posterior probability that variant `i` is causal in both studies. -/
noncomputable def clpp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prior : PriorWeights ((ι → Bool) × (ι → Bool)))
    (likelihood : ((ι → Bool) × (ι → Bool)) → ℝ≥0) (i : ι) : ℝ :=
  ∑ c, if c.1 i && c.2 i then pip prior (fun d => (likelihood d : ℝ)) c else 0

-- A posterior restricted to a predicate is its numerator over its evidence.
private theorem sum_ite_pip_eq_div {κ : Type*} [Fintype κ] (w : PriorWeights κ)
    (BF : κ → ℝ) (p : κ → Prop) [DecidablePred p] :
    (∑ c, if p c then pip w BF c else 0) =
      (∑ c, if p c then w c * BF c else 0) / ∑ c, w c * BF c := by
  unfold pip normalizedWeightedEvidence
  have hIf : ∀ c, (if p c then w c * BF c / (∑ k, w k * BF k) else 0) =
      (if p c then w c * BF c else 0) / (∑ k, w k * BF k) := by
    intro c
    by_cases h : p c <;> simp [h]
  simp only [hIf, ← Finset.sum_div Finset.univ]

/-- For independent study samples, independent prior causal configurations, and a joint
likelihood that factors into each study's likelihood, the eCAVIAR colocalization posterior
probability is the product of the two single-study posterior inclusion probabilities.
Independent sampling and dependence only on the study's own configuration are expressed by
`hLikelihood`. The finite locus has arbitrary binary configurations, allowing multiple causal
variants and dependence among variants within either study. Likelihoods are nonnegative, and
only their prior-weighted totals at the observed statistics must be positive, so the
conditional posteriors are defined. A locus is called colocalized when some variant's CLPP
is strictly above the chosen threshold; equivalently, its product of inclusion probabilities
is strictly above that threshold.

Source: F. Hormozdiari et al., "Colocalization of GWAS and eQTL signals detects target genes",
American Journal of Human Genetics 99 (2016), 1245–1260, Material and Methods, Equations 5–8,
https://doi.org/10.1016/j.ajhg.2016.10.003. -/
public theorem clpp_eq_mul_inclusionProbability
    {ι SG SE : Type*} [Fintype ι] [DecidableEq ι]
    (priorG priorE : PriorWeights (ι → Bool))
    (priorJoint : PriorWeights ((ι → Bool) × (ι → Bool)))
    (likelihoodG : SG → (ι → Bool) → ℝ≥0)
    (likelihoodE : SE → (ι → Bool) → ℝ≥0)
    (likelihoodJoint : SG → SE → ((ι → Bool) × (ι → Bool)) → ℝ≥0)
    (sG : SG) (sE : SE) (threshold : ℝ)
    (hPrior : ∀ cG cE, priorJoint (cG, cE) = priorG cG * priorE cE)
    (hLikelihood : ∀ cG cE,
      likelihoodJoint sG sE (cG, cE) = likelihoodG sG cG * likelihoodE sE cE)
    (hEvidenceG : 0 < ∑ c, priorG c * (likelihoodG sG c : ℝ))
    (hEvidenceE : 0 < ∑ c, priorE c * (likelihoodE sE c : ℝ)) :
    (∀ i, clpp priorJoint (likelihoodJoint sG sE) i =
      inclusionProbability priorG (likelihoodG sG) i *
        inclusionProbability priorE (likelihoodE sE) i) ∧
    ((∃ i, threshold < clpp priorJoint (likelihoodJoint sG sE) i) ↔
      ∃ i, threshold < inclusionProbability priorG (likelihoodG sG) i *
        inclusionProbability priorE (likelihoodE sE) i) := by
  have _ := hEvidenceG
  have _ := hEvidenceE
  -- Joint term factors as a product of single-study terms.
  have hTerm : ∀ cG cE,
      priorJoint (cG, cE) * ((likelihoodJoint sG sE (cG, cE) : ℝ≥0) : ℝ) =
        (priorG cG * ((likelihoodG sG cG : ℝ≥0) : ℝ)) *
          (priorE cE * ((likelihoodE sE cE : ℝ≥0) : ℝ)) := by
    intro cG cE
    rw [hPrior, hLikelihood, NNReal.coe_mul]
    ring
  -- Joint evidence is the product of single-study evidences.
  have hEvidenceJoint :
      (∑ c, priorJoint c * ((likelihoodJoint sG sE c : ℝ≥0) : ℝ)) =
        (∑ c, priorG c * ((likelihoodG sG c : ℝ≥0) : ℝ)) *
          (∑ c, priorE c * ((likelihoodE sE c : ℝ≥0) : ℝ)) := by
    rw [Fintype.sum_prod_type]
    simp only [hTerm]
    rw [← Fintype.sum_mul_sum]
  -- Indicator of joint causality factors as a product of indicators.
  have hInd : ∀ (i : ι) (cG cE : ι → Bool),
      (if cG i && cE i then
        priorJoint (cG, cE) * ((likelihoodJoint sG sE (cG, cE) : ℝ≥0) : ℝ) else 0) =
        (if cG i then priorG cG * ((likelihoodG sG cG : ℝ≥0) : ℝ) else 0) *
          (if cE i then priorE cE * ((likelihoodE sE cE : ℝ≥0) : ℝ) else 0) := by
    intro i cG cE
    by_cases hG : cG i <;> by_cases hE : cE i <;> simp [hG, hE, hTerm cG cE]
  -- Joint numerator sum factors.
  have hNum : ∀ i : ι,
      (∑ c, if c.1 i && c.2 i then
        priorJoint c * ((likelihoodJoint sG sE c : ℝ≥0) : ℝ) else 0) =
        (∑ c, if c i then priorG c * ((likelihoodG sG c : ℝ≥0) : ℝ) else 0) *
          (∑ c, if c i then priorE c * ((likelihoodE sE c : ℝ≥0) : ℝ) else 0) := by
    intro i
    have hEq : (∑ c : (ι → Bool) × (ι → Bool), if c.1 i && c.2 i then
          priorJoint c * ((likelihoodJoint sG sE c : ℝ≥0) : ℝ) else 0) =
        ∑ cG, ∑ cE, (if cG i then priorG cG * ((likelihoodG sG cG : ℝ≥0) : ℝ) else 0) *
          (if cE i then priorE cE * ((likelihoodE sE cE : ℝ≥0) : ℝ) else 0) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro cG _
      apply Finset.sum_congr rfl
      intro cE _
      exact hInd i cG cE
    rw [hEq, ← Fintype.sum_mul_sum]
  -- The joint posterior is its numerator over its evidence.
  have hClpp : ∀ i : ι, clpp priorJoint (likelihoodJoint sG sE) i =
      (∑ c, if c.1 i && c.2 i then
        priorJoint c * ((likelihoodJoint sG sE c : ℝ≥0) : ℝ) else 0) /
        (∑ c, priorJoint c * ((likelihoodJoint sG sE c : ℝ≥0) : ℝ)) := by
    intro i
    unfold clpp
    exact sum_ite_pip_eq_div _ _ _
  -- Each single-study posterior is its numerator over its evidence.
  have hIncG : ∀ i : ι, inclusionProbability priorG (likelihoodG sG) i =
      (∑ c, if c i then priorG c * ((likelihoodG sG c : ℝ≥0) : ℝ) else 0) /
        (∑ c, priorG c * ((likelihoodG sG c : ℝ≥0) : ℝ)) := by
    intro i
    unfold inclusionProbability
    exact sum_ite_pip_eq_div _ _ _
  have hIncE : ∀ i : ι, inclusionProbability priorE (likelihoodE sE) i =
      (∑ c, if c i then priorE c * ((likelihoodE sE c : ℝ≥0) : ℝ) else 0) /
        (∑ c, priorE c * ((likelihoodE sE c : ℝ≥0) : ℝ)) := by
    intro i
    unfold inclusionProbability
    exact sum_ite_pip_eq_div _ _ _
  have hMain : ∀ i, clpp priorJoint (likelihoodJoint sG sE) i =
      inclusionProbability priorG (likelihoodG sG) i *
        inclusionProbability priorE (likelihoodE sE) i := by
    intro i
    rw [hClpp i, hIncG i, hIncE i, hNum i, hEvidenceJoint, div_mul_div_comm]
  refine ⟨hMain, ?_⟩
  constructor
  · rintro ⟨i, hi⟩
    rw [hMain i] at hi
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    rw [← hMain i] at hi
    exact ⟨i, hi⟩

end WantedExt.Biology.EcaviarColocalizationWanted
