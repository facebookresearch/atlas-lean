/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Moments.Variance

/-! # Within-sibship genotype decomposition and direct genetic effects -/

@[expose] public section

namespace WantedExt.Biology.WithinSibshipGenotypeWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The mean allele count `(1/n_i) ∑_j g_ij` of sibship `i`. -/
noncomputable def familyMean {I : Type*} (n : I → ℕ)
    (g : (i : I) → Fin (n i) → ℝ) (i : I) : ℝ :=
  (∑ j, g i j) / n i

/-- The deviation `g_ij - (1/n_i) ∑_j g_ij` of sibling `j`'s allele count from the mean of its
sibship. -/
noncomputable def withinDeviation {I : Type*} (n : I → ℕ)
    (g : (i : I) → Fin (n i) → ℝ) (i : I) (j : Fin (n i)) : ℝ :=
  g i j - familyMean n g i

/-- Residual sum of squares, over all sibships and siblings, of the population regression of the
phenotype `x` on the genotype `g` and the `k` covariates `c`:
`∑_i ∑_j (x_ij - β g_ij - ∑_l γ_l c_ijl)²`. -/
noncomputable def populationLoss {I : Type*} [Fintype I] (n : I → ℕ) (k : ℕ)
    (g x : (i : I) → Fin (n i) → ℝ)
    (c : (i : I) → Fin (n i) → Fin k → ℝ) (β : ℝ) (γ : Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, (x i j - β * g i j - ∑ l, γ l * c i j l) ^ 2

/-- Residual sum of squares, over all sibships and siblings, of the joint within-sibship
regression of the phenotype `x` on the deviation from the sibship mean, the sibship mean and the
`k` covariates `c`: `∑_i ∑_j (x_ij - β_W (g_ij - ḡ_i) - β_F ḡ_i - ∑_l γ_l c_ijl)²`, where `ḡ_i` is
the sibship mean. -/
noncomputable def withinLoss {I : Type*} [Fintype I] (n : I → ℕ) (k : ℕ)
    (g x : (i : I) → Fin (n i) → ℝ)
    (c : (i : I) → Fin (n i) → Fin k → ℝ)
    (βW βF : ℝ) (γ : Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, (x i j - βW * withinDeviation n g i j - βF * familyMean n g i -
    ∑ l, γ l * c i j l) ^ 2

/-- **Within-sibship decomposition and direct genetic effects.** Within-sibship centering,
fixed-effects least-squares identification, and the direct-effect interpretation of
within-sibship regression. Each family contains at least two full siblings,
with allele counts in `Fin 3`. Coefficients minimize squared error; they are not defined by
the asserted ratio. Divided coefficient formulas require nonzero within-family variation.

Mendelian segregation is expressed by the joint conditional Bernoulli law of the paternal and
maternal transmitted alleles of all siblings, given their shared parental genotypes. Its product
form records conditional independence of transmissions. Conditional-expectation identities hold
almost everywhere on an arbitrary probability space. Orthogonality to an arbitrary square-integrable
family-level variable is stated for the pooled sibling score. Individual orthogonality to a
square-integrable family confounder, measurable with respect to pre-segregation family information
containing the parental genotypes, is additionally stated when transmission success probabilities
remain Mendelian conditional on that information. Each deviation is uncorrelated with every
parental-genotype function.

The causal refinement uses an additive potential-phenotype model: changing an individual's
allele count while fixing the other inputs has direct effect `βD` per allele. Finite second
moments and explicit orthogonality of the adjustment covariates and residual error to the
pooled within-sibship score are required for the population regression interpretation.
These regression exogeneity conditions are separate from parental conditional centering.
The same covariates occur in both regression designs.
Population-stratification, assortative-mating, and parental indirect contributions are shared
by siblings and disappear from the within coefficient. A sibling-specific indirect
contribution remains explicitly; if it is `θ` times the sum of the other siblings' allele
counts, the coefficient is `βD - θ`. This is an instance of the general sibling contribution.

Source: L. J. Howe, M. G. Nivard, T. T. Morris, et al., "Within-sibship genome-wide association
analyses decrease bias in estimates of direct genetic effects", Nature Genetics (2022),
https://doi.org/10.1038/s41588-022-01062-7. -/
public theorem_wanted withinSibship_decomposition_and_direct_effects
    (I : Type*) [Fintype I] (n : I → ℕ) (hsize : ∀ i, 2 ≤ n i) :
    (∀ (G : (i : I) → Fin (n i) → Fin 3),
      let g : (i : I) → Fin (n i) → ℝ := fun i j => (G i j).val
      (∀ i, ∑ j, withinDeviation n g i j = 0) ∧
      (∀ f : I → ℝ, ∑ i, ∑ j, withinDeviation n g i j * f i = 0) ∧
      (∀ (x : (i : I) → Fin (n i) → ℝ) (βW βF : ℝ)
        (hFit : ∀ bW bF : ℝ,
          withinLoss n 0 g x (fun _ _ _ => 0) βW βF (fun _ => 0) ≤
            withinLoss n 0 g x (fun _ _ _ => 0) bW bF (fun _ => 0))
        (hVariation : (∑ i, ∑ j, withinDeviation n g i j ^ 2) ≠ 0),
        βW = (∑ i, ∑ j, withinDeviation n g i j * x i j) /
          (∑ i, ∑ j, withinDeviation n g i j ^ 2) ∧
        (∀ (βFE : ℝ) (a : I → ℝ)
          (hFixedEffects : ∀ (b : ℝ) (f : I → ℝ),
            (∑ i, ∑ j, (x i j - βFE * g i j - a i) ^ 2) ≤
              ∑ i, ∑ j, (x i j - b * g i j - f i) ^ 2),
          βW = βFE))) ∧
    (∀ (Ω : Type*) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ]
      (G : (i : I) → Fin (n i) → Ω → Fin 3)
      (GP GM : I → Ω → Fin 3)
      (TP TM : (i : I) → Fin (n i) → Ω → Bool),
      let g : Ω → (i : I) → Fin (n i) → ℝ := fun ω i j => (G i j ω).val
      let d : (i : I) → Fin (n i) → Ω → ℝ :=
        fun i j ω => withinDeviation n (g ω) i j
      let mP : I → MeasurableSpace Ω := fun i =>
        MeasurableSpace.comap (fun ω => (GP i ω, GM i ω)) inferInstance
      ∀ (hG : ∀ i j, Measurable (G i j))
        (hParents : ∀ i, Measurable (GP i) ∧ Measurable (GM i))
        (hTransmission : ∀ i j, Measurable (TP i j) ∧ Measurable (TM i j))
        (hAlleleCount : ∀ i j ω, g ω i j = (if TP i j ω then (1 : ℝ) else 0) +
          (if TM i j ω then (1 : ℝ) else 0))
        (hSegregation : ∀ i (s : Finset (Fin (n i) × Bool))
          (b : Fin (n i) × Bool → Bool),
          μ[(fun ω => if ∀ a ∈ s,
            (if a.2 then TP i a.1 ω else TM i a.1 ω) = b a then (1 : ℝ) else 0) |
            mP i] =ᵐ[μ]
          (fun ω => ∏ a ∈ s,
            let p : ℝ := (if a.2 then GP i ω else GM i ω).val / (2 : ℝ)
            if b a then p else 1 - p)),
      (∀ i j,
        (μ[(fun ω => g ω i j) | mP i] =ᵐ[μ]
          (fun ω => ((GP i ω).val + (GM i ω).val : ℝ) / 2)) ∧
        (μ[d i j | mP i] =ᵐ[μ] 0) ∧
        (∀ f : Fin 3 × Fin 3 → ℝ,
          cov[d i j, (fun ω => f (GP i ω, GM i ω)); μ] = 0)) ∧
      (∀ (f : I → Ω → ℝ) (hMoments : ∀ i, MemLp (f i) 2 μ),
        ∑ i, ∑ j, cov[d i j, f i; μ] = 0) ∧
      (∀ (i : I) (mF : MeasurableSpace Ω)
        (hParentInfo : mP i ≤ mF) (hFamilyInfo : mF ≤ mΩ)
        (hBackgroundSegregation : ∀ j,
          μ[(fun ω => if TP i j ω then (1 : ℝ) else 0) | mF] =ᵐ[μ]
            (fun ω => (GP i ω).val / (2 : ℝ)) ∧
          μ[(fun ω => if TM i j ω then (1 : ℝ) else 0) | mF] =ᵐ[μ]
            (fun ω => (GM i ω).val / (2 : ℝ))),
        (∀ j, μ[d i j | mF] =ᵐ[μ] 0) ∧
        (∀ (j : Fin (n i)) (f : Ω → ℝ)
          (hMeasurable : Measurable[mF] f) (hMoments : MemLp f 2 μ),
          cov[d i j, f; μ] = 0)) ∧
      (∀ (k : ℕ) (C : (i : I) → Fin (n i) → Fin k → Ω → ℝ)
        (X S ε : (i : I) → Fin (n i) → Ω → ℝ)
        (potentialX : (i : I) → Fin (n i) → Fin 3 → Ω → ℝ)
        (stratification assortment parental : I → Ω → ℝ)
        (βD : ℝ) (γD : Fin k → ℝ),
        let V : ℝ := ∑ i, ∑ j, ∫ ω, d i j ω ^ 2 ∂μ
        let L : ℝ → ℝ → (Fin k → ℝ) → ℝ := fun bW bF γ =>
          ∫ ω, withinLoss n k (g ω) (fun i j => X i j ω)
            (fun i j l => C i j l ω) bW bF γ ∂μ
        ∀ (hCovariates : ∀ i j l, MemLp (C i j l) 2 μ)
          (hCovariateExogeneity : ∀ l, (∑ i, ∑ j, ∫ ω, d i j ω * C i j l ω ∂μ) = 0)
          (hMoments : ∀ i j, MemLp (X i j) 2 μ ∧
            MemLp (S i j) 2 μ ∧ MemLp (ε i j) 2 μ)
          (hFamily : ∀ i, MemLp (stratification i) 2 μ ∧
            MemLp (assortment i) 2 μ ∧ MemLp (parental i) 2 μ)
          (hObserved : ∀ i j, X i j =ᵐ[μ] (fun ω => potentialX i j (G i j ω) ω))
          (hStructural : ∀ i j a, potentialX i j a =ᵐ[μ] (fun ω => βD * (a.val : ℝ) +
            (∑ l, γD l * C i j l ω) + stratification i ω + assortment i ω +
            parental i ω + S i j ω + ε i j ω))
          (hError : (∑ i, ∑ j, ∫ ω, d i j ω * ε i j ω ∂μ) = 0),
        (∀ i j a b, (fun ω => potentialX i j a ω - potentialX i j b ω) =ᵐ[μ]
          (fun _ => βD * ((a.val : ℝ) - (b.val : ℝ)))) ∧
        (∀ (βW βF : ℝ) (γ : Fin k → ℝ)
          (hFitPopulation : ∀ (bW bF : ℝ) (c : Fin k → ℝ), L βW βF γ ≤ L bW bF c)
          (hVariance : V ≠ 0),
          βW = βD + (∑ i, ∑ j, ∫ ω, d i j ω * S i j ω ∂μ) / V ∧
          ((∑ i, ∑ j, ∫ ω, d i j ω * S i j ω ∂μ) = 0 → βW = βD) ∧
          (∀ θ : ℝ,
            (∀ i j, S i j =ᵐ[μ] (fun ω => θ * ((∑ l, g ω i l) - g ω i j))) →
            βW = βD - θ))))

end WantedExt.Biology.WithinSibshipGenotypeWanted
