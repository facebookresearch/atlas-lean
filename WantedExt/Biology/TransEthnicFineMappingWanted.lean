/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.FineMapping
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.CondDistrib

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Biology.StatisticalGenetics.FineMapping

open MeasureTheory ProbabilityTheory Matrix WithLp MetaMathlibExt
open scoped NNReal ENNReal

/-- The population-specific Gaussian mean for a shared binary causal configuration: for an LD
matrix `S`, a vector `ncp` of non-centrality parameters and a causal configuration `c` on `M`
SNPs, the vector `S (ncp ∘ 1_c)`, whose `j`-th entry is `∑ k, S j k * ncp k * [c k]`
(Kichaev and Pasaniuc 2015, Equation 3). -/
noncomputable def transEthnicMean (M : ℕ) (S : Matrix (Fin M) (Fin M) ℝ)
    (ncp : Fin M → ℝ) (c : Fin M → Bool) : EuclideanSpace ℝ (Fin M) :=
  toLp 2 (S *ᵥ fun j => ncp j * if c j then 1 else 0)

/-- Conditional evidence from independent populations at one locus: for LD matrices `S p`,
non-centrality vectors `ncp p` and observed Z-score vectors `z p` of the populations `p < P`, and
one causal configuration `c` shared by all populations, the product over `p` of the multivariate
normal density formula `multivariateGaussianPDFReal` with mean `transEthnicMean M (S p) (ncp p) c`
and covariance `S p`, evaluated at `z p` (a density when `S p` is positive definite)
(Kichaev and Pasaniuc 2015, Equations 4 and 6). -/
noncomputable def transEthnicEvidence (M P : ℕ)
    (S : Fin P → Matrix (Fin M) (Fin M) ℝ) (ncp : Fin P → Fin M → ℝ)
    (z : Fin P → EuclideanSpace ℝ (Fin M)) (c : Fin M → Bool) : ℝ :=
  ∏ p, multivariateGaussianPDFReal (transEthnicMean M (S p) (ncp p) c) (S p) (z p)

/-- Trans-ethnic fine-mapping with a shared causal configuration and a logistic annotation
prior. For finitely many loci, populations and SNPs, positive-definite LD correlation matrices,
population-specific effects and a positive residual standard deviation, the model admits
normalized configuration priors and joint probability laws with NCPs
`β * sqrt (Var(G) * N) / σe`. Conditional on the shared configuration, populations are independent
Gaussians with mean `Σ (λ ∘ C)` and covariance `Σ`. SNP prior indicators are independent
Bernoulli variables with probabilities `sigmoid (γ · A)`.

The product law of independent loci has the stated mixture likelihood as its Lebesgue density.
Bayes' configuration posterior is the normalized product of population densities and prior
weights, expressed using `pip`; each SNP inclusion probability is its marginal over all
configurations containing that SNP. The normalization is strictly positive. The source does not
state this positivity. Regular conditional probabilities are identified almost everywhere under the
observation law, as required for conditioning on continuously distributed Z-scores. SNP counts may
vary by locus; no restriction on the number of causal SNPs or equality of population effects is
imposed.

Source: G. Kichaev and B. Pasaniuc, "Leveraging Functional-Annotation Data in Trans-ethnic
Fine-Mapping Studies", American Journal of Human Genetics 97 (2015), 260–271, Material and
Methods, Equations 1–11, https://doi.org/10.1016/j.ajhg.2015.06.007. -/
theorem_wanted transEthnicFineMapping (L P D : ℕ) (M : Fin L → ℕ)
    (S : (l : Fin L) → Fin P → Matrix (Fin (M l)) (Fin (M l)) ℝ)
    (hS : ∀ l p, (S l p).PosDef) (hCorrelation : ∀ l p j, S l p j j = 1)
    (β : (l : Fin L) → Fin P → Fin (M l) → ℝ)
    (genotypeVariance : (l : Fin L) → Fin P → Fin (M l) → ℝ≥0)
    (N : Fin P → ℕ) (σe : ℝ) (hσe : 0 < σe)
    (A : (l : Fin L) → Fin (M l) → Fin D → ℝ) (γ : Fin D → ℝ) :
    let ncp : (l : Fin L) → Fin P → Fin (M l) → ℝ :=
      fun l p j => β l p j * Real.sqrt (genotypeVariance l p j * (N p : ℝ)) / σe
    let π : (l : Fin L) → Fin (M l) → ℝ := fun l j => Real.sigmoid (γ ⬝ᵥ A l j)
    ∃ (w : (l : Fin L) → PriorWeights (Fin (M l) → Bool))
      (μ : (l : Fin L) → ProbabilityMeasure
        ((Fin (M l) → Bool) × (Fin P → EuclideanSpace ℝ (Fin (M l))))),
      (∀ l c, w l c =
        ∏ j, (π l j) ^ (c j).toNat * (1 - π l j) ^ (1 - (c j).toNat)) ∧
      (∀ l, (μ l).toMeasure =
        ∑ c, ENNReal.ofReal (w l c) •
          (Measure.dirac c).prod (Measure.pi fun p =>
            multivariateGaussian (transEthnicMean (M l) (S l p) (ncp l p) c) (S l p))) ∧
      (∀ l c p, condDistrib (fun x => x.2 p) Prod.fst (μ l).toMeasure c =
        multivariateGaussian (transEthnicMean (M l) (S l p) (ncp l p) c) (S l p)) ∧
      (∀ l, (μ l).toMeasure.map Prod.fst =
        Measure.pi fun j => bernoulliMeasure true false (unitInterval.sigmoid (γ ⬝ᵥ A l j))) ∧
      (Measure.pi (fun l => (μ l).toMeasure.map Prod.snd) =
        Measure.withDensity (Measure.pi fun l =>
          Measure.pi fun _ : Fin P => (volume : Measure (EuclideanSpace ℝ (Fin (M l)))))
          (fun z => ENNReal.ofReal
            (∏ l, ∑ c, transEthnicEvidence (M l) P (S l) (ncp l) (z l) c * w l c))) ∧
      (∀ l z, 0 < ∑ c, w l c * transEthnicEvidence (M l) P (S l) (ncp l) z c) ∧
      (∀ l, ∀ᵐ z ∂(μ l).toMeasure.map Prod.snd,
        (∀ c, (condDistrib Prod.fst Prod.snd (μ l).toMeasure z {c}).toReal =
          pip (w l) (transEthnicEvidence (M l) P (S l) (ncp l) z) c) ∧
        (∀ j, (condDistrib Prod.fst Prod.snd (μ l).toMeasure z {c | c j = true}).toReal =
          ∑ c ∈ Finset.univ.filter (fun c => c j = true),
            pip (w l) (transEthnicEvidence (M l) P (S l) (ncp l) z) c))

end MathlibExt.Biology.StatisticalGenetics.FineMapping
