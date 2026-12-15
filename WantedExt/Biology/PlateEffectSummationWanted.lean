/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.PlateEffects
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.HasLaw

@[expose] public section

namespace WantedExt.Biology.PlateEffectSummationWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.Omics.PlateEffects
open scoped BigOperators Topology

/-- **Conditionally i.i.d. negative-binomial counts.** For a probability measure $P$, real
functions $d$ (the plate effect) and $a$ of the outcome, real-valued counts $Y_j$ of cells $j$, a
finite set $s$ of cells and a real $\varphi$: for $P$-almost every outcome $\omega$, under the
conditional law given $d$, the counts $Y_j$ for $j \in s$ are independent and each has the
negative-binomial law with size $\varphi^{-1}$ and mean $a(\omega)$, with its natural-valued
counts mapped to the reals. For $\varphi > 0$ and $a(\omega) \ge 0$ this is the negative-binomial
law with mean $a(\omega)$ and dispersion $\varphi$; for $\varphi = 0$ the size $\varphi^{-1} = 0$
gives the point mass at $0$. -/
def ConditionalIIDNegBinomial {Ω J : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (d a : Ω → ℝ) (Y : J → Ω → ℝ)
    (s : Finset J) (φ : ℝ) : Prop :=
  ∀ᵐ ω ∂P,
    iIndepFun (fun j : s => Y j) (condExpKernel P (MeasurableSpace.comap d inferInstance) ω) ∧
    ∀ j : s, HasLaw (Y j)
      (Measure.map (fun l : ℕ => (l : ℝ)) (negBinomialMeasure φ⁻¹ (a ω)))
      (condExpKernel P (MeasurableSpace.comap d inferInstance) ω)

/-- With plate effects of common variance $v > 0$ and positive gene means $\mu_{ig} > 0$ (the
expected count of gene $i$ in group $g$), these effects induce positive within-plate covariance
and invalidate independent-cell variance estimates. Summing cells gives independent plate
replicates with mean $n \mu_{ig}$ and preserves the normalized expression contrast and its null
hypothesis. Conditionally i.i.d. negative-binomial counts of mean $a$ and dispersion
$\varphi > 0$ have conditional variance of the sum, given the plate effect, $n a + n \varphi a^2$
and squared coefficient of variation $\frac{1}{n a} + \frac{\varphi}{n}$, tending to zero.
Unequal effects of two expressed genes cannot both be removed by one factor for their cell.

The gene, group, cell and plate index sets are finite. Each group has a nonempty cell set,
so it has a nonempty plate for the null equivalence. Cells of group $g$ are indexed by a set
$J_g$, allowing different numbers of cells in different groups. With plate membership
$p_g : J_g \to K$ ($K$ the set of plates), the number $n$ on plate $k$ is the number of cells
$j \in J_g$ with $p_g(j) = k$. Counts are natural numbers almost surely. The plate-effect model
`IsPlateEffectModel` supplies the positive, mean-one effects, their independence and finite
second moments, and the conditional first and second moments. Conditioning is on all latent
effects, and the counts are also conditionally independent across genes, groups and cells.
Independent plate-generating noise $U_{gk}$ (one random variable for each group $g$ and plate
$k$, measurable for the ambient σ-algebra) and measurable local count maps $f_{igj}$, with each
count $Y_{igj}$ of gene $i$ in cell $j$ of group $g$ almost surely equal to
$f_{igj}(U_{g, p_g(j)})$, specify independence of the count-generating mechanisms of different
plates, beyond the moment model. Joint independence of the latent plate vectors and cell biases
is explicit. Positive gene means and $v > 0$ are required for strict covariance positivity;
strict underestimation requires two distinct sampled cells on one plate.

The fold change is the logarithm of a ratio of expected normalized counts. Library-size
normalization uses the model's latent bias sum, with integrability of the ratio; arbitrary
estimated library sizes are not specified by this model. The conditional NB clause conditions
on the single plate effect, and its limit is that of the CV formula at fixed conditional mean.
The null is constancy of $\mu_{ig}$ across groups $g$. Real division is totalized at zero;
comparisons of normalized means use nonempty plates, and the NB clause uses nonempty samples.

Source: A. T. L. Lun and J. C. Marioni, "Overcoming confounding plate effects in differential
expression analyses of single-cell RNA-seq data", Biostatistics 18 (2017), Sections 2.1 and 3,
https://doi.org/10.1093/biostatistics/kxw055. The model is that of Section 2.1, which describes
the within-plate dependence qualitatively; Section 3.2 states that the variance of a sum of
i.i.d. negative-binomial counts approaches that of a Poisson distribution. The covariance
$\mu_{ig}^2 v$ and the variance and coefficient-of-variation formulas are computations from the
model. -/
public theorem_wanted plate_effect_summation
    {Ω I G K S : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    [Fintype I] [Fintype G] [Fintype K] [DecidableEq K] [MeasurableSpace S]
    (J : G → Type*) [∀ g, Fintype (J g)] [∀ g, Nonempty (J g)]
    [∀ g, DecidableEq (J g)]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (plate : ∀ g, J g → K) (δ : I → G → K → Ω → ℝ) (θ : ∀ g, J g → Ω → ℝ)
    (Y : I → ∀ g, J g → Ω → ℝ) (μ : I → G → ℝ) (v : ℝ)
    (hv : 0 < v) (hμ : ∀ i g, 0 < μ i g)
    (hcount : ∀ i g j, ∀ᵐ ω ∂P, ∃ l : ℕ, Y i g j ω = l)
    (hmodel : ∀ i g, IsPlateEffectModel m P (plate g) (δ i g) (θ g) (Y i g) (μ i g) v)
    (hconditioning : m = MeasurableSpace.comap
      (fun ω => ((fun i g k => δ i g k ω), fun g j => θ g j ω)) inferInstance)
    (hδ : iIndepFun (fun p : G × K => fun ω i => δ i p.1 p.2 ω) P)
    (hθ : iIndepFun (fun p : (Σ g, J g) => θ p.1 p.2) P)
    (hθδ : IndepFun (fun ω i g k => δ i g k ω) (fun ω g j => θ g j ω) P)
    (hind : iCondIndepFun m hm (fun p : I × (Σ g, J g) => Y p.1 p.2.1 p.2.2) P)
    (U : G × K → Ω → S) (hU : ∀ p, Measurable[mΩ] (U p)) (hnoise : iIndepFun U P)
    (f : I → ∀ g, J g → S → ℝ) (hf : ∀ i g j, Measurable (f i g j))
    (hlocal : ∀ i g j, Y i g j =ᵐ[P] fun ω => f i g j (U (g, plate g j) ω)) :
    (∀ i g j, (∫ ω, Y i g j ω ∂P) = μ i g) ∧
    (∀ i g j j', j ≠ j' → plate g j = plate g j' →
      cov[Y i g j, Y i g j'; P] = (μ i g) ^ 2 * v ∧
      0 < cov[Y i g j, Y i g j'; P] ∧ ¬IndepFun (Y i g j) (Y i g j') P) ∧
    (∀ i i' g g' j j', (g, plate g j) ≠ (g', plate g' j') →
      IndepFun (Y i g j) (Y i' g' j') P) ∧
    (∀ i g (s : Finset (J g)) j j', j ∈ s → j' ∈ s → j ≠ j' →
      plate g j = plate g j' →
      (∑ t ∈ s, Var[Y i g t; P]) / (s.card : ℝ) ^ 2 <
        Var[fun ω => (∑ t ∈ s, Y i g t ω) / s.card; P]) ∧
    (∀ i, iIndepFun
      (fun p : G × K => plateSum (plate p.1) (Y i p.1) p.2) P) ∧
    (∀ i g k, (∫ ω, plateSum (plate g) (Y i g) k ω ∂P) =
      (plateCells (plate g) k).card * μ i g) ∧
    (∀ i g k, (plateCells (plate g) k).Nonempty →
      (∫ ω, plateSum (plate g) (Y i g) k ω ∂P) / (plateCells (plate g) k).card = μ i g) ∧
    (∀ i g g' k k' j j', (plateCells (plate g) k).Nonempty →
      (plateCells (plate g') k').Nonempty →
      Real.log (((∫ ω, plateSum (plate g) (Y i g) k ω ∂P) /
          (plateCells (plate g) k).card) /
        ((∫ ω, plateSum (plate g') (Y i g') k' ω ∂P) /
          (plateCells (plate g') k').card)) =
        Real.log ((∫ ω, Y i g j ω ∂P) / (∫ ω, Y i g' j' ω ∂P)) ∧
      Real.log ((∫ ω, Y i g j ω ∂P) / (∫ ω, Y i g' j' ω ∂P)) =
        Real.log (μ i g / μ i g')) ∧
    (∀ i g k, (plateCells (plate g) k).Nonempty →
      Integrable (fun ω => plateSum (plate g) (Y i g) k ω /
        plateSum (plate g) (θ g) k ω) P →
      (∫ ω, plateSum (plate g) (Y i g) k ω / plateSum (plate g) (θ g) k ω ∂P) = μ i g) ∧
    (∀ i g g' k k' j j', (plateCells (plate g) k).Nonempty →
      (plateCells (plate g') k').Nonempty →
      Integrable (fun ω => plateSum (plate g) (Y i g) k ω /
        plateSum (plate g) (θ g) k ω) P →
      Integrable (fun ω => plateSum (plate g') (Y i g') k' ω /
        plateSum (plate g') (θ g') k' ω) P →
      Real.log ((∫ ω, plateSum (plate g) (Y i g) k ω /
          plateSum (plate g) (θ g) k ω ∂P) /
        (∫ ω, plateSum (plate g') (Y i g') k' ω /
          plateSum (plate g') (θ g') k' ω ∂P)) =
        Real.log ((∫ ω, Y i g j ω ∂P) / (∫ ω, Y i g' j' ω ∂P))) ∧
    (∀ i, (∀ g g', μ i g = μ i g') ↔
      ∀ g g' k k', (plateCells (plate g) k).Nonempty →
        (plateCells (plate g') k').Nonempty →
        (∫ ω, plateSum (plate g) (Y i g) k ω ∂P) / (plateCells (plate g) k).card =
          (∫ ω, plateSum (plate g') (Y i g') k' ω ∂P) /
            (plateCells (plate g') k').card) ∧
    (∀ i g k (s : Finset (J g)) (φ : ℝ), s.Nonempty → (∀ j ∈ s, plate g j = k) →
      0 < φ → ConditionalIIDNegBinomial (mΩ := mΩ) P (δ i g k)
        (fun ω => μ i g * δ i g k ω) (Y i g) s φ →
      let md := MeasurableSpace.comap (δ i g k) inferInstance
      ∀ᵐ ω ∂P,
        Var[fun ω => ∑ j ∈ s, Y i g j ω; P | md] ω =
          s.card * (μ i g * δ i g k ω) + s.card * φ * (μ i g * δ i g k ω) ^ 2 ∧
        P[fun ω => ∑ j ∈ s, Y i g j ω | md] ω = s.card * (μ i g * δ i g k ω) ∧
        Var[fun ω => ∑ j ∈ s, Y i g j ω; P | md] ω /
            (P[fun ω => ∑ j ∈ s, Y i g j ω | md] ω) ^ 2 =
          1 / (s.card * (μ i g * δ i g k ω)) + φ / s.card ∧
        (1 < s.card →
          1 / (s.card * (μ i g * δ i g k ω)) + φ / s.card <
            1 / (μ i g * δ i g k ω) + φ) ∧
        Filter.Tendsto (fun n : ℕ => 1 / (n * (μ i g * δ i g k ω)) + φ / n)
          Filter.atTop (𝓝 0)) ∧
    (∀ i i' g j, ∀ᵐ ω ∂P, δ i g (plate g j) ω ≠ δ i' g (plate g j) ω →
      ¬∃ scale : ℝ,
        scale * (δ i g (plate g j) ω * θ g j ω * μ i g) = θ g j ω * μ i g ∧
        scale * (δ i' g (plate g j) ω * θ g j ω * μ i' g) = θ g j ω * μ i' g)

/-- **Counts and sums from different plates are independent.** Under the joint plate-effect count
model, counts attached to distinct group/plate pairs are independent, without a separate
independent-noise representation. Consequently the count sums indexed by group and plate are
mutually independent for each gene.

Source: [A. T. L. Lun and J. C. Marioni, *Overcoming confounding plate effects in differential
expression analyses of single-cell RNA-seq data* (§§2.1, 3.1)][lun2017overcoming]. -/
public theorem_wanted jointPlateEffect_crossPlate_independence
    {Ω I G K : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    [Fintype K] [DecidableEq K] (J : G → Type*) [∀ g, Fintype (J g)]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (plate : ∀ g, J g → K) (δ : I → G → K → Ω → ℝ)
    (θ : ∀ g, J g → Ω → ℝ) (Y : I → ∀ g, J g → Ω → ℝ)
    (c : I → G → ℝ) (v : ℝ)
    (h : IsJointPlateEffectModel P m hm J plate δ θ Y c v) :
    (∀ i i' g g' j j', (g, plate g j) ≠ (g', plate g' j') →
      IndepFun (Y i g j) (Y i' g' j') P) ∧
    ∀ i, iIndepFun (fun p : G × K => plateSum (plate p.1) (Y i p.1) p.2) P

/-- **Independent-cell analysis overstates information for means, variances and dispersions.** In
one group with a positive mean, positive plate-effect variance and at least two cells on every
plate, treating all cells as independent gives a strictly smaller variance for the group mean than
the plate-effect model does. For any number of fitted coefficients not exceeding the number of
plates, it also credits both variance and negative-binomial dispersion estimation with strictly
more residual degrees of freedom than the plate-level analysis has.

Source: [A. T. L. Lun and J. C. Marioni, *Overcoming confounding plate effects in differential
expression analyses of single-cell RNA-seq data* (§2.3)][lun2017overcoming]. The mean-variance
inequality and residual-d.f. comparison are the formal content used here for the source's
qualitative statement that independent-cell methods overstate information. -/
public theorem_wanted independentCell_information_overstatement
    {Ω J K : Type*} {mΩ : MeasurableSpace Ω} [Fintype J] [Fintype K]
    [DecidableEq K] [Nonempty K] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : MeasurableSpace Ω) (plate : J → K) (δ : K → Ω → ℝ)
    (θ Y : J → Ω → ℝ) (c v : ℝ)
    (h : IsPlateEffectModel m P plate δ θ Y c v) (hc : 0 < c) (hv : 0 < v)
    (hplate : ∀ k, 2 ≤ (plateCells plate k).card) (parameters : ℕ)
    (hp : parameters ≤ Fintype.card K) :
    IndependentCellInformationOverstatement
      ((∑ j, Var[Y j; P]) / (Fintype.card J : ℝ) ^ 2)
      (Var[fun ω => (∑ j, Y j ω) / Fintype.card J; P])
      (Fintype.card K - parameters) (Fintype.card J - parameters)

/-- **Calibrated observed library sizes preserve the expected log-fold change.** Let observed
cell-library sizes equal one common positive multiple of the model's latent cell biases almost
surely. For nonempty plates whose normalized sums are integrable, the log-ratio between groups of
the expected plate sums divided by the observed plate library sizes equals the log-ratio of the
expected cell counts. The common calibration makes the statement independent of measurement units.

Source: The unchanged expected effect under summation is from
[A. T. L. Lun and J. C. Marioni, *Overcoming confounding plate effects in differential expression
analyses of single-cell RNA-seq data* (§3.2)][lun2017overcoming]. The source does not give a
stochastic model for estimated library sizes; the common calibration to its cell-specific bias is
an explicit condition here, derived from the model. -/
public theorem_wanted observedLibrarySize_logFoldChange
    {Ω I G K : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    [Fintype K] [DecidableEq K] (J : G → Type*) [∀ g, Fintype (J g)]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : MeasurableSpace Ω)
    (plate : ∀ g, J g → K) (δ : I → G → K → Ω → ℝ)
    (θ observed : ∀ g, J g → Ω → ℝ) (Y : I → ∀ g, J g → Ω → ℝ)
    (c : I → G → ℝ) (v : ℝ)
    (hmodel : ∀ i g, IsPlateEffectModel m P (plate g) (δ i g) (θ g) (Y i g) (c i g) v)
    (hobserved : IsCalibratedLibrarySize P θ observed)
    (i : I) (g g' : G) (k k' : K) (j : J g) (j' : J g')
    (hk : (plateCells (plate g) k).Nonempty)
    (hk' : (plateCells (plate g') k').Nonempty)
    (hint : Integrable (fun ω => plateSum (plate g) (Y i g) k ω /
      plateSum (plate g) (observed g) k ω) P)
    (hint' : Integrable (fun ω => plateSum (plate g') (Y i g') k' ω /
      plateSum (plate g') (observed g') k' ω) P) :
    Real.log ((∫ ω, plateSum (plate g) (Y i g) k ω /
        plateSum (plate g) (observed g) k ω ∂P) /
      (∫ ω, plateSum (plate g') (Y i g') k' ω /
        plateSum (plate g') (observed g') k' ω ∂P)) =
      Real.log ((∫ ω, Y i g j ω ∂P) / ∫ ω, Y i g' j' ω ∂P)

end WantedExt.Biology.PlateEffectSummationWanted
