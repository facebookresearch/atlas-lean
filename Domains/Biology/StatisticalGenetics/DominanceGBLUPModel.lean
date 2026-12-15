/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Statistics.LinearModel.Sampling
import Domains.Biology.StatisticalGenetics.MixedModel
import Mathlib.Tactic.FinCases

/-!
# The additive-and-dominance genomic BLUP model

The genotype means `g ∈ ℝⁿ` of `n` individuals, genotyped at `m` markers, are modelled as
`g = Q δ + u + w + ε` with fixed covariate effects `Q δ`, additive genetic values
`u ∼ N(0, G σ_u²)`, dominance genetic values `w ∼ N(0, D σ_w²)` and errors `ε ∼ N(0, I σ_ε²)`,
independent, where `G = X Xᵀ / m` and `D = Z Zᵀ / m` are built from the matrix `X` of minor-allele
counts and the matrix `Z` of heterozygosity indicators. Setting `σ_w² = 0` gives GBLUP.
Partitioning the markers into annotation bins replaces `G σ_u²` by `∑ₖ Gₖ σₖ²` and `D σ_w²` by
`∑ₗ Dₗ σₗ²`, with the kernels `Gₖ` and `Dₗ` of the markers in each bin.

## Main definitions

* `heterozygosity`: the heterozygosity indicators `Zᵢⱼ = 1` if `Xᵢⱼ = 1`, else `0`.
* `relationshipKernel`: the kernel `Y_s Y_sᵀ / |s|` of the markers in a set `s`; it is `G` or `D`
  for all markers, and `Gₖ` or `Dₗ` for a bin.
* `IsDGBLUPModel`: the model, with annotation bins; one bin of each kind is the dominance GBLUP
  model itself.
* `additiveProportion`, `dominanceProportion`: the proportions of variance explained by the
  additive and the dominance marker effects.

## Main results

* `map_eq_map_markerModel`: with one bin of each kind, the model gives the genotype means the law
  `N(Q δ, G σ_u² + D σ_w² + I σ_ε²)`, and so does the marker model `g = Q δ + X β + Z γ + ε` with
  independent `β ∼ N(0, I σ_u² / m)`, `γ ∼ N(0, I σ_w² / m)` and `ε ∼ N(0, I σ_ε²)`.

## Implementation notes

The covariate-adjusted kernels `G̃ = (I - H) G (I - H)` and `D̃ = (I - H) D (I - H)`, with
`H = Q (Qᵀ Q)⁻¹ Qᵀ`, are written with the residual-maker matrix `residualMatrix Q = I - H` of
the linear-model library. `H` is the projection onto the column space of `Q` when `Q` has full
column rank; otherwise `Qᵀ Q` is singular, its inverse is taken to be `0`, and `H = 0`. Bins are
given by a map sending each marker to its bin, so that they partition the markers. The variance
components are written `varA`, `varD` and `varE` for `σ²`; the model asks that they be
nonnegative. The marker form is the mixed model with design `[X Z]` and random effects `(β, γ)`, so
its law comes from the mixed-model response law `map_mixedModel_response` of
`Domains.Biology.StatisticalGenetics.MixedModel`; the argument is the one first checked in the
test file of this module. The source states the model in its kernel form only, and the equivalence
with the marker form is derived here.

## References

* G. P. Ramstein, S. J. Larsson, J. P. Cook et al., "Dominance effects and functional enrichments
  improve prediction of agronomic traits in hybrid maize", Genetics 215(1) (2020), 215–230,
  https://doi.org/10.1534/genetics.120.303025, read in its PubMed Central copy, PMC7198274,
  https://pmc.ncbi.nlm.nih.gov/articles/PMC7198274/: Materials and Methods, "Genotypic data"
  (the matrices `X` and `Z`, and the principal components `P`), "Genomic models" (the covariates
  `Q = [1 P]`, the GBLUP model, the dominance GBLUP model (1) and the functional enrichment
  model (3)) and "Variance partition and SNP enrichment" (the proportions of variance explained).
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.DominanceGBLUPModel

open Matrix MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.LinearModel

variable {n m c : ℕ}

/-- The **heterozygosity indicators** of a matrix `X` of minor-allele counts: $Z_{ij} = 1$ when
$X_{ij} = 1$, the individual $i$ being heterozygous at the marker $j$, and $Z_{ij} = 0$ otherwise.

Source: G. P. Ramstein, S. J. Larsson, J. P. Cook et al., "Dominance effects and functional
enrichments improve prediction of agronomic traits in hybrid maize", Genetics 215(1) (2020),
215–230, https://doi.org/10.1534/genetics.120.303025; in its PubMed Central copy, PMC7198274,
Materials and Methods, "Genotypic data". -/
noncomputable def heterozygosity {ι : Type*} (X : Matrix (Fin n) ι ℝ) : Matrix (Fin n) ι ℝ :=
  Matrix.of fun i j => if X i j = 1 then 1 else 0

/-- The **genomic relationship kernel** of the markers in a finite set $s$: the $n \times n$
matrix $Y_s Y_s^\top / |s|$, whose $(i, i')$ entry is $\sum_{j \in s} Y_{ij} Y_{i'j} / |s|$, with
$Y_s$ the columns of $Y$ at the markers in $s$. For all $m$ markers it is the additive kernel
$G = X X^\top / m$ of the minor-allele counts $X$, or the dominance kernel $D = Z Z^\top / m$ of
the heterozygosity indicators $Z$; for the markers of an annotation bin it is the bin's kernel
$G_k = X_k X_k^\top / m_k$ or $D_l = Z_l Z_l^\top / m_l$. For all markers it is also the genetic
relationship matrix `GREML.grm` of $Y$.

Source: G. P. Ramstein, S. J. Larsson, J. P. Cook et al., "Dominance effects and functional
enrichments improve prediction of agronomic traits in hybrid maize", Genetics 215(1) (2020),
215–230, https://doi.org/10.1534/genetics.120.303025; in its PubMed Central copy, PMC7198274,
Materials and Methods, "Genomic models", models (1) and (3). -/
noncomputable def relationshipKernel {ι : Type*} (Y : Matrix (Fin n) ι ℝ) (s : Finset ι) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i i' => (∑ j ∈ s, Y i j * Y i' j) / s.card

/-- **Additive-and-dominance genomic BLUP model (DGBLUP)** (Ramstein et al. 2020). Let $g$ be the
vector of genotype means of $n$ individuals, $Q$ an $n \times c$ matrix of fixed covariates
containing the intercept column, $X \in \{0, 1, 2\}^{n \times m}$ the noncentered matrix of
minor-allele counts at $m$ markers and $Z$ its heterozygosity indicators. Each marker lies in one
additive bin `binA j` and in one dominance bin `binD j`, with variance components
$\sigma_k^2 \ge 0$ (`varA k`) and $\sigma_l^2 \ge 0$ (`varD l`), and $\sigma_\varepsilon^2 \ge 0$
(`varE`). The random vectors $g, u, w, \varepsilon$ follow the model when

$$g = Q\delta + u + w + \varepsilon,\qquad u \sim N\Big(0, \sum_k G_k\sigma_k^2\Big),\quad
w \sim N\Big(0, \sum_l D_l\sigma_l^2\Big),\quad \varepsilon \sim N(0, I\sigma_\varepsilon^2),$$

with $u$, $w$ and $\varepsilon$ independent, where $G_k = X_k X_k^\top / m_k$ and
$D_l = Z_l Z_l^\top / m_l$ are the kernels of the markers in the bins. With one bin of each kind,
these are the dominance GBLUP model

$$g = Q\delta + u + w + \varepsilon,\qquad u \sim N(0, G\sigma_u^2),\quad w \sim N(0, D\sigma_w^2),
\quad \varepsilon \sim N(0, I\sigma_\varepsilon^2),\qquad G = X X^\top / m,\quad D = Z Z^\top / m,$$

and setting $\sigma_w^2 = 0$ gives GBLUP.

Source: G. P. Ramstein, S. J. Larsson, J. P. Cook et al., "Dominance effects and functional
enrichments improve prediction of agronomic traits in hybrid maize", Genetics 215(1) (2020),
215–230, https://doi.org/10.1534/genetics.120.303025; in its PubMed Central copy, PMC7198274,
Materials and Methods, "Genomic models": the GBLUP model, the dominance GBLUP model (1) and the
functional enrichment model (3). -/
structure IsDGBLUPModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {κ ι : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (Q : Matrix (Fin n) (Fin c) ℝ) (X : Matrix (Fin n) (Fin m) ℝ) (binA : Fin m → κ)
    (binD : Fin m → ι) (δ : EuclideanSpace ℝ (Fin c)) (varA : κ → ℝ) (varD : ι → ℝ)
    (varE : ℝ) (g u w ε : Ω → EuclideanSpace ℝ (Fin n)) : Prop where
  -- The minor-allele counts are `0`, `1` or `2`.
  allele_counts : ∀ i j, X i j = 0 ∨ X i j = 1 ∨ X i j = 2
  -- The covariates contain the intercept column.
  intercept : ∃ k, ∀ i, Q i k = 1
  -- The variance components are nonnegative.
  varA_nonneg : ∀ k, 0 ≤ varA k
  varD_nonneg : ∀ l, 0 ≤ varD l
  varE_nonneg : 0 ≤ varE
  -- The genotype means are the fixed effects plus the additive and dominance values and errors.
  eq_add : ∀ ω, g ω = toEuclideanLin Q δ + u ω + w ω + ε ω
  measurable_u : Measurable u
  measurable_w : Measurable w
  measurable_ε : Measurable ε
  -- The additive and dominance values and the errors are independent.
  indep : iIndepFun ![u, w, ε] P
  map_u : P.map u = multivariateGaussian 0 (∑ k, varA k • relationshipKernel X {j | binA j = k})
  map_w : P.map w =
    multivariateGaussian 0 (∑ l, varD l • relationshipKernel (heterozygosity X) {j | binD j = l})
  map_ε : P.map ε = multivariateGaussian 0 (varE • 1)

/-- The **proportion of variance explained by the additive marker effects** in the dominance
GBLUP model. With $H = Q(Q^\top Q)^{-1}Q^\top$, the projection onto the column space of the
covariates $Q$ when $Q$ has full column rank ($H = 0$ otherwise, the inverse of a singular matrix
being taken to be $0$), and the covariate-adjusted kernels $\tilde G = (I - H) G (I - H)$ and
$\tilde D = (I - H) D (I - H)$ of $G = X X^\top / m$ and $D = Z Z^\top / m$, it is

$$\frac1n\sum_{i=1}^n \frac{\tilde G_{ii}\sigma_u^2}
{\tilde G_{ii}\sigma_u^2 + \tilde D_{ii}\sigma_w^2 + \sigma_\varepsilon^2}.$$

Source: G. P. Ramstein, S. J. Larsson, J. P. Cook et al., "Dominance effects and functional
enrichments improve prediction of agronomic traits in hybrid maize", Genetics 215(1) (2020),
215–230, https://doi.org/10.1534/genetics.120.303025; in its PubMed Central copy, PMC7198274,
Materials and Methods, "Variance partition and SNP enrichment". -/
noncomputable def additiveProportion (Q : Matrix (Fin n) (Fin c) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (varU varW varE : ℝ) : ℝ :=
  let G := residualMatrix Q * relationshipKernel X Finset.univ * residualMatrix Q
  let D := residualMatrix Q * relationshipKernel (heterozygosity X) Finset.univ * residualMatrix Q
  (∑ i, G i i * varU / (G i i * varU + D i i * varW + varE)) / n

/-- The **proportion of variance explained by the dominance marker effects** in the dominance
GBLUP model. With $H = Q(Q^\top Q)^{-1}Q^\top$, the projection onto the column space of the
covariates $Q$ when $Q$ has full column rank ($H = 0$ otherwise, the inverse of a singular matrix
being taken to be $0$), and the covariate-adjusted kernels $\tilde G = (I - H) G (I - H)$ and
$\tilde D = (I - H) D (I - H)$ of $G = X X^\top / m$ and $D = Z Z^\top / m$, it is

$$\frac1n\sum_{i=1}^n \frac{\tilde D_{ii}\sigma_w^2}
{\tilde G_{ii}\sigma_u^2 + \tilde D_{ii}\sigma_w^2 + \sigma_\varepsilon^2}.$$

Source: G. P. Ramstein, S. J. Larsson, J. P. Cook et al., "Dominance effects and functional
enrichments improve prediction of agronomic traits in hybrid maize", Genetics 215(1) (2020),
215–230, https://doi.org/10.1534/genetics.120.303025; in its PubMed Central copy, PMC7198274,
Materials and Methods, "Variance partition and SNP enrichment". -/
noncomputable def dominanceProportion (Q : Matrix (Fin n) (Fin c) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (varU varW varE : ℝ) : ℝ :=
  let G := residualMatrix Q * relationshipKernel X Finset.univ * residualMatrix Q
  let D := residualMatrix Q * relationshipKernel (heterozygosity X) Finset.univ * residualMatrix Q
  (∑ i, D i i * varW / (G i i * varU + D i i * varW + varE)) / n

/-! ### The marker form of the model -/

-- A relationship kernel is a Gram matrix, so it is positive semidefinite.
private theorem posSemidef_relationshipKernel (Y : Matrix (Fin n) (Fin m) ℝ)
    (s : Finset (Fin m)) : (relationshipKernel Y s).PosSemidef := by
  have h : relationshipKernel Y s =
      Y * diagonal (fun j => if j ∈ s then (s.card : ℝ)⁻¹ else 0) * Yᵀ := by
    ext i i'
    rw [Matrix.mul_apply]
    simp only [relationshipKernel, of_apply, mul_diagonal, transpose_apply]
    have hs : ∑ j, Y i j * (if j ∈ s then (s.card : ℝ)⁻¹ else 0) * Y i' j =
        ∑ j ∈ s, Y i j * (if j ∈ s then (s.card : ℝ)⁻¹ else 0) * Y i' j :=
      (Finset.sum_subset (Finset.subset_univ s) fun j _ hj => by simp [hj]).symm
    rw [hs, Finset.sum_div]
    exact Finset.sum_congr rfl fun j hj => by simp only [hj, ↓reduceIte]; ring
  have hd : (diagonal (fun j => if j ∈ s then (s.card : ℝ)⁻¹ else 0)).PosSemidef :=
    posSemidef_diagonal_iff.2 fun j => by split_ifs <;> positivity
  rw [h]
  simpa [conjTranspose_eq_transpose_of_trivial] using hd.mul_mul_conjTranspose_same Y

open MetaMathlibExt in
-- The law of the genotype means in the model: `g ∼ N(Q δ, ∑ₖ Gₖ σₖ² + ∑ₗ Dₗ σₗ² + I σ_ε²)`.
private theorem map_g {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {Q : Matrix (Fin n) (Fin c) ℝ} {X : Matrix (Fin n) (Fin m) ℝ} {binA : Fin m → κ}
    {binD : Fin m → ι} {δ : EuclideanSpace ℝ (Fin c)} {varA : κ → ℝ} {varD : ι → ℝ} {varE : ℝ}
    {g u w ε : Ω → EuclideanSpace ℝ (Fin n)}
    (h : IsDGBLUPModel P Q X binA binD δ varA varD varE g u w ε) :
    P.map g = multivariateGaussian (toEuclideanLin Q δ)
      ((∑ k, varA k • relationshipKernel X {j | binA j = k}) +
        (∑ l, varD l • relationshipKernel (heterozygosity X) {j | binD j = l}) + varE • 1) := by
  have hmeas : ∀ i, Measurable (![u, w, ε] i) := by
    intro i
    fin_cases i
    exacts [h.measurable_u, h.measurable_w, h.measurable_ε]
  have huw : IndepFun u w P := h.indep.indepFun (show (0 : Fin 3) ≠ 1 by decide)
  have huwε : IndepFun (fun ω => (u ω, w ω)) ε P :=
    h.indep.indepFun_prodMk hmeas 0 1 2 (by decide) (by decide)
  have hSu : (∑ k, varA k • relationshipKernel X {j | binA j = k}).PosSemidef :=
    posSemidef_sum _ fun k _ => (posSemidef_relationshipKernel _ _).smul (h.varA_nonneg k)
  have hSw : (∑ l, varD l • relationshipKernel (heterozygosity X) {j | binD j = l}).PosSemidef :=
    posSemidef_sum _ fun l _ => (posSemidef_relationshipKernel _ _).smul (h.varD_nonneg l)
  have hR : (varE • 1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef := PosSemidef.one.smul h.varE_nonneg
  have h1 := map_linear_add_of_indepFun h.measurable_u h.measurable_w huw hSu hSw h.map_u h.map_w
    (1 : Matrix (Fin n) (Fin n) ℝ)
  simp only [toEuclideanLin_one_apply, map_zero, add_zero, Matrix.one_mul, transpose_one,
    Matrix.mul_one] at h1
  have hind : IndepFun (fun ω => u ω + w ω) ε P := huwε.comp measurable_add measurable_id
  have h2 := map_linear_add_of_indepFun (h.measurable_u.add h.measurable_w) h.measurable_ε hind
    (hSu.add hSw) hR h1 h.map_ε (1 : Matrix (Fin n) (Fin n) ℝ)
  simp only [toEuclideanLin_one_apply, map_zero, add_zero, Matrix.one_mul, transpose_one,
    Matrix.mul_one, Pi.add_apply] at h2
  have hg : g = (fun v => toEuclideanLin Q δ + v) ∘ fun ω => u ω + w ω + ε ω := by
    funext ω
    simp only [Function.comp_apply, h.eq_add ω, add_assoc]
  have hm : Measurable fun ω => u ω + w ω + ε ω :=
    (h.measurable_u.add h.measurable_w).add h.measurable_ε
  rw [hg, ← Measure.map_map (measurable_const_add _) hm, h2, map_add_multivariateGaussian,
    add_zero]

open MetaMathlibExt MathlibExt.Biology.StatisticalGenetics.MixedModel in
-- The marker model `g = Q δ + X β + Z γ + ε`, with independent `β ∼ N(0, I σ_u² / m)`,
-- `γ ∼ N(0, I σ_w² / m)` and `ε ∼ N(0, I σ_ε²)`, is the mixed model with design `[X Z]` and random
-- effects `(β, γ)`, so the genotype means have the law `N(Q δ, G σ_u² + D σ_w² + I σ_ε²)`.
private theorem map_markerModel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Q : Matrix (Fin n) (Fin c) ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    (δ : EuclideanSpace ℝ (Fin c)) {varU varW varE : ℝ} (hU : 0 ≤ varU) (hW : 0 ≤ varW)
    (hE : 0 ≤ varE) (β γ : Ω → EuclideanSpace ℝ (Fin m)) (ε : Ω → EuclideanSpace ℝ (Fin n))
    (hβ : Measurable β) (hγ : Measurable γ) (hε : Measurable ε)
    (hβγ : IndepFun β γ P) (hβγε : IndepFun (fun ω => (β ω, γ ω)) ε P)
    (hβl : P.map β = multivariateGaussian 0 ((varU / m) • 1))
    (hγl : P.map γ = multivariateGaussian 0 ((varW / m) • 1))
    (hεl : P.map ε = multivariateGaussian 0 (varE • 1)) :
    P.map (fun ω => toEuclideanLin Q δ + toEuclideanLin X (β ω) +
        toEuclideanLin (heterozygosity X) (γ ω) + ε ω) =
      multivariateGaussian (toEuclideanLin Q δ)
        (varU • relationshipKernel X Finset.univ +
          varW • relationshipKernel (heterozygosity X) Finset.univ + varE • 1) := by
  set E := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin m) (κ := Fin m)).symm with hEdef
  have hA : ((varU / m) • 1 : Matrix (Fin m) (Fin m) ℝ).PosSemidef :=
    PosSemidef.one.smul (by positivity)
  have hB : ((varW / m) • 1 : Matrix (Fin m) (Fin m) ℝ).PosSemidef :=
    PosSemidef.one.smul (by positivity)
  have hR : (varE • 1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef := PosSemidef.one.smul hE
  have hs : P.map (fun ω => E (β ω, γ ω)) =
      multivariateGaussian 0 (fromBlocks ((varU / m) • 1) 0 0 ((varW / m) • 1)) := by
    rw [hEdef, map_sumEquivProd_symm_of_indepFun hβ hγ hβγ hA hB hβl hγl]
    congr 1
    simp
  have hsm : Measurable fun ω => E (β ω, γ ω) := E.continuous.measurable.comp (hβ.prodMk hγ)
  have hind : IndepFun (fun ω => E (β ω, γ ω)) ε P :=
    hβγε.comp E.continuous.measurable measurable_id
  have h := map_mixedModel_response (fun ω => E (β ω, γ ω)) ε hsm hε hind Q δ
    (blockRow X (heterozygosity X)) _ _ (posSemidef_fromBlocks_zero hA hB) hR hs hεl
  have hfun : (fun ω => toEuclideanLin Q δ + toEuclideanLin X (β ω) +
      toEuclideanLin (heterozygosity X) (γ ω) + ε ω) = fun ω => toEuclideanLin Q δ +
      toEuclideanLin (blockRow X (heterozygosity X)) (E (β ω, γ ω)) + ε ω := by
    funext ω
    rw [hEdef, toEuclideanLin_blockRow_sumEquivProd_symm, add_assoc (toEuclideanLin Q δ)]
  have hK : ∀ (Y : Matrix (Fin n) (Fin m) ℝ) (v : ℝ),
      Y * ((v / m) • (1 : Matrix (Fin m) (Fin m) ℝ)) * Yᵀ =
        v • relationshipKernel Y Finset.univ := by
    intro Y v
    ext i i'
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, Matrix.mul_apply,
      transpose_apply, relationshipKernel, of_apply, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hfun, h, phenCov, blockRow_mul_mul_transpose]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, Matrix.mul_zero, Matrix.zero_mul, add_zero, hK]

/-- **The kernel and the marker forms of the dominance GBLUP model give the same law** (Ramstein
et al. 2020). Let the genotype means $g$ of $n$ individuals follow the dominance GBLUP model under
a probability measure $P$ (`IsDGBLUPModel`) with one additive and one dominance bin, variance
components $\sigma_u^2, \sigma_w^2, \sigma_\varepsilon^2$, fixed covariates $Q$ with fixed effects
$\delta$, and minor-allele counts $X$ at $m$ markers with heterozygosity indicators $Z$
(`heterozygosity X`). Under a probability measure $P'$, let $\beta$ and $\gamma$ be random vectors
of $m$ marker effects and $\varepsilon'$ a random vector of $n$ errors, measurable, with $\beta$
and $\gamma$ independent and $(\beta, \gamma)$ independent of $\varepsilon'$, and with
$\beta \sim N(0, I\sigma_u^2/m)$, $\gamma \sim N(0, I\sigma_w^2/m)$ and
$\varepsilon' \sim N(0, I\sigma_\varepsilon^2)$. Then the genotype means
$Q\delta + X\beta + Z\gamma + \varepsilon'$ of the marker model have the same law as $g$, which
is $N(Q\delta, G\sigma_u^2 + D\sigma_w^2 + I\sigma_\varepsilon^2)$ with $G = X X^\top / m$ and
$D = Z Z^\top / m$ (`relationshipKernel`). With $m = 0$ there are no markers and both kernels are
$0$.

Source: derived here, for the dominance GBLUP model (1) of G. P. Ramstein, S. J. Larsson,
J. P. Cook et al., "Dominance effects and functional enrichments improve prediction of agronomic
traits in hybrid maize", Genetics 215(1) (2020), 215–230,
https://doi.org/10.1534/genetics.120.303025; in its PubMed Central copy, PMC7198274, Materials
and Methods, "Genomic models", which states the model in its kernel form. -/
theorem map_eq_map_markerModel {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Q : Matrix (Fin n) (Fin c) ℝ} {X : Matrix (Fin n) (Fin m) ℝ} {δ : EuclideanSpace ℝ (Fin c)}
    {varU varW varE : ℝ} {g u w ε : Ω → EuclideanSpace ℝ (Fin n)}
    (h : IsDGBLUPModel P Q X (fun _ => ()) (fun _ => ()) δ (fun _ => varU) (fun _ => varW) varE
      g u w ε)
    (β γ : Ω' → EuclideanSpace ℝ (Fin m)) (ε' : Ω' → EuclideanSpace ℝ (Fin n))
    (hβ : Measurable β) (hγ : Measurable γ) (hε' : Measurable ε')
    (hβγ : IndepFun β γ P') (hβγε' : IndepFun (fun ω => (β ω, γ ω)) ε' P')
    (hβl : P'.map β = multivariateGaussian 0 ((varU / m) • 1))
    (hγl : P'.map γ = multivariateGaussian 0 ((varW / m) • 1))
    (hε'l : P'.map ε' = multivariateGaussian 0 (varE • 1)) :
    P'.map (fun ω => toEuclideanLin Q δ + toEuclideanLin X (β ω) +
        toEuclideanLin (heterozygosity X) (γ ω) + ε' ω) = P.map g ∧
      P.map g = multivariateGaussian (toEuclideanLin Q δ)
        (varU • relationshipKernel X Finset.univ +
          varW • relationshipKernel (heterozygosity X) Finset.univ + varE • 1) := by
  have hg : P.map g = multivariateGaussian (toEuclideanLin Q δ)
      (varU • relationshipKernel X Finset.univ +
        varW • relationshipKernel (heterozygosity X) Finset.univ + varE • 1) := by
    simpa using map_g h
  refine ⟨?_, hg⟩
  rw [hg]
  exact map_markerModel Q X δ (h.varA_nonneg ()) (h.varD_nonneg ()) h.varE_nonneg β γ ε' hβ hγ
    hε' hβγ hβγε' hβl hγl hε'l

end Domains.Biology.StatisticalGenetics.DominanceGBLUPModel
