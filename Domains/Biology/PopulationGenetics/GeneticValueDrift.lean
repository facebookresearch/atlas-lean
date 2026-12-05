/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance

import MathlibExt.LinearAlgebra.Matrix.Factorizations.Cholesky
import MathlibExt.Probability.Distributions.GaussianConditioning
import MathlibExt.Probability.Distributions.MultivariateGaussianSum

/-!
# Neutral drift model of population genetic values

Berg and Coop estimate the mean additive genetic value of each of finitely many populations
from genome-wide association effect sizes and allele frequencies, and model the joint law of
these values under neutral genetic drift. This file states the model and proves the laws that
the source derives from it.

Populations are indexed by a finite type `ι`, and loci by a finite type `κ`. A locus `ℓ` has
additive effect estimate `α ℓ`, ancestral frequency `ε ℓ` and a random vector `p ℓ` of
population frequencies of the trait-increasing allele.

## Main definitions

* `geneticValue`: the estimated genetic values $\hat Z_m = 2 \sum_\ell \alpha_\ell p_{m\ell}$.
* `ancestralMean`, `additiveVariance`: $\mu = 2 \sum_\ell \alpha_\ell \epsilon_\ell$ and
  $V_A = 2 \sum_\ell \alpha_\ell^2 \epsilon_\ell (1 - \epsilon_\ell)$.
* `IsNeutralDrift`: measurable, independent frequency vectors with ancestral frequencies in
  $[0, 1]$ and multivariate normal laws
  $\mathrm{MVN}(\epsilon_\ell \mathbf 1, \epsilon_\ell (1 - \epsilon_\ell) \mathbf F)$ for
  a positive definite matrix $\mathbf F$.
* `centering`, `centeredDrift`: for $M = n + 1$ populations, the $(M-1) \times M$ matrix that
  subtracts the mean and drops the last entry, and the centered matrix $T \mathbf F T^\top$.
* `standardize`: $\mathbf X = \mathbf C^{-1} \mathbf Z' / \sqrt{2 V_A}$.

## Main results

* `isNeutralDrift_pi`: the coordinates of a product of these laws satisfy the model.
* `IsNeutralDrift.map_geneticValue`: under the drift model,
  $\hat{\mathbf Z} \sim \mathrm{MVN}(\mu \mathbf 1, 2 V_A \mathbf F)$.
* `IsNeutralDrift.integral_geneticValue`, `IsNeutralDrift.covariance_geneticValue`: the mean of
  each $\hat Z_m$ is $\mu$, and the covariance of $\hat Z_m$ and $\hat Z_k$ is
  $2 V_A F_{mk}$.
* `IsNeutralDrift.map_centering`: the centered vector $\mathbf Z'$ has law
  $\mathrm{MVN}(\mathbf 0, 2 V_A T \mathbf F T^\top)$.
* `posDef_centeredDrift`, `exists_cholesky_centeredDrift`: for a positive definite drift
  matrix, the centered matrix is positive definite and has a lower triangular Cholesky factor
  with positive diagonal.
* `IsNeutralDrift.map_standardize`: if $V_A > 0$ and $\mathbf C \mathbf C^\top$ is the
  centered matrix, then $\mathbf X \sim \mathrm{MVN}(\mathbf 0, \mathbf I_{M-1})$.

## References

* J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
  *PLoS Genetics* 10 (2014), e1004412, Equations (1)-(6), (16) and (17).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace

namespace Domains.Biology.PopulationGenetics.GeneticValueDrift

variable {ι κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω}

/-- **Estimated population genetic values.** Let the finite type `κ` index biallelic loci and
the type `ι` index populations. Given the additive effect estimate `α ℓ` of the trait-increasing
allele at locus `ℓ` and its sample frequency `p ℓ m` in population `m`, the estimated mean
genetic value of population `m` is $\hat Z_m = 2 \sum_\ell \alpha_\ell p_{m\ell}$.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, Equation (1). -/
def geneticValue (α : κ → ℝ) (p : κ → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  toLp 2 fun m => 2 * ∑ ℓ, α ℓ * p ℓ m

/-- **Ancestral mean genetic value.** For additive effects `α ℓ` and ancestral allele
frequencies `ε ℓ` at finitely many loci, the ancestral mean genetic value is
$\mu = 2 \sum_\ell \alpha_\ell \epsilon_\ell$. The source prints
$\mu = \frac{2}{L} \sum_\ell \alpha_\ell \epsilon_\ell$ for $L$ loci; the factor $1/L$ is a
misprint, since by Equations (1) and (2) every estimated genetic value has mean
$2 \sum_\ell \alpha_\ell \epsilon_\ell$ (`IsNeutralDrift.integral_geneticValue`).

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, Equations (1) and (2) and the paragraph containing
Equation (3). -/
def ancestralMean (α ε : κ → ℝ) : ℝ := 2 * ∑ ℓ, α ℓ * ε ℓ

/-- **Ancestral additive genetic variance of the loci.** For additive effects `α ℓ` and
ancestral allele frequencies `ε ℓ` at finitely many loci, the source defines the additive
genetic variance that these loci contribute in the ancestral population as
$V_A = 2 \sum_\ell \alpha_\ell^2 \epsilon_\ell (1 - \epsilon_\ell)$.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, the paragraph containing Equation (3). -/
def additiveVariance (α ε : κ → ℝ) : ℝ := 2 * ∑ ℓ, α ℓ ^ 2 * (ε ℓ * (1 - ε ℓ))

/-- **Genetic values as weighted sums of frequency vectors.** The vector of estimated genetic
values is $\sum_\ell 2 \alpha_\ell \vec p_\ell$.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, the paragraph containing Equation (3). -/
theorem geneticValue_eq_sum (α : κ → ℝ) (p : κ → EuclideanSpace ℝ ι) :
    geneticValue α p = ∑ ℓ, (2 * α ℓ) • p ℓ := by
  ext m
  simp [geneticValue, Finset.mul_sum, mul_assoc]

/-- **Nonnegativity of the ancestral additive variance.** If every ancestral frequency lies in
`[0, 1]`, then $V_A \ge 0$.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, the paragraph containing Equation (3), which defines
$V_A$. -/
theorem additiveVariance_nonneg (α : κ → ℝ) {ε : κ → ℝ} (hε : ∀ ℓ, ε ℓ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ additiveVariance α ε := by
  unfold additiveVariance
  refine mul_nonneg zero_le_two (Finset.sum_nonneg fun ℓ _ => ?_)
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (hε ℓ).1 (sub_nonneg.2 (hε ℓ).2))

private theorem measurable_geneticValue [Finite ι] (α : κ → ℝ) {p : κ → Ω → EuclideanSpace ℝ ι}
    (hp : ∀ ℓ, Measurable (p ℓ)) : Measurable fun ω => geneticValue α fun ℓ => p ℓ ω := by
  have := Fintype.ofFinite ι
  simp_rw [geneticValue_eq_sum]
  exact Finset.measurable_sum _ fun ℓ _ => (measurable_const_smul (2 * α ℓ)).comp (hp ℓ)

variable [Fintype ι] [DecidableEq ι]

/-- **Neutral drift model of allele frequencies.** Under a measure `P` on the sample space, the
random vectors `p ℓ` of population allele frequencies at finitely many loci follow the
neutral drift model with ancestral frequencies `ε ℓ` and drift matrix `F` when `F` is
positive definite, every `ε ℓ` lies in `[0, 1]`, the vectors are measurable and independent,
and `p ℓ` has law $\mathrm{MVN}(\epsilon_\ell \mathbf 1, \epsilon_\ell (1 - \epsilon_\ell)
\mathbf F)$.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, Equation (2). -/
structure IsNeutralDrift (P : Measure Ω) (ε : κ → ℝ) (F : Matrix ι ι ℝ)
    (p : κ → Ω → EuclideanSpace ℝ ι) : Prop where
  /-- The drift matrix is positive definite. -/
  posDef : F.PosDef
  /-- Every ancestral frequency lies in `[0, 1]`. -/
  mem_Icc : ∀ ℓ, ε ℓ ∈ Set.Icc (0 : ℝ) 1
  /-- Every frequency vector is measurable. -/
  measurable : ∀ ℓ, Measurable (p ℓ)
  /-- The frequency vectors of different loci are independent. -/
  indep : iIndepFun p P
  /-- The frequency vector of locus `ℓ` has the multivariate normal drift law. -/
  map_eq : ∀ ℓ, P.map (p ℓ) =
    multivariateGaussian (toLp 2 fun _ => ε ℓ) ((ε ℓ * (1 - ε ℓ)) • F)

/-- **Existence of the neutral drift model.** If the drift matrix `F` is positive definite and
every ancestral frequency `ε ℓ` lies in `[0, 1]`, then the coordinate vectors of the product of
the laws $\mathrm{MVN}(\epsilon_\ell \mathbf 1, \epsilon_\ell (1 - \epsilon_\ell)
\mathbf F)$ follow the neutral drift model.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, Equation (2). -/
theorem isNeutralDrift_pi {ε : κ → ℝ} {F : Matrix ι ι ℝ} (hF : F.PosDef)
    (hε : ∀ ℓ, ε ℓ ∈ Set.Icc (0 : ℝ) 1) :
    IsNeutralDrift
      (Measure.pi fun ℓ => multivariateGaussian (toLp 2 fun _ => ε ℓ) ((ε ℓ * (1 - ε ℓ)) • F))
      ε F fun ℓ x => x ℓ where
  posDef := hF
  mem_Icc := hε
  measurable ℓ := measurable_pi_apply ℓ
  indep := iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  map_eq ℓ := (measurePreserving_eval _ ℓ).map_eq

private theorem map_smul_multivariateGaussian (c : ℝ) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian μ S).map (c • ·) = multivariateGaussian (c • μ) ((c ^ 2) • S) := by
  have h := MetaMathlibExt.map_toEuclideanLin_multivariateGaussian (c • (1 : Matrix ι ι ℝ)) μ hS
  have hfun : (toEuclideanLin (c • (1 : Matrix ι ι ℝ)) : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
      (c • ·) := by
    funext x
    simp
  rw [hfun] at h
  rw [h]
  congr 1
  simp [smul_smul, sq]

/-- **Neutral law of the estimated genetic values.** In the neutral drift model under a probability
measure, with ancestral frequencies `ε` and drift matrix `F`, the vector of estimated genetic values
for additive effects `α` has law $\mathrm{MVN}(\mu \mathbf 1, 2 V_A \mathbf F)$, where $\mu$ is the
ancestral mean genetic value and $V_A$ the ancestral additive variance of the loci.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, Equation (3). -/
theorem IsNeutralDrift.map_geneticValue {P : Measure Ω} [IsProbabilityMeasure P] {ε : κ → ℝ}
    {F : Matrix ι ι ℝ} {p : κ → Ω → EuclideanSpace ℝ ι} (h : IsNeutralDrift P ε F p)
    (α : κ → ℝ) :
    P.map (fun ω => geneticValue α fun ℓ => p ℓ ω) =
      multivariateGaussian (toLp 2 fun _ => ancestralMean α ε)
        ((2 * additiveVariance α ε) • F) := by
  have hS (ℓ : κ) : ((ε ℓ * (1 - ε ℓ)) • F).PosSemidef :=
    h.posDef.posSemidef.smul (mul_nonneg (h.mem_Icc ℓ).1 (sub_nonneg.2 (h.mem_Icc ℓ).2))
  have hY (ℓ : κ) : AEMeasurable (fun ω => (2 * α ℓ) • p ℓ ω) P :=
    (measurable_const_smul (2 * α ℓ)).comp_aemeasurable (h.measurable ℓ).aemeasurable
  have hind : iIndepFun (fun ℓ ω => (2 * α ℓ) • p ℓ ω) P :=
    h.indep.comp (fun ℓ x => (2 * α ℓ) • x) fun ℓ => measurable_const_smul _
  have hlaw (ℓ : κ) : P.map (fun ω => (2 * α ℓ) • p ℓ ω) =
      multivariateGaussian ((2 * α ℓ) • toLp 2 fun _ => ε ℓ)
        ((2 * α ℓ) ^ 2 • (ε ℓ * (1 - ε ℓ)) • F) := by
    change P.map ((fun x => (2 * α ℓ) • x) ∘ p ℓ) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_smul _).aemeasurable
      ((h.measurable ℓ).aemeasurable), h.map_eq ℓ,
      map_smul_multivariateGaussian _ _ (hS ℓ)]
  have hfun : (fun ω => geneticValue α fun ℓ => p ℓ ω) = fun ω => ∑ ℓ, (2 * α ℓ) • p ℓ ω := by
    funext ω
    exact geneticValue_eq_sum α _
  rw [hfun, map_sum_multivariateGaussian_of_iIndepFun hY hind
    (fun ℓ => (hS ℓ).smul (sq_nonneg _)) hlaw]
  congr 1
  · ext m
    simp [ancestralMean, Finset.mul_sum, mul_assoc]
  · simp_rw [smul_smul, ← Finset.sum_smul]
    congr 1
    simp only [additiveVariance, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring

/-- **Mean of an estimated genetic value.** In the neutral drift model under a probability
measure, the expected estimated genetic value of every population is the ancestral mean
genetic value $\mu$.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, the paragraph containing Equation (3). -/
theorem IsNeutralDrift.integral_geneticValue {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : κ → ℝ} {F : Matrix ι ι ℝ} {p : κ → Ω → EuclideanSpace ℝ ι}
    (h : IsNeutralDrift P ε F p) (α : κ → ℝ) (m : ι) :
    ∫ ω, geneticValue α (fun ℓ => p ℓ ω) m ∂P = ancestralMean α ε := by
  have hZ := (measurable_geneticValue α h.measurable).aemeasurable (μ := P)
  have hS : ((2 * additiveVariance α ε) • F).PosSemidef :=
    h.posDef.posSemidef.smul (mul_nonneg zero_le_two (additiveVariance_nonneg α h.mem_Icc))
  rw [← integral_map (f := fun x : EuclideanSpace ℝ ι => x m) hZ
    (by fun_prop), h.map_geneticValue α,
    ← integral_map (f := fun x : ℝ => x) (by fun_prop) (by fun_prop),
    (measurePreserving_eval_multivariateGaussian hS).map_eq, integral_id_gaussianReal]

/-- **Covariance of estimated genetic values.** In the neutral drift model under a probability
measure, the covariance of the estimated genetic values of populations `m` and `k` is
$2 V_A F_{mk}$.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, Equation (3). -/
theorem IsNeutralDrift.covariance_geneticValue {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : κ → ℝ} {F : Matrix ι ι ℝ} {p : κ → Ω → EuclideanSpace ℝ ι}
    (h : IsNeutralDrift P ε F p) (α : κ → ℝ) (m k : ι) :
    cov[fun ω => geneticValue α (fun ℓ => p ℓ ω) m,
      fun ω => geneticValue α (fun ℓ => p ℓ ω) k; P] = 2 * additiveVariance α ε * F m k := by
  have hZ := (measurable_geneticValue α h.measurable).aemeasurable (μ := P)
  have hS : ((2 * additiveVariance α ε) • F).PosSemidef :=
    h.posDef.posSemidef.smul (mul_nonneg zero_le_two (additiveVariance_nonneg α h.mem_Icc))
  have hcov := covariance_map (μ := P) (X := fun x : EuclideanSpace ℝ ι => x m)
    (Y := fun x : EuclideanSpace ℝ ι => x k) (by fun_prop) (by fun_prop) hZ
  rw [h.map_geneticValue α, covariance_eval_multivariateGaussian hS] at hcov
  simpa [Function.comp_def] using hcov.symm

/-- **Centering matrix that drops the last population.** For $M = n + 1$ populations,
`centering n` is the real $(M - 1) \times M$ matrix whose entry in row `i` and column
`Fin.castSucc i` is $(M - 1) / M$ and whose other entries are $-1 / M$.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, Equation (16). -/
noncomputable def centering (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  of fun i j => if j = i.castSucc then (n : ℝ) / (n + 1) else -1 / (n + 1)

private theorem centering_apply (n : ℕ) (i : Fin n) (j : Fin (n + 1)) :
    centering n i j = (if j = i.castSucc then 1 else 0) - 1 / (n + 1) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [centering, of_apply]
  split_ifs <;> field_simp <;> ring

/-- **Centering subtracts the mean and drops the last entry.** For $M = n + 1$ populations and
every vector $z \in \mathbb R^M$, entry `i` of `centering n *ᵥ z` is
$z_i - \frac1M \sum_j z_j$, for `i` among the first $M - 1$ populations.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, the section "Fitting the Model and Standardizing the
Estimated Genetic Values" and Equation (16). -/
theorem centering_mulVec (n : ℕ) (z : Fin (n + 1) → ℝ) (i : Fin n) :
    (centering n *ᵥ z) i = z i.castSucc - (∑ j, z j) / (n + 1) := by
  simp only [mulVec, dotProduct, centering_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Centered drift matrix.** For $M = n + 1$ populations with drift matrix $\mathbf F$, the
centered $(M - 1) \times (M - 1)$ matrix is $T \mathbf F T^\top$, where $T$ is
`centering n`.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, the section "Fitting the Model and Standardizing the
Estimated Genetic Values" and Equations (16) and (17). -/
noncomputable def centeredDrift {n : ℕ} (F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  centering n * F * (centering n)ᵀ

private theorem vecMul_centering_castSucc {n : ℕ} (v : Fin n → ℝ) (k : Fin n) :
    (v ᵥ* centering n) k.castSucc = v k - (∑ i, v i) / (n + 1) := by
  simp only [vecMul, dotProduct, centering_apply, mul_sub, Finset.sum_sub_distrib, mul_ite,
    mul_one, mul_zero, Fin.castSucc_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem vecMul_centering_last {n : ℕ} (v : Fin n → ℝ) :
    (v ᵥ* centering n) (Fin.last n) = -((∑ i, v i) / (n + 1)) := by
  simp only [vecMul, dotProduct, centering_apply, (Fin.castSucc_lt_last _).ne', ite_false,
    zero_sub, mul_neg, Finset.sum_neg_distrib, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The centered drift matrix is positive definite.** For $M = n + 1$ populations, if the
drift matrix $\mathbf F$ is positive definite, then so is $T \mathbf F T^\top$.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, Equation (5), which takes the Cholesky decomposition of
this matrix. -/
theorem posDef_centeredDrift {n : ℕ} {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hF : F.PosDef) : (centeredDrift F).PosDef := by
  have hinj : Function.Injective fun v : Fin n → ℝ => v ᵥ* centering n := by
    intro u w huw
    have hz : (u - w) ᵥ* centering n = 0 := by
      rw [sub_vecMul]
      exact sub_eq_zero.2 huw
    have hs : (∑ i, (u - w) i) / (n + 1) = 0 := by
      simpa [vecMul_centering_last] using congrFun hz (Fin.last n)
    funext k
    have hk := congrFun hz k.castSucc
    rw [vecMul_centering_castSucc, hs, sub_zero] at hk
    simpa [sub_eq_zero] using hk
  simpa [centeredDrift, conjTranspose_eq_transpose_of_trivial] using
    hF.mul_mul_conjTranspose_same hinj

/-- **Cholesky factor of the centered drift matrix.** For $M = n + 1$ populations with a
positive definite drift matrix $\mathbf F$, there is a lower triangular real
$(M - 1) \times (M - 1)$ matrix $\mathbf C$ with positive diagonal entries and
$\mathbf C \mathbf C^\top = T \mathbf F T^\top$.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, Equation (5). -/
theorem exists_cholesky_centeredDrift {n : ℕ} {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hF : F.PosDef) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ,
      C.IsLowerTriangular ∧ (∀ i, 0 < C i i) ∧ C * Cᵀ = centeredDrift F := by
  obtain ⟨R, ⟨hR, hdiag, hRR⟩, -⟩ := (cholesky_factorization _).1 (posDef_centeredDrift hF)
  exact ⟨Rᵀ, hR.transpose, hdiag, by rw [transpose_transpose, hRR]⟩

/-- **Neutral law of the centered genetic values.** In the neutral drift model under a probability
measure, with $M = n + 1$ populations and drift matrix $\mathbf F$, the vector $\mathbf Z'$ obtained
from the estimated genetic values by subtracting their mean and dropping the last entry has law
$\mathrm{MVN}(\mathbf 0, 2 V_A T \mathbf F T^\top)$.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, the section "Fitting the Model and Standardizing the
Estimated Genetic Values" and Equation (16). -/
theorem IsNeutralDrift.map_centering {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : κ → ℝ} {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {p : κ → Ω → EuclideanSpace ℝ (Fin (n + 1))} (h : IsNeutralDrift P ε F p) (α : κ → ℝ) :
    P.map (fun ω => toEuclideanLin (centering n) (geneticValue α fun ℓ => p ℓ ω)) =
      multivariateGaussian 0 ((2 * additiveVariance α ε) • centeredDrift F) := by
  have hZ := (measurable_geneticValue α h.measurable).aemeasurable (μ := P)
  have hS : ((2 * additiveVariance α ε) • F).PosSemidef :=
    h.posDef.posSemidef.smul (mul_nonneg zero_le_two (additiveVariance_nonneg α h.mem_Icc))
  change P.map (toEuclideanLin (centering n) ∘ fun ω => geneticValue α fun ℓ => p ℓ ω) = _
  rw [← AEMeasurable.map_map_of_aemeasurable
    (MetaMathlibExt.continuous_toEuclideanLin _).measurable.aemeasurable hZ, h.map_geneticValue α,
    MetaMathlibExt.map_toEuclideanLin_multivariateGaussian _ _ hS]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  congr 1
  · ext i
    simp [centering_mulVec, mul_div_cancel_left₀ _ hn]
  · simp [centeredDrift, Matrix.mul_smul, Matrix.smul_mul]

/-- **Standardized genetic values.** For a real $(M - 1) \times (M - 1)$ matrix $\mathbf C$,
an additive variance $V_A$ and a vector $\mathbf Z' \in \mathbb R^{M - 1}$, the standardized
vector is $\mathbf X = \mathbf C^{-1} \mathbf Z' / \sqrt{2 V_A}$, where $\mathbf C^{-1}$ is
Mathlib's `C⁻¹`, the inverse matrix when `C` is invertible.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, Equation (6). -/
noncomputable def standardize {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (VA : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (√(2 * VA))⁻¹ • toEuclideanLin C⁻¹ z

/-- **Neutral law of the standardized genetic values.** In the neutral drift model under a
probability measure, with $M = n + 1$ populations and drift matrix $\mathbf F$, suppose that
$V_A > 0$ and that $\mathbf C \mathbf C^\top = T \mathbf F T^\top$. Then the standardized centered
genetic values $\mathbf X = \mathbf C^{-1} \mathbf Z' / \sqrt{2 V_A}$ have law
$\mathrm{MVN}(\mathbf 0, \mathbf I_{M - 1})$.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, Equations (5) and (6) and the sentence after Equation (6). -/
theorem IsNeutralDrift.map_standardize {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : κ → ℝ} {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {p : κ → Ω → EuclideanSpace ℝ (Fin (n + 1))} (h : IsNeutralDrift P ε F p) {α : κ → ℝ}
    (hVA : 0 < additiveVariance α ε) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C * Cᵀ = centeredDrift F) :
    P.map (fun ω => standardize C (additiveVariance α ε)
        (toEuclideanLin (centering n) (geneticValue α fun ℓ => p ℓ ω))) =
      multivariateGaussian 0 1 := by
  set V := additiveVariance α ε
  set c : ℝ := (√(2 * V))⁻¹
  have hZ := (measurable_geneticValue α h.measurable).aemeasurable (μ := P)
  have hY : AEMeasurable (fun ω => toEuclideanLin (centering n) (geneticValue α fun ℓ => p ℓ ω))
      P :=
    (MetaMathlibExt.continuous_toEuclideanLin _).measurable.comp_aemeasurable hZ
  have hF' : (centeredDrift F).PosDef := posDef_centeredDrift h.posDef
  have hS : ((2 * V) • centeredDrift F).PosSemidef :=
    hF'.posSemidef.smul (mul_nonneg zero_le_two hVA.le)
  have hdet : IsUnit C.det := by
    have hu : IsUnit (C * Cᵀ).det := (isUnit_iff_isUnit_det _).1 (hC ▸ hF'.isUnit)
    rw [det_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  have hstd : (fun z => standardize C V z) = toEuclideanLin (c • C⁻¹) := by
    funext z
    simp [standardize, c, map_smul]
  have hc : c * (2 * V * c) = 1 := by
    have h2V : 0 < 2 * V := by positivity
    have hsq : √(2 * V) * √(2 * V) = 2 * V := Real.mul_self_sqrt h2V.le
    have hne : √(2 * V) ≠ 0 := (Real.sqrt_pos.2 h2V).ne'
    simp only [c]
    field_simp
    linarith
  change P.map ((fun z => standardize C V z) ∘
    fun ω => toEuclideanLin (centering n) (geneticValue α fun ℓ => p ℓ ω)) = _
  rw [hstd, ← AEMeasurable.map_map_of_aemeasurable
    (MetaMathlibExt.continuous_toEuclideanLin _).measurable.aemeasurable hY,
    h.map_centering α, MetaMathlibExt.map_toEuclideanLin_multivariateGaussian _ _ hS]
  congr 1
  · simp
  · have hCC : C⁻¹ * (C * Cᵀ) * C⁻¹ᵀ = 1 := by
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul, ← transpose_mul,
        nonsing_inv_mul _ hdet, transpose_one]
    rw [← hC]
    calc (c • C⁻¹) * ((2 * V) • (C * Cᵀ)) * (c • C⁻¹)ᵀ
        = (c * (2 * V * c)) • (C⁻¹ * (C * Cᵀ) * C⁻¹ᵀ) := by
          simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [hc, hCC, one_smul]

end Domains.Biology.PopulationGenetics.GeneticValueDrift
