/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import MathlibExt.Probability.Statistics.LinearModel.AffineMMSE

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Kernel.CondDistrib
import MathlibExt.Analysis.Matrix.Measurable
import MathlibExt.Probability.Statistics.LinearModel.RandomDesign

/-!
# Reliability matrix for phylogenetic generalized least squares

In a regression across $n$ species on $p$ predictors, the true design $D_t$, the design error
$U$, the residual $r_t$ and the response error $e_y$ are centred Gaussian random quantities, with
covariance matrices $V_d$ and $V_u$ for $\mathrm{vec}\, D_t$ and $\mathrm{vec}\, U$ and $V_t$ and
$V_e$ for $r_t$ and $e_y$; $D_t$ is independent of $U$, $r_t$ of $e_y$, and $(D_t, U)$ of
$(r_t, e_y)$. Let $D_o = D_t + U$ be the observed design, $Y_o = D_t \beta + r_t + e_y$ the
observed response, $V = V_t + V_e$, $V_o = V_d + V_u$, and $\hat\beta$ the generalized least
squares (GLS) estimator computed from $D_o$ and $Y_o$.
`WantedExt.Biology.ReliabilityMatrixWanted.reliabilityMatrix_conditionalMean` states that, when
$V$ and $V_o$ are nonsingular, the GLS Gram matrix $D_o^\top V^{-1} D_o$ is almost surely
nonsingular and $\hat\beta$ is integrable, $\hat\beta$ has conditional mean $K \beta$ given
$D_o$, where $K$ is the reliability matrix; and that, when moreover $K^{-1} \hat\beta$ is
integrable, it has conditional mean $\beta$ at almost every observed design for which $K$ is
invertible. The proof uses neither $n > 0$ and $p > 0$, nor that $V_t$ and $V_e$ are the
covariance matrices of $r_t$ and $e_y$, nor that $r_t$ and $e_y$ are independent, nor that $V$
is nonsingular.

## Proof outline

Write $\hat\beta = A(D_o) D_t \beta + A(D_o)(r_t + e_y)$ with $A(D) = (D^\top V^{-1} D)^{-1}
D^\top V^{-1}$. Conditioning on the pair $(D_t, U)$ removes the response errors, which are
independent of that pair and centred. Wherever the GLS Gram matrix is nonsingular,
$A(D_o) D_o = I$, so $A(D_o) D_t \beta = K \beta - A(D_o) Z$ with
$Z = (U - \mathrm{vec}^{-1}(V_u V_o^{-1} \mathrm{vec}\, D_o)) \beta$. The regression residual
$\mathrm{vec}\, U - V_u V_o^{-1} \mathrm{vec}\, D_o$ is jointly Gaussian with $\mathrm{vec}\, D_o$
and uncorrelated with it, hence independent of $D_o$, so conditioning on $D_o$ removes $Z$.
Both steps use the same fact: if $Z$ is independent of $X$, integrable and centred, and
$c(X) + B(X) Z$ is integrable, then $c(X)$ is its conditional expectation given $X$.

## References

* K. Bartoszek, *Multivariate Aspects of Phylogenetic Comparative Methods*, arXiv:2412.09325v1,
  Section 3.1, eqs. (3.1)–(3.2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace WantedExt.Biology.ReliabilityMatrixWanted

open MathlibExt.Probability.Statistics.LinearModel.AffineMMSE

section Measurability

variable {α : Type*} [MeasurableSpace α]

/- A product of measurable matrix-valued maps is measurable. -/
private theorem measurable_matrix_mul {l m q : Type*} [Fintype m] {f : α → Matrix l m ℝ}
    {g : α → Matrix m q ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x * g x :=
  Matrix.measurable_iff.2 fun _ _ => by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun _ _ => hf.eval_matrix.mul hg.eval_matrix

/- A measurable matrix-valued map applied to a measurable vector-valued map is measurable. -/
private theorem measurable_mulVec {q m : Type*} [Fintype m] {B : α → Matrix q m ℝ}
    {v : α → m → ℝ} (hB : Measurable B) (hv : Measurable v) :
    Measurable fun x => B x *ᵥ v x := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ =>
    hB.eval_matrix.mul ((measurable_pi_apply j).comp hv)

/- An integrable random vector whose mean vector is zero has integral zero. -/
private theorem integral_eq_zero_of_vectorMean_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι] {X : Ω → ι → ℝ} (hX : Integrable X μ)
    (h0 : vectorMean μ X = 0) : ∫ ω, X ω ∂μ = 0 := by
  funext i
  rw [eval_integral hX.eval i]
  exact congrFun h0 i

end Measurability

section Freezing

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace 𝒳] {q m : Type*} [Fintype q] [Fintype m]

/- If `X`, `Z`, `c` and `B` are measurable, `Z` is independent of `X`, integrable and centred,
and `c X + B X Z` is integrable, then `c X` is integrable and is the conditional expectation of
`c X + B X Z` given `X`. -/
private theorem condExp_add_mulVec_of_indepFun {X : Ω → 𝒳} {Z : Ω → m → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hind : IndepFun X Z μ)
    (hZi : Integrable Z μ) (hZ0 : ∫ ω, Z ω ∂μ = 0)
    {c : 𝒳 → q → ℝ} {B : 𝒳 → Matrix q m ℝ} (hc : Measurable c) (hB : Measurable B)
    (hint : Integrable (fun ω => c (X ω) + B (X ω) *ᵥ Z ω) μ) :
    Integrable (fun ω => c (X ω)) μ ∧
      μ[fun ω => c (X ω) + B (X ω) *ᵥ Z ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        fun ω => c (X ω) := by
  set f : 𝒳 × (m → ℝ) → q → ℝ := fun p => c p.1 + B p.1 *ᵥ p.2 with hf
  have hfm : Measurable f :=
    (hc.comp measurable_fst).add (measurable_mulVec (hB.comp measurable_fst) measurable_snd)
  have h1 := condExp_prod_ae_eq_integral_condDistrib₀ (μ := μ) hX hZ.aemeasurable
    hfm.aestronglyMeasurable hint
  have h2 := ae_of_ae_map hX.aemeasurable
    (condDistrib_ae_eq_const_of_indepFun (μ := μ) hX.aemeasurable hind ⟨hZ.aemeasurable, rfl⟩)
  have hZmap : Integrable (fun z : m → ℝ => z) (μ.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).2 hZi
  have hval : ∀ x, ∫ z, f (x, z) ∂(μ.map Z) = c x := by
    intro x
    simp only [hf]
    have hBi : Integrable (fun z => B x *ᵥ z) (μ.map Z) :=
      ((Matrix.mulVecLin (B x)).toContinuousLinearMap).integrable_comp hZmap
    rw [integral_add (integrable_const _) hBi, integral_const, probReal_univ, one_smul]
    have hL := ((Matrix.mulVecLin (B x)).toContinuousLinearMap).integral_comp_comm hZmap
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at hL
    have hm : ∫ z, z ∂(μ.map Z) = ∫ ω, Z ω ∂μ :=
      integral_map (f := fun z : m → ℝ => z) hZ.aemeasurable aestronglyMeasurable_id
    rw [hL, hm, hZ0, Matrix.mulVec_zero, add_zero]
  have h3 : μ[fun ω => c (X ω) + B (X ω) *ᵥ Z ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => c (X ω) := by
    filter_upwards [h1, h2] with ω hω hω'
    rw [hω, hω', Kernel.const_apply, hval]
  exact ⟨integrable_condExp.congr h3, h3⟩

end Freezing

section Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/- If `X` and `Y` are independent Gaussian vectors with covariance matrices `VX` and `VY` and
`VX + VY` is invertible, the residual `Y - VY (VX + VY)⁻¹ (X + Y)` is independent of `X + Y`. -/
private theorem indepFun_sub_mulVec_add {X Y : Ω → ι → ℝ}
    (hX : HasGaussianLaw X μ) (hY : HasGaussianLaw Y μ) (hXY : IndepFun X Y μ)
    {VX VY : Matrix ι ι ℝ} (hCX : crossCovariance μ X X = VX)
    (hCY : crossCovariance μ Y Y = VY) (hV : IsUnit (VX + VY).det) :
    IndepFun (fun ω => Y ω - (VY * (VX + VY)⁻¹) *ᵥ (X ω + Y ω)) (fun ω => X ω + Y ω) μ := by
  set C := VY * (VX + VY)⁻¹ with hC
  have hJ : HasGaussianLaw (fun ω => (X ω, Y ω)) μ := IndepFun.hasGaussianLaw hX hY hXY
  let L : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] ((ι → ℝ) × (ι → ℝ)) :=
    { toFun := fun p => (p.2 - C *ᵥ (p.1 + p.2), p.1 + p.2)
      map_add' := fun p q => by
        ext i <;> simp [Matrix.mulVec_add] <;> ring
      map_smul' := fun c p => by
        ext i <;> simp [Matrix.mulVec_smul, ← smul_add] <;> ring }
  have hJ' : HasGaussianLaw (fun ω => (Y ω - C *ᵥ (X ω + Y ω), X ω + Y ω)) μ :=
    hJ.map_fun (LinearMap.toContinuousLinearMap L)
  have hmX : ∀ i, MemLp (fun ω => X ω i) 2 μ := fun i =>
    (HasGaussianLaw.eval (X := fun i ω => X ω i) hX i).memLp_two
  have hmY : ∀ i, MemLp (fun ω => Y ω i) 2 μ := fun i =>
    (HasGaussianLaw.eval (X := fun i ω => Y ω i) hY i).memLp_two
  have h0 : ∀ k j, cov[fun ω => X ω k, fun ω => Y ω j; μ] = 0 := fun k j =>
    (hXY.comp (measurable_pi_apply k) (measurable_pi_apply j)).covariance_eq_zero (hmX k) (hmY j)
  have hVX : ∀ k j, cov[fun ω => X ω k, fun ω => X ω j; μ] = VX k j := fun k j => by
    rw [← hCX]; rfl
  have hVY : ∀ k j, cov[fun ω => Y ω k, fun ω => Y ω j; μ] = VY k j := fun k j => by
    rw [← hCY]; rfl
  refine HasGaussianLaw.indepFun_of_covariance_eval
    (X := fun i ω => (Y ω - C *ᵥ (X ω + Y ω)) i) (Y := fun j ω => (X ω + Y ω) j) hJ' ?_
  intro i j
  have hXYk : ∀ k, MemLp (fun ω => X ω k + Y ω k) 2 μ := fun k => (hmX k).add (hmY k)
  have hsum : ∀ k, MemLp (fun ω => C i k * (X ω k + Y ω k)) 2 μ := fun k =>
    (hXYk k).const_mul _
  simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [covariance_fun_sub_left (hmY i) (memLp_finsetSum _ fun k _ => hsum k) (hXYk j),
    covariance_fun_sum_left hsum (hXYk j)]
  simp only [covariance_const_mul_left]
  have haddr : ∀ {F G H : Ω → ℝ}, MemLp F 2 μ → MemLp G 2 μ → MemLp H 2 μ →
      cov[F, fun ω => G ω + H ω; μ] = cov[F, G; μ] + cov[F, H; μ] :=
    fun hF hG hH => covariance_add_right hF hG hH
  have haddl : ∀ {F G H : Ω → ℝ}, MemLp F 2 μ → MemLp G 2 μ → MemLp H 2 μ →
      cov[fun ω => F ω + G ω, H; μ] = cov[F, H; μ] + cov[G, H; μ] :=
    fun hF hG hH => covariance_add_left hF hG hH
  have hterm : ∀ k, cov[fun ω => X ω k + Y ω k, fun ω => X ω j + Y ω j; μ] = VX k j + VY k j := by
    intro k
    rw [haddl (hmX k) (hmY k) (hXYk j), haddr (hmX k) (hmX j) (hmY j),
      haddr (hmY k) (hmX j) (hmY j), hVX, hVY, h0, covariance_comm (fun ω => Y ω k), h0]
    ring
  have hfirst : cov[fun ω => Y ω i, fun ω => X ω j + Y ω j; μ] = VY i j := by
    rw [haddr (hmY i) (hmX j) (hmY j), covariance_comm (fun ω => Y ω i), h0, hVY, zero_add]
  simp only [hterm, hfirst]
  have hinv : C * (VX + VY) = VY := by
    rw [hC, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hV, Matrix.mul_one]
  have := congrFun (congrFun hinv i) j
  simp only [Matrix.mul_apply, Matrix.add_apply] at this
  linarith [this]

end Gaussian

-- The statement's `∀` binders `hGram`, `hIntegrable` and `hCorrectedIntegrable` keep the wanted
-- statement's names, which the statement itself never refers to.
set_option linter.unusedVariables false in
/-- In a regression across finitely many species, the true design, predictor measurement error,
residual and response measurement error are independent centred Gaussian random quantities with
arbitrary covariance matrices. The observed GLS estimator `β̂` has conditional mean `K β` given
the observed design `D_o = D_t + U`, where `K` is the reliability matrix
`K = I - (D_oᵀ V⁻¹ D_o)⁻¹ D_oᵀ V⁻¹ vec⁻¹(V_u V_o⁻¹ vec D_o)`, with `V = V_t + V_e` the total
response covariance and `V_o = V_d + V_u` the observed-design covariance. The corrected
estimator `K⁻¹ β̂` has conditional mean `β` at almost every observed design for which `K` is
invertible.

`Matrix.vec` stacks columns, indexed by predictor–species pairs; the map sending a vector `v`
to the matrix with entries `v (j, i)` is its inverse. The model requires nonsingular total
response and observed-design covariances, and an almost surely nonsingular observed GLS Gram
matrix. Integrability of the naive estimator, and of the corrected estimator for the refinement,
is explicit because the inverses are random and Bochner conditional expectation requires it.
No diagonal covariance or independence between species or between predictors is assumed.

Sources: T. F. Hansen and K. Bartoszek, "Interpreting the evolutionary regression: the interplay
between observational and biological errors in phylogenetic comparative studies", Systematic
Biology 61 (2012), 413–425, https://doi.org/10.1093/sysbio/syr122;
K. Bartoszek, "Multivariate Aspects of Phylogenetic Comparative Methods", Section 3.1,
eqs. (3.1)–(3.2),
https://doi.org/10.48550/arXiv.2412.09325. -/
public theorem reliabilityMatrix_conditionalMean {Ω : Type*} [MeasurableSpace Ω]
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (β : Fin p → ℝ)
    (D_t U : Ω → Matrix (Fin n) (Fin p) ℝ) (r_t e_y : Ω → Fin n → ℝ)
    (V_t V_e : Matrix (Fin n) (Fin n) ℝ)
    (V_d V_u : Matrix (Fin p × Fin n) (Fin p × Fin n) ℝ)
    (hD : Measurable D_t) (hU : Measurable U)
    (hr : Measurable r_t) (he : Measurable e_y)
    (hGaussianD : HasGaussianLaw (fun ω => Matrix.vec (D_t ω)) μ)
    (hGaussianU : HasGaussianLaw (fun ω => Matrix.vec (U ω)) μ)
    (hGaussianr : HasGaussianLaw r_t μ) (hGaussiane : HasGaussianLaw e_y μ)
    (hMeanD : vectorMean μ (fun ω => Matrix.vec (D_t ω)) = 0)
    (hMeanU : vectorMean μ (fun ω => Matrix.vec (U ω)) = 0)
    (hMeanr : vectorMean μ r_t = 0) (hMeane : vectorMean μ e_y = 0)
    (hCovD : crossCovariance μ (fun ω => Matrix.vec (D_t ω))
      (fun ω => Matrix.vec (D_t ω)) = V_d)
    (hCovU : crossCovariance μ (fun ω => Matrix.vec (U ω))
      (fun ω => Matrix.vec (U ω)) = V_u)
    (hCovr : crossCovariance μ r_t r_t = V_t)
    (hCove : crossCovariance μ e_y e_y = V_e)
    (hDesignError : IndepFun D_t U μ)
    (hResponseErrors : IndepFun r_t e_y μ)
    (hDesignResponse : IndepFun (fun ω => (D_t ω, U ω)) (fun ω => (r_t ω, e_y ω)) μ)
    (hV : IsUnit (V_t + V_e).det) (hVo : IsUnit (V_d + V_u).det) :
    let Y_t := fun ω => D_t ω *ᵥ β + r_t ω
    let Y_o := fun ω => Y_t ω + e_y ω
    let D_o := fun ω => D_t ω + U ω
    let V := V_t + V_e
    let V_o := V_d + V_u
    let A := fun ω => ((D_o ω)ᵀ * V⁻¹ * D_o ω)⁻¹ * (D_o ω)ᵀ * V⁻¹
    let β_hat := fun ω => A ω *ᵥ Y_o ω
    let K : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω =>
      1 - A ω * Matrix.of (fun i j => ((V_u * V_o⁻¹) *ᵥ Matrix.vec (D_o ω)) (j, i))
    let corrected := fun ω => (K ω)⁻¹ *ᵥ β_hat ω
    let mD := MeasurableSpace.comap D_o inferInstance
    ∀ (hGram : ∀ᵐ ω ∂μ, IsUnit ((D_o ω)ᵀ * V⁻¹ * D_o ω).det)
      (hIntegrable : Integrable β_hat μ),
      (condExp mD μ β_hat =ᵐ[μ] fun ω => K ω *ᵥ β) ∧
      (∀ (hCorrectedIntegrable : Integrable corrected μ),
        ∀ᵐ ω ∂μ, IsUnit (K ω).det → condExp mD μ corrected ω = β) := by
  have _ := hn
  have _ := hp
  have _ := hCovr
  have _ := hCove
  have _ := hResponseErrors
  have _ := hV
  intro Y_t Y_o D_o V V_o A β_hat K corrected
  dsimp only
  intro hGram hIntegrable
  -- Measurability of the maps of the design.
  have hadd : Measurable fun q : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ =>
      q.1 + q.2 :=
    Matrix.measurable_iff.2 fun _ _ => measurable_fst.eval_matrix.add measurable_snd.eval_matrix
  have hvec : Measurable (Matrix.vec : Matrix (Fin n) (Fin p) ℝ → Fin p × Fin n → ℝ) :=
    measurable_pi_iff.2 fun _ => Matrix.measurable_apply
  have htr : Measurable fun d : Matrix (Fin n) (Fin p) ℝ => dᵀ :=
    Matrix.measurable_iff.2 fun _ _ => Matrix.measurable_apply
  let Af : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin p) (Fin n) ℝ :=
    fun d => (dᵀ * V⁻¹ * d)⁻¹ * dᵀ * V⁻¹
  let Mf : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ :=
    fun d => Matrix.of fun i j => ((V_u * V_o⁻¹) *ᵥ Matrix.vec d) (j, i)
  let Kf : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ := fun d => 1 - Af d * Mf d
  have hAf : Measurable Af := by
    have hG : Measurable fun d : Matrix (Fin n) (Fin p) ℝ => dᵀ * V⁻¹ * d :=
      measurable_matrix_mul (measurable_matrix_mul htr measurable_const) measurable_id
    exact measurable_matrix_mul
      (measurable_matrix_mul
        (MathlibExt.Analysis.Matrix.Measurable.measurable_matrix_inv.comp hG) htr)
      measurable_const
  have hMf : Measurable Mf :=
    Matrix.measurable_iff.2 fun i j =>
      (measurable_pi_apply (j, i)).comp (measurable_mulVec measurable_const hvec)
  have hKf : Measurable Kf :=
    Matrix.measurable_iff.2 fun _ _ =>
      measurable_const.sub (measurable_matrix_mul hAf hMf).eval_matrix
  have hKinv : Measurable fun d => (Kf d)⁻¹ :=
    MathlibExt.Analysis.Matrix.Measurable.measurable_matrix_inv.comp hKf
  -- The response errors, independent of the pair `(D_t, U)` and centred.
  let P : Ω → Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ := fun ω => (D_t ω, U ω)
  have hPm : Measurable P := hD.prodMk hU
  have hDo : Measurable D_o := hadd.comp hPm
  let R : Ω → Fin n → ℝ := fun ω => r_t ω + e_y ω
  have hRm : Measurable R := hr.add he
  have hRind : IndepFun P R μ :=
    hDesignResponse.comp measurable_id (measurable_fst.add measurable_snd)
  have hRint : Integrable R μ := hGaussianr.integrable.add hGaussiane.integrable
  have hR0 : ∫ ω, R ω ∂μ = 0 := by
    rw [integral_add hGaussianr.integrable hGaussiane.integrable,
      integral_eq_zero_of_vectorMean_eq_zero hGaussianr.integrable hMeanr,
      integral_eq_zero_of_vectorMean_eq_zero hGaussiane.integrable hMeane, add_zero]
  have hle : MeasurableSpace.comap D_o inferInstance ≤ MeasurableSpace.comap P inferInstance := by
    have hcomp : D_o = (fun q : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ =>
        q.1 + q.2) ∘ P := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hadd.comap_le
  -- The Gaussian regression residual of the design error, independent of `D_o`.
  let W : Ω → Fin p × Fin n → ℝ :=
    fun ω => Matrix.vec (U ω) - (V_u * V_o⁻¹) *ᵥ (Matrix.vec (D_t ω) + Matrix.vec (U ω))
  have hWind : IndepFun W (fun ω => Matrix.vec (D_t ω) + Matrix.vec (U ω)) μ :=
    indepFun_sub_mulVec_add hGaussianD hGaussianU (hDesignError.comp hvec hvec) hCovD hCovU hVo
  let g : (Fin p × Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w i => ∑ j, w (j, i) * β j
        map_add' := fun w w' => by
          funext i
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c w => by
          funext i
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  let Z : Ω → Fin n → ℝ := fun ω => g (W ω)
  have hWm : Measurable W :=
    (hvec.comp hU).sub (measurable_mulVec measurable_const
      ((hvec.comp hD).add (hvec.comp hU)))
  have hZm : Measurable Z := g.continuous.measurable.comp hWm
  have hZind : IndepFun D_o Z μ := by
    have hof : Measurable fun v : Fin p × Fin n → ℝ =>
        (Matrix.of fun i j => v (j, i) : Matrix (Fin n) (Fin p) ℝ) :=
      Matrix.measurable_iff.2 fun i j => measurable_pi_apply (j, i)
    have h := (hWind.comp g.continuous.measurable hof).symm
    convert h using 1
    · funext ω
      ext i j
      simp [D_o, Matrix.vec]
    · rfl
  have hWint : Integrable W μ :=
    hGaussianU.integrable.sub
      ((Matrix.mulVecLin (V_u * V_o⁻¹)).toContinuousLinearMap.integrable_comp
        (hGaussianD.integrable.add hGaussianU.integrable))
  have hZint : Integrable Z μ := g.integrable_comp hWint
  have hZ0 : ∫ ω, Z ω ∂μ = 0 := by
    have hW0 : ∫ ω, W ω ∂μ = 0 := by
      have hDUi : Integrable (fun ω => Matrix.vec (D_t ω) + Matrix.vec (U ω)) μ :=
        hGaussianD.integrable.add hGaussianU.integrable
      have hCi : Integrable
          (fun ω => (V_u * V_o⁻¹) *ᵥ (Matrix.vec (D_t ω) + Matrix.vec (U ω))) μ :=
        (Matrix.mulVecLin (V_u * V_o⁻¹)).toContinuousLinearMap.integrable_comp hDUi
      have hL := (Matrix.mulVecLin (V_u * V_o⁻¹)).toContinuousLinearMap.integral_comp_comm hDUi
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at hL
      change ∫ ω, (Matrix.vec (U ω) -
        (V_u * V_o⁻¹) *ᵥ (Matrix.vec (D_t ω) + Matrix.vec (U ω))) ∂μ = 0
      rw [integral_sub hGaussianU.integrable hCi, hL,
        integral_add hGaussianD.integrable hGaussianU.integrable,
        integral_eq_zero_of_vectorMean_eq_zero hGaussianD.integrable hMeanD,
        integral_eq_zero_of_vectorMean_eq_zero hGaussianU.integrable hMeanU, add_zero,
        Matrix.mulVec_zero, sub_zero]
    rw [g.integral_comp_comm hWint, hW0, map_zero]
  -- The identity behind the reliability matrix, wherever the GLS Gram matrix is nonsingular.
  let c₁ : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ → Fin p → ℝ :=
    fun q => Af (q.1 + q.2) *ᵥ (q.1 *ᵥ β)
  have hc₁ : Measurable c₁ :=
    measurable_mulVec (hAf.comp hadd) (measurable_mulVec measurable_fst measurable_const)
  have hident : (fun ω => c₁ (P ω)) =ᵐ[μ]
      fun ω => Kf (D_o ω) *ᵥ β + (-Af (D_o ω)) *ᵥ Z ω := by
    filter_upwards [hGram] with ω hω
    have hAd : Af (D_o ω) * D_o ω = 1 := by
      have : Af (D_o ω) * D_o ω =
          ((D_o ω)ᵀ * V⁻¹ * D_o ω)⁻¹ * ((D_o ω)ᵀ * V⁻¹ * D_o ω) := by
        simp only [Af, Matrix.mul_assoc]
      rw [this, Matrix.nonsing_inv_mul _ hω]
    have hUβ : U ω *ᵥ β = Mf (D_o ω) *ᵥ β + Z ω := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Mf, Matrix.of_apply, Z, g, W,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
        D_o, Matrix.vec_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.vec]
      ring
    have hDt : D_t ω = D_o ω - U ω := by simp [D_o]
    change Af (D_o ω) *ᵥ (D_t ω *ᵥ β) = (1 - Af (D_o ω) * Mf (D_o ω)) *ᵥ β +
      (-Af (D_o ω)) *ᵥ Z ω
    rw [hDt]
    simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, hUβ, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      hAd, Matrix.one_mulVec, Matrix.neg_mulVec]
    abel
  let B₁ : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ → Matrix (Fin p) (Fin n) ℝ :=
    fun q => Af (q.1 + q.2)
  have hB₁ : Measurable B₁ := hAf.comp hadd
  have hβ : β_hat = fun ω => c₁ (P ω) + B₁ (P ω) *ᵥ R ω := by
    funext ω
    simp only [β_hat, Y_o, Y_t, c₁, B₁, P, R, A, Af, D_o, ← Matrix.mulVec_add, add_assoc]
  -- Condition on `(D_t, U)`, then on `D_o`.
  have hint₁ : Integrable (fun ω => c₁ (P ω) + B₁ (P ω) *ᵥ R ω) μ := hβ ▸ hIntegrable
  obtain ⟨hc₁int, hstep1⟩ :=
    condExp_add_mulVec_of_indepFun hPm hRm hRind hRint hR0 hc₁ hB₁ hint₁
  have hint₂ : Integrable (fun ω => Kf (D_o ω) *ᵥ β + (-Af (D_o ω)) *ᵥ Z ω) μ :=
    hc₁int.congr hident
  have hc₂ : Measurable fun d => Kf d *ᵥ β := measurable_mulVec hKf measurable_const
  have hB₂ : Measurable fun d => -Af d :=
    Matrix.measurable_iff.2 fun _ _ => hAf.eval_matrix.neg
  obtain ⟨-, hstep2⟩ := condExp_add_mulVec_of_indepFun (c := fun d => Kf d *ᵥ β)
    (B := fun d => -Af d) hDo hZm hZind hZint hZ0 hc₂ hB₂ hint₂
  refine ⟨?_, ?_⟩
  · refine (condExp_condExp_of_le (μ := μ) (f := β_hat) hle hPm.comap_le).symm.trans ?_
    rw [hβ]
    exact (condExp_congr_ae hstep1).trans ((condExp_congr_ae hident).trans hstep2)
  · intro hCorrectedIntegrable
    let c₁' : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ → Fin p → ℝ :=
      fun q => (Kf (q.1 + q.2))⁻¹ *ᵥ c₁ q
    let B₁' : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ → Matrix (Fin p) (Fin n) ℝ :=
      fun q => (Kf (q.1 + q.2))⁻¹ * B₁ q
    have hc₁' : Measurable c₁' := measurable_mulVec (hKinv.comp hadd) hc₁
    have hB₁' : Measurable B₁' := measurable_matrix_mul (hKinv.comp hadd) hB₁
    have hcorr : corrected = fun ω => c₁' (P ω) + B₁' (P ω) *ᵥ R ω := by
      funext ω
      change (K ω)⁻¹ *ᵥ β_hat ω = _
      rw [hβ]
      simp only [c₁', B₁', Matrix.mulVec_add, Matrix.mulVec_mulVec]
      rfl
    have hint₁' : Integrable (fun ω => c₁' (P ω) + B₁' (P ω) *ᵥ R ω) μ :=
      hcorr ▸ hCorrectedIntegrable
    obtain ⟨hc₁'int, hstep1'⟩ :=
      condExp_add_mulVec_of_indepFun hPm hRm hRind hRint hR0 hc₁' hB₁' hint₁'
    have hident' : (fun ω => c₁' (P ω)) =ᵐ[μ] fun ω =>
        ((Kf (D_o ω))⁻¹ * Kf (D_o ω)) *ᵥ β + (-((Kf (D_o ω))⁻¹ * Af (D_o ω))) *ᵥ Z ω := by
      filter_upwards [hident] with ω hω
      change (Kf (D_o ω))⁻¹ *ᵥ c₁ (P ω) = _
      rw [hω, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_neg]
    have hc₂' : Measurable fun d => ((Kf d)⁻¹ * Kf d) *ᵥ β :=
      measurable_mulVec (measurable_matrix_mul hKinv hKf) measurable_const
    have hB₂' : Measurable fun d => -((Kf d)⁻¹ * Af d) :=
      Matrix.measurable_iff.2 fun _ _ => (measurable_matrix_mul hKinv hAf).eval_matrix.neg
    obtain ⟨-, hstep2'⟩ := condExp_add_mulVec_of_indepFun
      (c := fun d => ((Kf d)⁻¹ * Kf d) *ᵥ β) (B := fun d => -((Kf d)⁻¹ * Af d))
      hDo hZm hZind hZint hZ0 hc₂' hB₂' (hc₁'int.congr hident')
    have hfinal : condExp (MeasurableSpace.comap D_o inferInstance) μ corrected =ᵐ[μ]
        fun ω => ((Kf (D_o ω))⁻¹ * Kf (D_o ω)) *ᵥ β := by
      refine (condExp_condExp_of_le (μ := μ) (f := corrected) hle hPm.comap_le).symm.trans ?_
      rw [hcorr]
      exact (condExp_congr_ae hstep1').trans ((condExp_congr_ae hident').trans hstep2')
    filter_upwards [hfinal] with ω hω hK
    rw [hω]
    change ((K ω)⁻¹ * K ω) *ᵥ β = β
    rw [Matrix.nonsing_inv_mul _ hK, Matrix.one_mulVec]

end WantedExt.Biology.ReliabilityMatrixWanted
