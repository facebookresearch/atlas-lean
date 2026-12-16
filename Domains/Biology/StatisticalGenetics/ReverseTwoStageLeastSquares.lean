/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import MathlibExt.Probability.Statistics.LinearModel.Sampling
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import MathlibExt.Probability.Statistics.LinearModel.OLSConsistency
import MathlibExt.Probability.Statistics.MLEAsymptoticNormality

/-!
# Reverse two-stage least squares and its adjusted coefficient-of-determination correction

The outcome regression is fitted in the second sample and evaluated in the first. At the null,
reflecting the second sample's outcomes preserves the joint law and negates the reverse slope.
The uncorrected slope converges in probability to `θ R²`, where `R²` is the population first-stage
signal variance. This attenuation is not a finite-sample identity.

At sample sizes `n₁` and `n₂`, `correctedVariance` is the asymptotic variance of the unscaled
estimation error `θ̃ - θ`. Fang and Pan's Eq. (7) scales this error by `√n₂`, so the corresponding
population variance on their scale is `n₂ * correctedVariance`.

Fang and Pan's Eq. (8) assumes `n₂ / n₁ → φ ∈ (0, ∞)` for the oracle correction. Here the oracle
and adjusted-`R²` corrections are both asymptotically standard normal after centering and dividing
by `√correctedVariance`, without assuming a limiting sample-size ratio. The two leading scores
multiply the signal by the structural exposure error in the first sample and by the reduced-form
outcome error in the second. The weights on these independent standardized scores lie on the unit
circle, so every limiting pair of weights gives the same standard normal law. The degrees-of-freedom
adjustment contributes a vanishing remainder.

## References

* [L. Fang and W. Pan, *A Modification to Two-Stage Least Squares With Genetic Applications*
  (§2.1, Theorem 1, Eqs. (7)–(8))][fangPan2025reverse].
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology NNReal

namespace WantedExt.Biology.StatisticalGenetics.ReverseTwoStageLeastSquaresWanted

open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
open MathlibExt.Probability.Statistics.LinearModel

@[expose] public section Definitions

/-- The two observed samples: exposure and instruments in the first, outcome and instruments
in the second. -/
structure TwoSampleData (n₁ n₂ p : ℕ) where
  x₁ : Fin n₁ → ℝ
  Z₁ : Matrix (Fin n₁) (Fin p) ℝ
  y₂ : Fin n₂ → ℝ
  Z₂ : Matrix (Fin n₂) (Fin p) ℝ

/-- Regress the outcome sample on its instruments, predict outcomes in the exposure sample,
then regress those predictions on the observed exposures. -/
noncomputable def reverseSlope {n₁ n₂ p : ℕ} (d : TwoSampleData n₁ n₂ p) : ℝ :=
  dotProduct d.x₁ (d.Z₁.mulVec (olsEstimator d.Z₂ d.y₂)) / dotProduct d.x₁ d.x₁

/-- The ratio `(ε ⬝ᵥ ε) / (x ⬝ᵥ x)` of the squared norm of the first-stage structural errors to
the squared norm of the exposures: the unexplained exposure fraction. -/
noncomputable def unexplainedFraction {n : ℕ} (x ε : Fin n → ℝ) : ℝ :=
  dotProduct ε ε / dotProduct x x

/-- No-intercept, uncentered adjusted first-stage coefficient of determination with `p`
predictors. The degrees of freedom are `n` and `n - p`. -/
noncomputable def adjustedRSquared {n p : ℕ} (x : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  1 - (1 - dotProduct x (Z.mulVec (olsEstimator Z x)) / dotProduct x x) *
    (n : ℝ) / ((n : ℝ) - (p : ℝ))

/-- The two samples read off the observation maps `W`: exposure and instruments evaluated at the
points `W (0, i) ω` for `i < n₁`, outcome and instruments evaluated at the points `W (1, i) ω`
for `i < n₂`. -/
def sampleData {Ω S : Type*} (n₁ n₂ p : ℕ) (X Y : Ω → ℝ) (Z : Ω → Fin p → ℝ)
    (W : Fin 2 × ℕ → S → Ω) (ω : S) : TwoSampleData n₁ n₂ p where
  x₁ i := X (W (0, i.val) ω)
  Z₁ i j := Z (W (0, i.val) ω) j
  y₂ i := Y (W (1, i.val) ω)
  Z₂ i j := Z (W (1, i.val) ω) j

/-- First-stage structural errors in the exposure sample. -/
def sampleErrors {Ω S : Type*} (n : ℕ) (ε : Ω → ℝ)
    (W : Fin 2 × ℕ → S → Ω) (ω : S) : Fin n → ℝ :=
  fun i => ε (W (0, i.val) ω)

/-- The variance `(Var(θ ε + ξ) / n₂ + θ² Var(ε) / n₁) / R₂` under `μ`, the population limit of
Equation (7): the leading variance of the corrected estimator, combining outcome-regression
uncertainty and the exposure-sample signal/error cross term (see
`reverse_two_stage_least_squares`). -/
noncomputable def correctedVariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (θ R₂ : ℝ) (ε ξ : Ω → ℝ) (n₁ n₂ : ℕ) : ℝ :=
  (variance (fun ω => θ * ε ω + ξ ω) μ / (n₂ : ℝ) +
    θ ^ 2 * variance ε μ / (n₁ : ℝ)) / R₂

end Definitions

-- Expand the reverse slope without assuming either sample Gram matrix is invertible.

private theorem slope_decomposition {n₁ n₂ p : ℕ} (d : TwoSampleData n₁ n₂ p)
    (e : Fin n₁ → ℝ) (β : Fin p → ℝ) (θ : ℝ) (hx : d.x₁ = d.Z₁ *ᵥ β + e)
    (hn : d.x₁ ⬝ᵥ d.x₁ ≠ 0) : reverseSlope d = θ - θ * unexplainedFraction d.x₁ e -
      θ * ((d.Z₁ *ᵥ β) ⬝ᵥ e) / (d.x₁ ⬝ᵥ d.x₁) +
      d.x₁ ⬝ᵥ (d.Z₁ *ᵥ (olsEstimator d.Z₂ d.y₂ - θ • β)) / (d.x₁ ⬝ᵥ d.x₁) := by
  have hxe : d.x₁ ⬝ᵥ d.x₁ = d.x₁ ⬝ᵥ (d.Z₁ *ᵥ β) + (d.Z₁ *ᵥ β) ⬝ᵥ e + e ⬝ᵥ e := by
    conv_lhs => arg 2; rw [hx]
    rw [dotProduct_add, add_assoc, ← add_dotProduct, ← hx]
  rw [reverseSlope, unexplainedFraction, mulVec_sub, dotProduct_sub, mulVec_smul,
    dotProduct_smul, smul_eq_mul]
  field_simp [hn]
  linear_combination -θ * hxe

private theorem exposure_ne_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g e : Ω → ℝ} {v : ℝ≥0} (hg : Measurable g) (he : Measurable e)
    (hex : IndepFun g e μ) (hlaw : HasLaw e (gaussianReal 0 v) μ) (hv : v ≠ 0) :
    ∀ᵐ ω ∂μ, g ω + e ω ≠ 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have h : ∀ᵐ z ∂(μ.map g).prod (gaussianReal 0 v), z.1 + z.2 ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (measurable_fst.add measurable_snd)
      measurable_const).compl).2
    filter_upwards with a
    filter_upwards [(gaussianReal 0 v).ae_ne (-a)] with b hb
    intro hab
    apply hb
    change a + b = 0 at hab
    linarith
  rw [← hlaw.map_eq, ← hex.map_prod_eq_prod_map_map hg.aemeasurable he.aemeasurable] at h
  exact ae_of_ae_map (hg.prodMk he).aemeasurable h

private theorem ae_slope_decomposition {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure S} {n m p : ℕ}
    (M : LinearMomentModel μ) {Z : Ω → Fin p → ℝ} {β : Fin p → ℝ} {ε : Ω → ℝ} {v : ℝ≥0}
    (hS : ∀ ω, M.instrument ω = Z ω ⬝ᵥ β) (hX : ∀ ω, M.exposure ω = M.instrument ω + ε ω)
    (hz : Measurable Z) (he : Measurable ε) (hl : HasLaw ε (gaussianReal 0 v) μ) (hv : 0 < v)
    (hi : IndepFun Z (fun ω => (ε ω, M.residual ω)) μ) {W : Fin 2 × ℕ → S → Ω}
    (hW : ∀ i, MeasurePreserving (W i) ν μ) (hn : 0 < n) :
    let d := fun s => sampleData n m p M.exposure M.outcome Z W s
    let e := sampleErrors n ε W
    ∀ᵐ s ∂ν, (d s).x₁ ⬝ᵥ (d s).x₁ ≠ 0 ∧ reverseSlope (d s) =
      M.coefficient - M.coefficient * unexplainedFraction (d s).x₁ (e s) -
        M.coefficient * (((d s).Z₁ *ᵥ β) ⬝ᵥ e s) / ((d s).x₁ ⬝ᵥ (d s).x₁) +
        (d s).x₁ ⬝ᵥ ((d s).Z₁ *ᵥ (olsEstimator (d s).Z₂ (d s).y₂ - M.coefficient • β)) /
          ((d s).x₁ ⬝ᵥ (d s).x₁) := by
  intro d e
  have hdot : Measurable (fun z : Fin p → ℝ => z ⬝ᵥ β) := by unfold dotProduct; fun_prop
  have hne := exposure_ne_zero (hdot.comp hz) he (hi.comp hdot measurable_fst) hl hv.ne'
  filter_upwards [(hW (0, 0)).quasiMeasurePreserving.ae hne] with s hs
  have hden : (d s).x₁ ⬝ᵥ (d s).x₁ ≠ 0 := by
    intro h
    apply hs
    have hx := congrFun (dotProduct_self_eq_zero.mp h) (⟨0, hn⟩ : Fin n)
    simpa [d, sampleData, hX, hS] using hx
  exact ⟨hden, slope_decomposition _ _ _ _ (funext fun i => (hX _).trans (by rw [hS]; rfl)) hden⟩

-- Use reflection of the second sample to prove exact null unbiasedness.

private theorem measurable_fit {A : Type*} [MeasurableSpace A] {n p : ℕ}
    {Z : A → Matrix (Fin n) (Fin p) ℝ} {y : A → Fin n → ℝ} (hz : Measurable Z)
    (hy : Measurable y) : Measurable (fun s => olsEstimator (Z s) (y s)) := by
  have hinv : Measurable (fun A : Matrix (Fin p) (Fin p) ℝ => A⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable)
  have z (i j) := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hz)
  have hgram : Measurable (fun s => (Z s)ᵀ * Z s) := Measurable.of_eval fun i =>
    Measurable.of_eval fun j => Finset.measurable_fun_sum Finset.univ fun k _ => (z k i).mul (z k j)
  have hzy : Measurable (fun s => (Z s)ᵀ *ᵥ y s) := Measurable.of_eval fun i =>
    Finset.measurable_fun_sum Finset.univ fun k _ => (z k i).mul ((measurable_pi_apply k).comp hy)
  have hgi := hinv.comp hgram
  simp only [olsEstimator, olsMatrix_eq, ← Matrix.mulVec_mulVec]
  exact Measurable.of_eval fun i => Finset.measurable_fun_sum Finset.univ fun j _ =>
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hgi)).mul
      ((measurable_pi_apply j).comp hzy)

private theorem row_symmetry {Ω S E : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace E] {μ : Measure Ω} {ν : Measure S} {W : Fin 2 × ℕ → S → Ω}
    (hW : ∀ i, MeasurePreserving (W i) ν μ) (hi : iIndepFun W ν)
    {f g : Fin 2 × ℕ → Ω → E} (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hfg : ∀ i, IdentDistrib (f i) (g i) μ μ) :
    IdentDistrib (fun s i => f i (W i s)) (fun s i => g i (W i s)) ν ν := by
  have hf' (i) := (hasLaw_map (hf i).aemeasurable).comp (hW i).hasLaw
  have hg' (i) : HasLaw (g i ∘ W i) (μ.map (f i)) ν :=
    (show HasLaw (g i) (μ.map (f i)) μ from ⟨(hg i).aemeasurable, (hfg i).map_eq.symm⟩).comp
      (hW i).hasLaw
  exact ((hi.comp f hf).hasLaw_infinitePi hf' (Measurable.of_eval
    (fun i => (hf i).comp (hW i).measurable)).aemeasurable).identDistrib
      ((hi.comp g hg).hasLaw_infinitePi hg' (Measurable.of_eval
        (fun i => (hg i).comp (hW i).measurable)).aemeasurable)

private theorem integral_null {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure S} {W : Fin 2 × ℕ → S → Ω}
    (hW : ∀ i, MeasurePreserving (W i) ν μ) (hi : iIndepFun W ν) {p : ℕ} (n m : ℕ)
    {X Y : Ω → ℝ} {Z : Ω → Fin p → ℝ} (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    {v : ℝ≥0} (hl : HasLaw Y (gaussianReal 0 v) μ) (hind : IndepFun Z Y μ) :
    ∫ s, reverseSlope (sampleData n m p X Y Z W s) ∂ν = 0 := by
  let row (y : Ω → ℝ) (i : Fin 2 × ℕ) : Ω → (Fin p → ℝ) × ℝ :=
    fun ω => (Z ω, if i.1 = 0 then X ω else y ω)
  have hm {y : Ω → ℝ} (h : Measurable y) (i) : Measurable (row y i) := by
    by_cases ha : i.1 = 0 <;> simp [row, ha, hz.prodMk hx, hz.prodMk h]
  have hl' : HasLaw (-Y) (gaussianReal 0 v) μ := by simpa using gaussianReal_neg hl
  have hp := (hind.hasLaw_prod (hasLaw_map hz.aemeasurable) hl).identDistrib
    ((hind.comp measurable_id measurable_neg).hasLaw_prod (hasLaw_map hz.aemeasurable) hl')
  have same (i) : IdentDistrib (row Y i) (row (-Y) i) μ μ := by
    by_cases h : i.1 = 0
    · simpa [row, h] using IdentDistrib.refl (μ := μ) (hz.prodMk hx).aemeasurable
    · simpa [row, h, Function.comp_def] using hp
  let H (r : Fin 2 × ℕ → (Fin p → ℝ) × ℝ) : ℝ := reverseSlope
    ⟨fun i : Fin n => (r (0, i.val)).2, fun i => (r (0, i.val)).1,
     fun i : Fin m => (r (1, i.val)).2, fun i => (r (1, i.val)).1⟩
  have hmH : Measurable H := by
    have z (a : Fin 2) (b : ℕ) : Measurable (fun (r : Fin 2 × ℕ → (Fin p → ℝ) × ℝ)
        (i : Fin b) => (r (a, i.val)).1) := Measurable.of_eval fun i =>
      measurable_fst.comp (measurable_pi_apply (a, i.val))
    have t (a : Fin 2) (b : ℕ) : Measurable (fun (r : Fin 2 × ℕ → (Fin p → ℝ) × ℝ)
        (i : Fin b) => (r (a, i.val)).2) := Measurable.of_eval fun i =>
      measurable_snd.comp (measurable_pi_apply (a, i.val))
    have fit := measurable_fit (z 1 m) (t 1 m)
    unfold H reverseSlope dotProduct Matrix.mulVec
    dsimp only
    fun_prop (disch := assumption)
  have hs := ((row_symmetry hW hi (hm hy) (hm hy.neg) same).comp hmH).integral_eq
  let D := fun s => sampleData n m p X Y Z W s
  have hplus (s) : H (fun i => row Y i (W i s)) = reverseSlope (D s) := by
    simp [H, row, D, sampleData]
  have hminus (s) : H (fun i => row (-Y) i (W i s)) = -reverseSlope (D s) := by
    change ((D s).x₁ ⬝ᵥ ((D s).Z₁ *ᵥ (olsMatrix (D s).Z₂ *ᵥ (-(D s).y₂)))) / _ = _
    rw [mulVec_neg, mulVec_neg, dotProduct_neg, neg_div]
    rfl
  change (∫ s, H (fun i => row Y i (W i s)) ∂ν) = ∫ s, H (fun i => row (-Y) i (W i s)) ∂ν at hs
  simp_rw [hplus, hminus, integral_neg] at hs
  change (∫ s, reverseSlope (D s) ∂ν) = 0
  linarith

-- Strong laws for the row means, moment products, and fitted coefficients.

section

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
variable {μ : Measure Ω} {ν : Measure S}
variable {W : Fin 2 × ℕ → S → Ω}

private noncomputable def rowMean (W : Fin 2 × ℕ → S → Ω) (a : Fin 2) (f : Ω → ℝ)
    (n : ℕ) (s : S) : ℝ := (∑ i : Fin n, f (W (a, i.val) s)) / n

private theorem rowMean_tendsto (hW : ∀ i, MeasurePreserving (W i) ν μ)
    (hi : iIndepFun W ν) (a : Fin 2) {f : Ω → ℝ} (hm : Measurable f) (hf : Integrable f μ)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∀ᵐ s ∂ν, Tendsto (fun k => rowMean W a f (n k) s) atTop (𝓝 (∫ ω, f ω ∂μ)) := by
  let V (i : ℕ) := f ∘ W (a, i)
  have law (i : ℕ) : HasLaw (V i) (μ.map f) ν := (hasLaw_map hm.aemeasurable).comp (hW _).hasLaw
  have strong := strong_law_ae_real V ((hW (a, 0)).hasLaw.integrable_comp hf)
    (fun i j hij => (hi.indepFun (show (a, i) ≠ (a,
        j) from fun h => hij (Prod.mk.inj h).2)).comp hm hm)
    (fun i => (law i).identDistrib (law 0))
  have he : (∫ s, V 0 s ∂ν) = ∫ ω, f ω ∂μ :=
      (hW (a, 0)).hasLaw.integral_comp hm.aestronglyMeasurable
  rw [he] at strong
  filter_upwards [strong] with s hs
  simpa [rowMean, V, Function.comp_def, Finset.sum_range, smul_eq_mul, div_eq_inv_mul]
    using hs.comp hn

private theorem rowOLS_tendsto [IsProbabilityMeasure ν] {p : ℕ} (a : Fin 2) (β : Fin p → ℝ)
    {Z : Ω → Fin p → ℝ} {u : Ω → ℝ} (hz : Measurable Z) (hu : Measurable u)
    (hW : ∀ i, MeasurePreserving (W i) ν μ) (hi : iIndepFun W ν)
    (hzz : ∀ i j, Integrable (fun ω => Z ω i * Z ω j) μ)
    (hzu : Integrable (fun ω => u ω • Z ω) μ) (hzero : ∫ ω, u ω • Z ω ∂μ = 0)
    (hq : IsUnit (popGram Z μ)) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∀ᵐ s ∂ν, Tendsto (fun k => olsEstimator (fun (i : Fin (n k)) => Z (W (a, i.val) s))
      (fun i => Z (W (a, i.val) s) ⬝ᵥ β + u (W (a, i.val) s))) atTop (𝓝 β) := by
  let X (i : ℕ) := Z ∘ W (a, i)
  let U (i : ℕ) := u ∘ W (a, i)
  have law (i : ℕ) := (hasLaw_map (hz.prodMk hu).aemeasurable).comp (hW (a, i)).hasLaw
  have hgram : popGram (X 0) ν = popGram Z μ := by
    ext i j
    exact (hW _).hasLaw.integral_comp (((measurable_pi_apply i).comp hz).mul
      ((measurable_pi_apply j).comp hz)).aestronglyMeasurable
  have hh := tendsto_olsSeqEstimator_ae (X := X) (U := U) β
    (fun i j hij => (hi.indepFun (show (a, i) ≠ (a, j) from fun h => hij (Prod.mk.inj h).2)).comp
      (hz.prodMk hu) (hz.prodMk hu)) (fun i => (law i).identDistrib (law 0))
    (fun i j => (hW (a, 0)).hasLaw.integrable_comp (hzz i j))
    ((hW (a, 0)).hasLaw.integrable_comp hzu)
    (((hW (a, 0)).hasLaw.integral_comp hzu.aestronglyMeasurable).trans hzero) (hgram ▸ hq)
  exact hh.mono fun s hs => hs.comp hn

private theorem momentLimits {p : ℕ} {X g ε : Ω → ℝ} {Z : Ω → Fin p → ℝ} {β : Fin p → ℝ}
    [IsProbabilityMeasure μ] (hW : ∀ i, MeasurePreserving (W i) ν μ) (hi : iIndepFun W ν)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hx : Measurable X) (he : Measurable ε)
    (hz : Measurable Z) (hX : MemLp X 2 μ) (hG : MemLp g 2 μ) (hE : MemLp ε 2 μ)
    (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ) (hXm : ∫ ω, X ω ∂μ = 0)
    (hEm : ∫ ω, ε ω ∂μ = 0) (hXv : variance X μ = 1) (hg : ∀ ω, g ω = Z ω ⬝ᵥ β)
    (hxe : ∀ ω, X ω = g ω + ε ω) (hInd : IndepFun g ε μ) :
    let c := fun j => ∫ ω, X ω * Z ω j ∂μ
    c ⬝ᵥ β = variance g μ ∧ ∀ᵐ s ∂ν,
      Tendsto (fun k => rowMean W 0 (fun ω => X ω ^ 2) (n k) s) atTop (𝓝 1) ∧
      Tendsto (fun k => rowMean W 0 (fun ω => ε ω ^ 2) (n k) s) atTop (𝓝 (1 - variance g μ)) ∧
      Tendsto (fun k j => rowMean W 0 (fun ω => X ω * Z ω j) (n k) s) atTop (𝓝 c) := by
  intro c
  have hgm : ∫ ω, g ω ∂μ = 0 := by
    simpa only [funext hxe, integral_add (hG.integrable one_le_two) (hE.integrable one_le_two),
      hEm, add_zero] using hXm
  have hvar := hInd.variance_fun_add hG hE
  rw [← funext hxe, hXv] at hvar
  have hx2 := (variance_of_integral_eq_zero hx.aemeasurable hXm).symm.trans hXv
  have he2 : (∫ ω, ε ω ^ 2 ∂μ) = 1 - variance g μ := by
    rw [← variance_of_integral_eq_zero he.aemeasurable hEm]; linarith
  have hxg : (∫ ω, X ω * g ω ∂μ) = variance g μ := by
    have hez := hInd.symm.integral_fun_mul_eq_mul_integral hE.aestronglyMeasurable
      hG.aestronglyMeasurable
    simp only [hEm, zero_mul] at hez
    simp only [hxe, add_mul, variance_of_integral_eq_zero hG.aemeasurable hgm, sq]
    rw [integral_add (f := fun ω => g ω * g ω) (g := fun ω => ε ω * g ω)
      (hG.integrable_mul hG) (hE.integrable_mul hG), hez, add_zero]
  constructor
  · rw [← hxg, show (fun ω => X ω * g ω) = fun ω => ∑ j, (X ω * Z ω j) * β j by
      funext ω; simp [hg, dotProduct, Finset.mul_sum, mul_assoc]]
    rw [integral_finsetSum (f := fun j ω => (X ω * Z ω j) * β j) Finset.univ
      (fun j _ => ((hX.integrable_mul (hZ j)).mul_const _))]
    simp [dotProduct, c, integral_mul_const]
  · have hzj (j) := rowMean_tendsto hW hi 0 (hx.mul ((measurable_pi_apply j).comp hz))
        (hX.integrable_mul (hZ j)) hn
    filter_upwards [rowMean_tendsto hW hi 0 (hx.pow_const 2) hX.integrable_sq hn,
      rowMean_tendsto hW hi 0 (he.pow_const 2) hE.integrable_sq hn,
          ae_all_iff.2 hzj] with s hs he' hz'
    exact ⟨hx2 ▸ hs, he2 ▸ he', tendsto_pi_nhds.mpr hz'⟩

private theorem rowOLS_model [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {p : ℕ}
    (hW : ∀ i, MeasurePreserving (W i) ν μ) (hi : iIndepFun W ν)
    {Z : Ω → Fin p → ℝ} {u Y : Ω → ℝ} {β : Fin p → ℝ} (hz : Measurable Z) (hu : Measurable u)
    (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ) (hu2 : MemLp u 2 μ) (hu0 : ∫ ω, u ω ∂μ = 0)
    (hind : IndepFun Z u μ) (hgram : Matrix.PosDef (fun i j => ∫ ω, Z ω i * Z ω j ∂μ))
    (hY : ∀ ω, Y ω = Z ω ⬝ᵥ β + u ω) (a : Fin 2) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∀ᵐ s ∂ν, Tendsto (fun k => olsEstimator (fun (i : Fin (n k)) => Z (W (a, i.val) s))
      (fun i => Y (W (a, i.val) s))) atTop (𝓝 β) := by
  have hzi := (MemLp.of_eval hZ).integrable one_le_two
  have hzu := hind.symm.integrable_smul (hu2.integrable one_le_two) hzi
  have hzero := hind.symm.integral_fun_smul_eq_smul_integral hu2.aestronglyMeasurable
    hzi.aestronglyMeasurable
  rw [hu0, zero_smul] at hzero
  simpa only [hY] using rowOLS_tendsto a β hz hu hW hi (fun i j => (hZ i).integrable_mul (hZ j))
    hzu hzero hgram.isUnit hn

private theorem row_prediction {p n : ℕ} (hn : n ≠ 0) (X : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) (b : Fin p → ℝ) :
    (X ⬝ᵥ (Z *ᵥ b)) / (X ⬝ᵥ X) =
      (fun j => (∑ i, X i * Z i j) / (n : ℝ)) ⬝ᵥ b / ((∑ i, X i ^ 2) / n) := by
  have he : (fun j => (∑ i, X i * Z i j) / (n : ℝ)) ⬝ᵥ b = (X ⬝ᵥ (Z *ᵥ b)) / n := by
    rw [dotProduct_mulVec]
    simp only [dotProduct, vecMul, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_div]; ring
  rw [he, div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)]
  simp [dotProduct, sq]

end

-- Normalize a centered error, also allowing zero reduced-form variance.

private theorem product_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G u : Ω → ℝ} (hG : MemLp G 2 μ) (hu : MemLp u 2 μ)
    (hmG : ∫ ω, G ω ∂μ = 0) (hmu : ∫ ω, u ω ∂μ = 0) (hi : IndepFun G u μ) :
    let f := fun ω => G ω * u ω
    MemLp f 2 μ ∧ (∫ ω, f ω ∂μ) = 0 ∧ variance f μ = variance G μ * variance u μ := by
  intro f
  have hie : IndepFun (fun ω => G ω ^ 2) (fun ω => u ω ^ 2) μ := hi.comp
    (measurable_id.pow_const (2 : ℕ)) (measurable_id.pow_const (2 : ℕ))
  have hm : ∫ ω, f ω ∂μ = 0 := by
    rw [show f = fun ω => G ω * u ω from rfl,
      hi.integral_fun_mul_eq_mul_integral hG.aestronglyMeasurable hu.aestronglyMeasurable,
      hmu, mul_zero]
  have hf : AEStronglyMeasurable f μ := hG.aestronglyMeasurable.mul hu.aestronglyMeasurable
  refine ⟨(memLp_two_iff_integrable_sq hf).2 ?_, hm, ?_⟩
  · simpa only [f, mul_pow] using (show Integrable (fun ω => G ω ^ 2 * u ω ^ 2) μ from
      hie.integrable_mul hG.integrable_sq hu.integrable_sq)
  · rw [variance_of_integral_eq_zero hf.aemeasurable hm,
      variance_of_integral_eq_zero hG.aemeasurable hmG,
          variance_of_integral_eq_zero hu.aemeasurable hmu]
    simp only [f, mul_pow]
    exact hie.integral_fun_mul_eq_mul_integral hG.integrable_sq.aestronglyMeasurable
      hu.integrable_sq.aestronglyMeasurable

private theorem rescale_unit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ} (hF : MemLp F 2 μ) (hm : ∫ ω, F ω ∂μ = 0) (hv : 0 < variance F μ) :
    let σ := Real.sqrt (variance F μ)
    let f := fun ω => σ⁻¹ * F ω
    MemLp f 2 μ ∧ (∫ ω, f ω ∂μ) = 0 ∧ variance f μ = 1 ∧ ∀ ω, F ω = σ * f ω := by
  intro σ f
  have hσ : σ ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  refine ⟨hF.const_mul _, ?_, ?_, fun ω => ?_⟩
  · simp [f, integral_const_mul, hm]
  · rw [show f = fun ω => σ⁻¹ * F ω from rfl, variance_const_mul, inv_pow,
      show σ ^ 2 = variance F μ from Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']
  · simp [f, hσ]

private theorem standardize_or_fallback {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → E} {u b : Ω → ℝ}
    (hu : Measurable u) (hu2 : MemLp u 2 μ) (hum : ∫ ω, u ω ∂μ = 0) (hi : IndepFun Z u μ)
    (hb : Measurable b) (hb2 : MemLp b 2 μ) (hbm : ∫ ω, b ω ∂μ = 0) (hbv : variance b μ = 1)
    (hbi : IndepFun Z b μ) :
    ∃ f : Ω → ℝ, Measurable f ∧ MemLp f 2 μ ∧ (∫ ω, f ω ∂μ) = 0 ∧ variance f μ = 1 ∧
      IndepFun Z f μ ∧ u =ᵐ[μ] fun ω => Real.sqrt (variance u μ) * f ω := by
  rcases (variance_nonneg u μ).eq_or_lt with h | h
  · refine ⟨b, hb, hb2, hbm, hbv, hbi, ?_⟩
    filter_upwards [ae_eq_integral_of_variance_eq_zero hu2 h.symm] with ω hω
    simpa [← h, hum] using hω
  · obtain ⟨h₂, hm, hv, he⟩ := rescale_unit hu2 hum h
    exact ⟨_, hu.const_mul _, h₂, hm, hv, hi.comp measurable_id (measurable_const_mul _),
        .of_forall he⟩

-- Independent standard normal limits with possibly nonconvergent weights.

private theorem rotating_normal_law {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    HasLaw (fun z : ℝ × ℝ => a * z.1 + b * z.2) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let γ := gaussianReal 0 1
  have h1 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) γ (γ.prod γ) := measurePreserving_fst.hasLaw
  have h2 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) γ (γ.prod γ) := measurePreserving_snd.hasLaw
  have hf := gaussianReal_const_mul h1 a
  have hg := gaussianReal_const_mul h2 b
  have hi : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (γ.prod γ) :=
    indepFun_prod measurable_id measurable_id
  have he := gaussianReal_add_gaussianReal_of_indepFun
    (hi.comp (measurable_const_mul a) (measurable_const_mul b)) hf hg
  refine ⟨by fun_prop, he.trans ?_⟩
  congr 1
  · ring
  · ext; simpa using h

private theorem independent_normal_pair {S : Type*} [MeasurableSpace S] {ν : Measure S}
    [IsProbabilityMeasure ν] {X Y : ℕ → S → ℝ}
    (hX : TendstoInDistribution X atTop id (fun _ => ν) (gaussianReal 0 1))
    (hY : TendstoInDistribution Y atTop id (fun _ => ν) (gaussianReal 0 1))
    (hi : ∀ k, IndepFun (X k) (Y k) ν) :
    TendstoInDistribution (fun k s => (X k s, Y k s)) atTop id (fun _ => ν)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  refine ⟨fun k => (hX.forall_aemeasurable k).prodMk (hY.forall_aemeasurable k),
    aemeasurable_id, ?_⟩
  have h := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (hX.tendsto.prodMk_nhds hY.tendsto)
  simp only [Measure.map_id] at h ⊢
  exact h.congr fun k => Subtype.ext ((hi k).map_prod_eq_prod_map_map
    (hX.forall_aemeasurable k) (hY.forall_aemeasurable k)).symm

private theorem rotating_normal_limit {S : Type*} [MeasurableSpace S] {ν : Measure S}
    [IsProbabilityMeasure ν] {X Y : ℕ → S → ℝ} {a b : ℕ → ℝ}
    (hX : TendstoInDistribution X atTop id (fun _ => ν) (gaussianReal 0 1))
    (hY : TendstoInDistribution Y atTop id (fun _ => ν) (gaussianReal 0 1))
    (hi : ∀ k, IndepFun (X k) (Y k) ν) (hab : ∀ k, a k ^ 2 + b k ^ 2 = 1) :
    TendstoInDistribution (fun k s => a k * X k s + b k * Y k s) atTop id
      (fun _ => ν) (gaussianReal 0 1) := by
  have pair := independent_normal_pair hX hY hi
  refine ⟨fun k => ((hX.forall_aemeasurable k).const_mul _).add
    ((hY.forall_aemeasurable k).const_mul _), aemeasurable_id, ?_⟩
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  let c (n : ℕ) := (a (ns n), b (ns n))
  have hb (n) : c n ∈ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1) := by
    have h := hab (ns n)
    change (-1 ≤ a (ns n) ∧ -1 ≤ b (ns n)) ∧ a (ns n) ≤ 1 ∧ b (ns n) ≤ 1
    constructor <;> constructor <;> nlinarith [sq_nonneg (a (ns n)), sq_nonneg (b (ns n))]
  obtain ⟨w, _, ms, hms, hw⟩ := isCompact_Icc.tendsto_subseq hb
  have he : w.1 ^ 2 + w.2 ^ 2 = 1 := by
    apply tendsto_nhds_unique ((((continuous_fst.tendsto w).comp hw).pow 2).add
      (((continuous_snd.tendsto w).comp hw).pow 2))
    exact tendsto_const_nhds.congr fun n => (hab _).symm
  have hpair := pair.comp_tendsto (hns.comp hms.tendsto_atTop)
  have h := hpair.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.1 * z.1.1 + z.2.2 * z.1.2) (by fun_prop)
    (tendstoInMeasure_const_of_tendsto hw) (fun k => aemeasurable_const)
  exact ⟨ms, (h.congr_hasLaw (rotating_normal_law he) HasLaw.id).tendsto⟩

-- An almost surely vanishing coefficient times a tight score is negligible.

section

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]

private theorem sum_negligible {ι : Type*} [Fintype ι] {f : ι → ℕ → S → ℝ}
    (h : ∀ j, TendstoInMeasure ν (f j) atTop 0) :
    TendstoInMeasure ν (fun k s => ∑ j, f j k s) atTop 0 := by
  classical
  suffices ∀ t : Finset ι, TendstoInMeasure ν (fun k s => ∑ j ∈ t, f j k s) atTop 0 from this _
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (.of_forall fun _ => tendsto_const_nhds)
  | insert j t hj ih => simpa [Finset.sum_insert hj] using tendstoInMeasure_add_zero (h j) ih

private theorem score_remainder {p : ℕ} {b : Fin p → ℝ} {L T : ℕ → S → Fin p → ℝ}
    (hL : ∀ᵐ s ∂ν, Tendsto (fun k => L k s) atTop (𝓝 b)) (hLm : ∀ k, Measurable (L k))
    (hT : ∀ j, ∃ v : ℝ≥0, TendstoInDistribution (fun k s => T k s j) atTop id (fun _ => ν)
      (gaussianReal 0 v)) {w : ℕ → ℝ} (hw : ∀ k, |w k| ≤ 1) :
    TendstoInMeasure ν (fun k s => w k * ((L k s) ⬝ᵥ (T k s) - b ⬝ᵥ T k s)) atTop 0 := by
  have h (j) : TendstoInMeasure ν (fun k s => T k s j * (w k * (L k s j - b j))) atTop 0 := by
    obtain ⟨v, hv⟩ := hT j
    apply hv.mul_tendstoInMeasure_zero
    · apply tendstoInMeasure_of_tendsto_ae (f := fun k s => w k * (L k s j - b j))
        (fun k => (((measurable_pi_apply j).comp
            (hLm k)).sub_const (b j)).const_mul _ |>.aestronglyMeasurable)
      filter_upwards [hL] with s hs
      have hh := (tendsto_pi_nhds.mp hs j).sub (tendsto_const_nhds (x := b j))
      rw [sub_self] at hh
      exact bdd_le_mul_tendsto_zero' 1 (.of_forall hw) hh
    · exact fun k => (((measurable_pi_apply j).comp
        (hLm k)).sub_const (b j)).const_mul _ |>.aemeasurable
  convert sum_negligible h using 1
  funext k s
  simp only [dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem ignore_eventual_discrepancy {f g : ℕ → S → ℝ} {v : ℝ≥0}
    (hg : TendstoInDistribution g atTop id (fun _ => ν) (gaussianReal 0 v))
    (hf : ∀ k, Measurable (f k)) (ha : ∀ᵐ s ∂ν, ∀ᶠ k in atTop, f k s = g k s) :
    TendstoInDistribution f atTop id (fun _ => ν) (gaussianReal 0 v) := by
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ hg _ (fun k => (hf k).aemeasurable)
  apply tendstoInMeasure_of_tendsto_ae (f := f - g) (fun k => ((hf k).aemeasurable.sub
    (hg.forall_aemeasurable k)).aestronglyMeasurable)
  filter_upwards [ha] with s hs
  exact tendsto_const_nhds.congr' (hs.mono fun k hk => (sub_eq_zero.mpr hk).symm)

end

-- Normalize the finite design and expand the OLS fit on the full-rank event.

private noncomputable def gram {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin p)
    ℝ :=
  (n : ℝ)⁻¹ • (Zᵀ * Z)

private noncomputable def cross {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) (x : Fin n → ℝ)
    : Fin p → ℝ :=
  (n : ℝ)⁻¹ • (x ᵥ* Z)

private noncomputable def score {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) (u : Fin n → ℝ)
    : Fin p → ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ • (u ᵥ* Z)

private theorem fitExpansion {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ)
    (u : Fin n → ℝ) (σ : ℝ) (hn : 0 < n) (hq : IsUnit (gram Z)) :
    olsEstimator Z (Z *ᵥ β + σ • u) = β + (σ / Real.sqrt (n : ℝ)) •
      ((gram Z)⁻¹ *ᵥ score Z u) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hq
  rw [gram, det_smul, IsUnit.mul_iff] at hdet
  have h := hdet.2
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  rw [olsEstimator_add ((Matrix.isUnit_iff_isUnit_det _).mpr h), olsMatrix_eq,
    ← mulVec_mulVec, mulVec_smul, mulVec_transpose, mulVec_smul]
  congr 1
  have hinv : (gram Z)⁻¹ = (n : ℝ) • (Zᵀ * Z)⁻¹ := by
    simpa [gram, Units.smul_def] using Matrix.inv_smul' (Zᵀ * Z) (Units.mk0 _ (inv_ne_zero hn')) h
  rw [hinv, score, Matrix.smul_mulVec, mulVec_smul, smul_smul, smul_smul]
  congr 1
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]

private theorem gram_limit {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} {ν : Measure S} [IsProbabilityMeasure ν] {p : ℕ} {Z : Ω → Fin p → ℝ}
    (hz : Measurable Z) (hZ : ∀ i, MemLp (fun ω => Z ω i) 2 μ) {W : Fin 2 × ℕ → S → Ω}
    (hW : ∀ i, MeasurePreserving (W i) ν μ) (hi : iIndepFun W ν) (a : Fin 2)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∀ᵐ s ∂ν, Tendsto (fun k => gram (n := n k) (fun i => Z (W (a, i.val) s)))
        atTop (𝓝 (popGram Z μ)) := by
  let X (i : ℕ) := Z ∘ W (a, i)
  have law (i) := (hasLaw_map hz.aemeasurable).comp (hW (a, i)).hasLaw
  have hh := tendsto_sampleGram_ae (X := X)
    (fun i j hij => (hi.indepFun (show (a, i) ≠ (a,
        j) from fun h => hij (Prod.mk.inj h).2)).comp hz hz)
    (fun i => (law i).identDistrib (law 0))
    (fun i j => (hW (a,0)).hasLaw.integrable_comp ((hZ i).integrable_mul (hZ j)))
  have hq : popGram (X 0) ν = popGram Z μ := by
    ext i j
    exact (hW _).hasLaw.integral_comp (((measurable_pi_apply i).comp hz).mul
      ((measurable_pi_apply j).comp hz)).aestronglyMeasurable
  rw [hq] at hh
  filter_upwards [hh] with s h
  refine (h.comp hn).congr fun k => ?_
  ext i j
  simp only [Function.comp_apply, gram, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply,
    Finset.sum_range, X]
  rfl

private theorem cross_pop {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} {Z : Ω → Fin p → ℝ} {e X : Ω → ℝ} {β : Fin p → ℝ} (hz : Measurable Z)
    (hz2 : ∀ j, MemLp (fun ω => Z ω j) 2 μ) (he : MemLp e 2 μ) (hm : ∫ ω, e ω ∂μ = 0)
    (hex : IndepFun Z e μ) (hx : ∀ ω, X ω = Z ω ⬝ᵥ β + e ω) :
    (fun j => ∫ ω, X ω * Z ω j ∂μ) = β ᵥ* popGram Z μ := by
  funext j
  have hzero :=
      (hex.symm.comp measurable_id (measurable_pi_apply j)).integral_fun_mul_eq_mul_integral
    he.aestronglyMeasurable (((measurable_pi_apply j).comp hz).aestronglyMeasurable)
  change (∫ ω, e ω * Z ω j ∂μ) = (∫ ω, e ω ∂μ) * _ at hzero
  rw [hm, zero_mul] at hzero
  have hXZ (ω) : X ω * Z ω j = (∑ l, β l * (Z ω l * Z ω j)) + e ω * Z ω j := by
    rw [hx, add_mul, dotProduct, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  have hint (l) : Integrable (fun ω => β l * (Z ω l * Z ω j)) μ :=
    ((hz2 l).integrable_mul (hz2 j)).const_mul _
  simp_rw [hXZ]
  rw [integral_add (integrable_finsetSum Finset.univ (fun l _ => hint l))
    (show Integrable (fun ω => e ω * Z ω j) μ from he.integrable_mul (hz2 j)), hzero, add_zero,
    integral_finsetSum Finset.univ (fun l _ => hint l)]
  simp [vecMul, dotProduct, popGram, integral_const_mul]

private theorem measurable_coeff {S : Type*} [MeasurableSpace S] {n p : ℕ}
    {Z : S → Matrix (Fin n) (Fin p) ℝ} {C : S → Fin p → ℝ} (hz : Measurable Z) (hc : Measurable C) :
    Measurable (fun s => C s ᵥ* (gram (Z s))⁻¹) := by
  have hinv : Measurable (fun A : Matrix (Fin p) (Fin p) ℝ => A⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  have z (i j) := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hz)
  have hg : Measurable (fun s => gram (Z s)) := Measurable.of_eval fun i => Measurable.of_eval fun
      j =>
    (Finset.measurable_fun_sum Finset.univ fun k _ => (z k i).mul (z k j)).const_mul _
  have hgi := hinv.comp hg
  exact Measurable.of_eval fun i => Finset.measurable_fun_sum Finset.univ fun j _ =>
    ((measurable_pi_apply j).comp hc).mul ((measurable_pi_apply i).comp ((measurable_pi_apply
        j).comp hgi))

-- The scalar score CLT on each sample, and independence between the samples.

section

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
variable {μ : Measure Ω} {ν : Measure S} [IsProbabilityMeasure ν]
variable {W : Fin 2 × ℕ → S → Ω}

private noncomputable def scoreSum (W : Fin 2 × ℕ → S → Ω) (a : Fin 2) (f : Ω → ℝ)
    (n : ℕ) (s : S) : ℝ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, f (W (a, i.val) s)

private theorem score_clt (hW : ∀ i, MeasurePreserving (W i) ν μ) (hi : iIndepFun W ν)
    (a : Fin 2) {f : Ω → ℝ} (hm : Measurable f) (hf : MemLp f 2 μ) (he : ∫ ω, f ω ∂μ = 0)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    TendstoInDistribution (fun k => scoreSum W a f (n k)) atTop id (fun _ => ν)
      (gaussianReal 0 (variance f μ).toNNReal) := by
  let V (i : ℕ) := f ∘ W (a, i)
  have law (i : ℕ) := (hasLaw_map hm.aemeasurable).comp (hW (a, i)).hasLaw
  have hind : iIndepFun V ν := (hi.precomp (g := fun i : ℕ => (a, i))
    (fun _ _ h => (Prod.mk.inj h).2)).comp (fun _ => f) (fun _ => hm)
  have hident := (law 0).identDistrib (hasLaw_map hm.aemeasurable)
  have cl := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := V) HasLaw.id
    ((hW (a, 0)).hasLaw.memLp_comp hf) hind (fun i => (law i).identDistrib (law 0))
  have hei : (∫ s, V 0 s ∂ν) = 0 := hident.integral_eq.trans he
  have hv : variance (V 0) ν = variance f μ := hident.variance_eq
  rw [hv, hei] at cl
  change TendstoInDistribution (fun k s => _ * ∑ i : Fin (n k), f (W (a, i.val) s)) atTop id _ _
  simpa only [Function.comp_def, V, mul_zero, sub_zero, Finset.sum_range]
    using cl.comp_tendsto hn

omit [IsProbabilityMeasure ν] in
private theorem score_indep (hW : ∀ i, MeasurePreserving (W i) ν μ) (hi : iIndepFun W ν)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) (n m : ℕ) :
    IndepFun (scoreSum W 0 f n) (scoreSum W 1 g m) ν := by
  let T (a : Fin 2) : Set (Fin 2 × ℕ) := {i | i.1 = a}
  have hd : Disjoint (T 0) (T 1) := by
    refine Set.disjoint_left.mpr fun i h₀ h₁ => ?_
    exact (by decide : (0 : Fin 2) ≠ 1) (h₀.symm.trans h₁)
  let F (a : Fin 2) (h : Ω → ℝ) (k : ℕ) (r : T a → Ω) :=
    (Real.sqrt (k : ℝ))⁻¹ * ∑ i : Fin k, h (r ⟨(a, i.val), rfl⟩)
  have hm {h : Ω → ℝ} (hh : Measurable h) (a k) : Measurable (F a h k) := by
    dsimp [F]; fun_prop
  exact (hi.indepFun_set _ _ hd fun i => (hW i).measurable).comp (hm hf 0 n) (hm hg 1 m)

end

-- Replace converging contrast vectors by their limits in the standardized scores.

private theorem random_contrasts {S : Type*} [MeasurableSpace S] {ν : Measure S}
    [IsProbabilityMeasure ν] {p : ℕ} {β : Fin p → ℝ} {a b : ℕ → ℝ}
    {T U L K : ℕ → S → Fin p → ℝ}
    (hT : ∀ j, ∃ v : ℝ≥0, TendstoInDistribution (fun k s => T k s j) atTop id (fun _ => ν)
      (gaussianReal 0 v)) (hU : ∀ j, ∃ v : ℝ≥0, TendstoInDistribution (fun k s => U k s j)
      atTop id (fun _ => ν) (gaussianReal 0 v))
    (hTβ : TendstoInDistribution (fun k s => β ⬝ᵥ T k s) atTop id (fun _ => ν) (gaussianReal 0 1))
    (hUβ : TendstoInDistribution (fun k s => β ⬝ᵥ U k s) atTop id (fun _ => ν) (gaussianReal 0 1))
    (hi : ∀ k, IndepFun (fun s => β ⬝ᵥ T k s) (fun s => β ⬝ᵥ U k s) ν)
    (hw : ∀ k, a k ^ 2 + b k ^ 2 = 1)
    (hL : ∀ᵐ s ∂ν, Tendsto (fun k => L k s) atTop (𝓝 β))
    (hK : ∀ᵐ s ∂ν, Tendsto (fun k => K k s) atTop (𝓝 β))
    (hmL : ∀ k, Measurable (L k)) (hmK : ∀ k, Measurable (K k)) :
    TendstoInDistribution (fun k s => a k * (L k s ⬝ᵥ T k s) + b k * (K k s ⬝ᵥ U k s))
      atTop id (fun _ => ν) (gaussianReal 0 1) := by
  have hbd (k) : |a k| ≤ 1 ∧ |b k| ≤ 1 := by
    have hh := hw k
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg (a k), sq_nonneg (b k)]
  have hr := tendstoInMeasure_add_zero (score_remainder hL hmL hT fun k => (hbd k).1)
    (score_remainder hK hmK hU fun k => (hbd k).2)
  have hc := rotating_normal_limit hTβ hUβ hi hw
  have hTm (k) : AEMeasurable (T k) ν := aemeasurable_pi_iff.2 fun j =>
    (hT j).choose_spec.forall_aemeasurable k
  have hUm (k) : AEMeasurable (U k) ν := aemeasurable_pi_iff.2 fun j =>
    (hU j).choose_spec.forall_aemeasurable k
  have h := hc.add_of_tendstoInMeasure_const (c := 0) hr (fun k => by
    unfold dotProduct; fun_prop)
  apply h.congr (fun k => .of_forall fun s => ?_) (.of_forall fun x => by simp)
  simp only [Pi.add_apply]
  ring

private theorem design_scores {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} {ν : Measure S} [IsProbabilityMeasure ν]
    {W : Fin 2 × ℕ → S → Ω} (hW : ∀ i, MeasurePreserving (W i) ν μ) (hi : iIndepFun W ν)
    {p : ℕ} {Z : Ω → Fin p → ℝ} {f : Ω → ℝ} (β : Fin p → ℝ) (a : Fin 2) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hz : Measurable Z) (hm : Measurable f)
    (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ) (hZm : ∀ j, ∫ ω, Z ω j ∂μ = 0)
    (hZv : ∀ j, variance (fun ω => Z ω j) μ = 1)
    (hf : MemLp f 2 μ) (hfm : ∫ ω, f ω ∂μ = 0) (hI : IndepFun Z f μ)
    (hG : MemLp (fun ω => Z ω ⬝ᵥ β) 2 μ) (hGm : ∫ ω, Z ω ⬝ᵥ β ∂μ = 0)
    (hv : variance (fun ω => Z ω ⬝ᵥ β) μ * variance f μ = 1) :
    let T := fun k s => score (fun i : Fin (n k) => Z (W (a, i.val) s)) (fun i => f (W (a,
        i.val) s))
    (∀ j, ∃ v : ℝ≥0, TendstoInDistribution (fun k s => T k s j) atTop id (fun _ => ν)
      (gaussianReal 0 v)) ∧
    TendstoInDistribution (fun k s => β ⬝ᵥ T k s) atTop id (fun _ => ν) (gaussianReal 0 1) ∧
    ∀ k s, β ⬝ᵥ T k s = scoreSum W a (fun ω => (Z ω ⬝ᵥ β) * f ω) (n k) s := by
  intro T
  have hh (k s) : β ⬝ᵥ T k s = scoreSum W a (fun ω => (Z ω ⬝ᵥ β) * f ω) (n k) s := by
    let A : Matrix (Fin (n k)) (Fin p) ℝ := Matrix.of (fun i => Z (W (a, i.val) s))
    change β ⬝ᵥ score A (fun i => f (W (a, i.val) s)) = _
    rw [score, dotProduct_smul, dotProduct_comm β, ← dotProduct_mulVec]
    simp [A, scoreSum, dotProduct, mulVec, mul_comm]
  refine ⟨fun j => ?_, ?_, hh⟩
  · obtain ⟨h₂, h₀, hV⟩ := product_moments (hZ j) hf (hZm j) hfm
      (hI.comp (measurable_pi_apply j) measurable_id)
    refine ⟨(variance f μ).toNNReal, ?_⟩
    have h := score_clt (f := fun ω => Z ω j * f ω)
        hW hi a (((measurable_pi_apply j).comp hz).mul hm) h₂ h₀ hn
    rw [hV, hZv, one_mul] at h
    apply h.congr (fun k => .of_forall fun s => ?_) (.of_forall fun _ => rfl)
    simp [T, score, scoreSum, vecMul, dotProduct, mul_comm]
  · have hd : Measurable (fun z : Fin p → ℝ => z ⬝ᵥ β) := by unfold dotProduct; fun_prop
    obtain ⟨h₂, h₀, hV⟩ := product_moments hG hf hGm hfm (hI.comp hd measurable_id)
    have h := score_clt (f := fun ω => (Z ω ⬝ᵥ β) * f ω) hW hi a ((hd.comp hz).mul hm) h₂ h₀ hn
    rw [hV, hv, Real.toNNReal_one] at h
    exact h.congr (fun k => .of_forall fun s => (hh k s).symm) (.of_forall fun _ => rfl)

-- The variance normalization puts the two score weights on the unit circle.

private theorem weight_scales {θ R E U : ℝ} (hR : 0 < R) (hE : 0 < E) (hU : 0 ≤ U)
    (hpos : θ ≠ 0 ∨ 0 < U) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    let v := (U / m + θ ^ 2 * E / n) / R
    let a := (-θ * Real.sqrt E) / (Real.sqrt R * Real.sqrt v * Real.sqrt n)
    let b := Real.sqrt U / (Real.sqrt R * Real.sqrt v * Real.sqrt m)
    0 < v ∧ a ^ 2 + b ^ 2 = 1 := by
  intro v a b
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hv : 0 < v := by
    dsimp [v]
    apply div_pos _ hR
    rcases hpos with hθ | hu
    · exact add_pos_of_nonneg_of_pos (div_nonneg hU hm'.le)
        (div_pos (mul_pos (sq_pos_of_ne_zero hθ) hE) hn')
    · exact add_pos_of_pos_of_nonneg (div_pos hu hm') (div_nonneg (mul_nonneg (sq_nonneg _) hE.le)
        hn'.le)
  refine ⟨hv, ?_⟩
  simp only [a, b, div_pow, mul_pow, neg_sq, Real.sq_sqrt hE.le, Real.sq_sqrt hU,
      Real.sq_sqrt hR.le,
    Real.sq_sqrt hv.le, Real.sq_sqrt hn'.le, Real.sq_sqrt hm'.le]
  have hvr : R * v * ((n : ℝ) * m) = U * n + θ ^ 2 * E * m := by
    dsimp [v]; field_simp
  field_simp
  linear_combination -hvr

private theorem corrected_bias_factor {p : ℕ} {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hs : ∀ k, p < n k) :
    Filter.Tendsto (fun k => (p : ℝ) * Real.sqrt (n k) / ((n k : ℝ) - p)) Filter.atTop (𝓝 0) := by
  have h0 := (tendsto_const_div_atTop_nhds_zero_nat (p : ℝ)).comp hn
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  rw [sub_zero] at h1
  have hinv := (Filter.Tendsto.sqrt ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
      hn))
  rw [Real.sqrt_zero] at hinv
  have h := ((tendsto_const_nhds (x := (p : ℝ))).mul hinv).div h1 one_ne_zero
  rw [mul_zero, zero_div] at h
  refine h.congr fun k => ?_
  have hh : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt (hs k)).ne'
  have hsub : (n k : ℝ) - p ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr (hs k))).ne'
  change (p : ℝ) * √((n k : ℝ)⁻¹) / (1 - p / n k) = _
  rw [Real.sqrt_inv, one_sub_div hh]
  have hsn := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (hs k)))).ne'
  field_simp
  ring_nf
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]

-- Exact numerator identities for the two corrections.

private theorem cross_dot {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (x : Fin n → ℝ) (β : Fin p → ℝ) :
    cross A x ⬝ᵥ β = (x ⬝ᵥ (A *ᵥ β)) / n := by
  rw [cross, smul_dotProduct, ← dotProduct_mulVec, smul_eq_mul, div_eq_inv_mul]

private theorem contrast_fit {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) (β c : Fin p → ℝ)
    (y u : Fin m → ℝ) (σ : ℝ) (hy : y = A *ᵥ β + σ • u) (hm : 0 < m) (hq : IsUnit (gram A)) :
    c ⬝ᵥ olsEstimator A y = c ⬝ᵥ β + (σ / Real.sqrt m) * ((c ᵥ* (gram A)⁻¹) ⬝ᵥ score A u) := by
  rw [hy, fitExpansion A β u σ hm hq, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_mulVec]

private theorem oracle_gap {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ)
    (x e u : Fin n → ℝ) (σ : ℝ) (he : e = σ • u) (hx : x = A *ᵥ β + e)
    (hxx : x ⬝ᵥ x ≠ 0) (hn : 0 < n) :
    cross A x ⬝ᵥ β - (x ⬝ᵥ x / n) * (1 - unexplainedFraction x e) =
      -(σ / Real.sqrt n) * (β ⬝ᵥ score A u) := by
  have halg : x ⬝ᵥ x = x ⬝ᵥ (A *ᵥ β) + (A *ᵥ β) ⬝ᵥ e + e ⬝ᵥ e := by
    conv_lhs => arg 2; rw [hx]
    rw [dotProduct_add, add_assoc, ← add_dotProduct, ← hx]
  have hcross : (A *ᵥ β) ⬝ᵥ e = σ * (u ⬝ᵥ (A *ᵥ β)) := by
    rw [he, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  rw [cross_dot, unexplainedFraction, score, dotProduct_smul, dotProduct_comm β,
    ← dotProduct_mulVec, smul_eq_mul, one_sub_div hxx]
  rw [hcross] at halg
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  linear_combination -(n : ℝ) * halg

private theorem adjust_gap {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ)
    (x u : Fin n → ℝ) (σ : ℝ) (hx : x = A *ᵥ β + σ • u) (hxx : x ⬝ᵥ x ≠ 0)
    (hs : p < n) (hq : IsUnit (gram A)) :
    let c := cross A x
    let s := x ⬝ᵥ x / n
    c ⬝ᵥ β - s * adjustedRSquared x A =
      -(σ / Real.sqrt n) * ((c ᵥ* (gram A)⁻¹) ⬝ᵥ score A u) +
      (p : ℝ) / ((n : ℝ) - p) * (s - c ⬝ᵥ olsEstimator A x) := by
  intro c s
  have hn := Nat.zero_lt_of_lt hs
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hd : (n : ℝ) - p ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hs)).ne'
  have hS : s ≠ 0 := div_ne_zero hxx hn'
  have hpred : (x ⬝ᵥ (A *ᵥ olsEstimator A x)) / (x ⬝ᵥ x) = (c ⬝ᵥ olsEstimator A x) / s := by
    rw [show c = cross A x from rfl, cross_dot, show s = _ from rfl, div_div_div_cancel_right₀ hn']
  have hfit := contrast_fit A β c x u σ hx hn hq
  rw [adjustedRSquared, hpred]
  rw [hfit]
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  field_simp
  ring

-- Transfer these identities to convergence in distribution.

private theorem ratio_linearize {R V s c y q θ A B a b d₁ d₂ D : ℝ}
    (hR : R ≠ 0) (hV : V ≠ 0) (hs : s ≠ 0) (hq : q ≠ 0)
    (hy : y = θ * c + d₂ * B) (hc : c - s * q = -d₁ * A + D)
    (ha : a * R * V = -θ * d₁) (hb : b * R * V = d₂) :
    (y / s / q - θ) / V = (a * A + b * B + θ * D / (R * V)) / ((s * q) / R) := by
  rw [hy, ← hb]
  field_simp
  linear_combination θ * hc - A * ha

private theorem transfer_ratio {S : Type*} [MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν]
    {Q H D F : ℕ → S → ℝ} (hH : TendstoInDistribution H atTop id (fun _ => ν) (gaussianReal 0 1))
    (hQ : ∀ᵐ s ∂ν, Tendsto (fun k => Q k s) atTop (𝓝 1)) (hD : ∀ᵐ s ∂ν, Tendsto (fun k => D k s)
        atTop (𝓝 0))
    (hmQ : ∀ k, Measurable (Q k)) (hmD : ∀ k, Measurable (D k)) (hmF : ∀ k, Measurable (F k))
    (heq : ∀ᵐ s ∂ν, ∀ᶠ k in atTop, F k s = (H k s + D k s) / Q k s) :
    TendstoInDistribution F atTop id (fun _ => ν) (gaussianReal 0 1) := by
  have hD' := tendstoInMeasure_of_tendsto_ae (fun k => (hmD k).aestronglyMeasurable) hD
  have hQ' := tendstoInMeasure_of_tendsto_ae (fun k => (hmQ k).aestronglyMeasurable) hQ
  have hh := (hH.add_of_tendstoInMeasure_const hD'
      (fun k => (hmD k).aemeasurable)).div_of_tendstoInMeasure_const
    one_ne_zero hQ' (fun k => (hmQ k).aemeasurable)
  apply ignore_eventual_discrepancy _ hmF heq
  exact hh.congr (fun _ => .of_forall fun _ => rfl) (.of_forall fun x => by simp)

private theorem contrast_coeff_limit {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {p : ℕ} {c : ℕ → S → Fin p → ℝ} {Q : ℕ → S → Matrix (Fin p) (Fin p) ℝ}
    {β : Fin p → ℝ} {q : Matrix (Fin p) (Fin p) ℝ} (hq : IsUnit q)
    (hc : ∀ᵐ s ∂ν, Tendsto (fun k => c k s) atTop (𝓝 (β ᵥ* q)))
    (hQ : ∀ᵐ s ∂ν, Tendsto (fun k => Q k s) atTop (𝓝 q)) :
    ∀ᵐ s ∂ν, Tendsto (fun k => (c k s) ᵥ* (Q k s)⁻¹) atTop (𝓝 β) ∧ ∀ᶠ k in atTop,
        IsUnit (Q k s) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hq
  have hinv : ContinuousAt Inv.inv q := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd.ne_zero
  filter_upwards [hc, hQ] with s hcs hqs
  have hl := (continuous_fst.matrix_vecMul continuous_snd).continuousAt.tendsto.comp
    (hcs.prodMk_nhds (hinv.tendsto.comp hqs))
  change Tendsto _ _ (𝓝 ((β ᵥ* q) ᵥ* q⁻¹)) at hl
  rw [vecMul_vecMul, Matrix.mul_nonsing_inv _ hd, vecMul_one] at hl
  refine ⟨hl, ?_⟩
  filter_upwards [((continuous_id.matrix_det.tendsto _).comp hqs).eventually_ne hd.ne_zero]
      with k hk
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hk)

private theorem bias_rescale {a R V θ d t n p r : ℝ} (ha : a * R * V = -θ * (d / t))
    (hR : R ≠ 0) (hV : V ≠ 0) (ht : t ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0) :
    θ * (p / n * r) / (R * V) = a * (-(p * t / n) / d) * r := by
  field_simp at ha ⊢
  linear_combination p * r * ha

-- Express the two weights in terms of the population error scales.

private theorem rescaled_error {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {Z : Ω → E} {u : Ω → ℝ} {R : ℝ}
    (hu : Measurable u) (h₂ : MemLp u 2 μ) (hm : ∫ ω, u ω ∂μ = 0) (hv : variance u μ = 1)
    (hi : IndepFun Z u μ) (hR : 0 < R) :
    let f := fun ω => (Real.sqrt R)⁻¹ * u ω
    Measurable f ∧ MemLp f 2 μ ∧ (∫ ω, f ω ∂μ) = 0 ∧ R * variance f μ = 1 ∧
      IndepFun Z f μ ∧ ∀ ω, Real.sqrt R * f ω = u ω := by
  intro f
  have hs := (Real.sqrt_pos.mpr hR).ne'
  refine ⟨hu.const_mul _, h₂.const_mul _, ?_, ?_, hi.comp measurable_id (measurable_const_mul _),
      ?_⟩
  · simp [f, integral_const_mul, hm]
  · simp [f, variance_const_mul, hv, inv_pow, Real.sq_sqrt hR.le, hR.ne']
  · intro ω; simp [f, hs]

private theorem weights_equations {R E U θ v : ℝ} {n m : ℕ}
    (hR : 0 < R) (hv : 0 < v) (hn : 0 < n) (hm : 0 < m) :
    let a := -θ * Real.sqrt E / (Real.sqrt R * Real.sqrt v * Real.sqrt n)
    let b := Real.sqrt U / (Real.sqrt R * Real.sqrt v * Real.sqrt m)
    a * R * Real.sqrt v = -θ * (Real.sqrt E * Real.sqrt R / Real.sqrt n) ∧
    b * R * Real.sqrt v = Real.sqrt U * Real.sqrt R / Real.sqrt m := by
  intro a b
  have hr := (Real.sqrt_pos.mpr hR).ne'
  have hv' := (Real.sqrt_pos.mpr hv).ne'
  have hn' := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hm' := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
  constructor <;> dsimp [a, b] <;> field_simp <;> ring_nf <;> rw [Real.sq_sqrt hR.le]

/-- **Reverse two-stage least squares and its adjusted-`R²` correction.**
The common population obeys `X = Z β + ε` and `Y = θ X + ξ`. The prerequisite observational
moment model represents the second equation with zero intercept; its scalar instrument is the
first-stage signal `Z β`, not an individual SNP. Exposure, outcome, and each instrument coordinate
have population mean zero and variance one. The errors are mean-zero normal and their pair is
independent of the instrument vector; their mutual covariance is unrestricted.

The instrument dimension is fixed. Independent observations in both samples have the same
population law; both sample sizes tend to infinity, with no restriction on their relative
growth. Positive first-stage signal variance, positive error variances, a positive-definite
instrument second-moment matrix, and finite fourth moments of the instruments are regularity
conditions. Integrability of the finite-sample
reverse slopes is stated explicitly so null unbiasedness is an ordinary expectation.
The OLS estimate `olsEstimator` is zero on singular designs. Population positive definiteness gives
asymptotically full rank. Adjustment uses `n₁ > p` and the no-intercept, uncentered
regression convention; population mean zero does not require sample means to vanish.

The conclusions are Equation (4), exact null unbiasedness, convergence of the unexplained
fraction to `1 - R²`, attenuation to `θ R²`, convergence of adjusted `R²` to population `R²`,
and consistency and asymptotic normality of both the structural-error correction and its
adjusted-`R²` implementation. The normalizing variance includes
`θ² Var(ε) / (n₁ R²)`, the contribution of the exposure-sample signal/error cross term;
the other contribution is `Var(θ ε + ξ) / (n₂ R²)`. The normalizing variance
`correctedVariance` is the population limit of Equation (7). No exact finite-sample unbiasedness of
the corrected estimator is asserted.

Source: L. Fang and W. Pan, "A Modification to Two-Stage Least Squares With Genetic
Applications", Statistics in Medicine (2025), Section 2, Equations (1)–(4) and (7), and Theorem 1,
https://doi.org/10.1002/sim.70308. -/
public theorem reverse_two_stage_least_squares
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : ℕ) (M : LinearMomentModel μ) (Z : Ω → Fin p → ℝ) (β : Fin p → ℝ)
    (ε : Ω → ℝ) (σe₂ σξ₂ : ℝ≥0)
    (hIntercept : M.intercept = 0)
    (hSignal : ∀ ω, M.instrument ω = dotProduct (Z ω) β)
    (hFirstStage : ∀ ω, M.exposure ω = M.instrument ω + ε ω)
    (hZ : Measurable Z) (hε : Measurable ε)
    (hX : Measurable M.exposure) (hY : Measurable M.outcome)
    (hξ : Measurable M.residual)
    (hZFourth : ∀ j, MemLp (fun ω => Z ω j) 4 μ)
    (hZMean : ∀ j, ∫ ω, Z ω j ∂μ = 0)
    (hZVar : ∀ j, variance (fun ω => Z ω j) μ = 1)
    (hXMean : ∫ ω, M.exposure ω ∂μ = 0)
    (hXVar : variance M.exposure μ = 1)
    (hYMean : ∫ ω, M.outcome ω ∂μ = 0)
    (hYVar : variance M.outcome μ = 1)
    (hεLaw : HasLaw ε (gaussianReal 0 σe₂) μ)
    (hξLaw : HasLaw M.residual (gaussianReal 0 σξ₂) μ)
    (hεVar : 0 < σe₂) (hξVar : 0 < σξ₂)
    (hExogeneity : IndepFun Z (fun ω => (ε ω, M.residual ω)) μ)
    (hGram : Matrix.PosDef (fun i j => ∫ ω, Z ω i * Z ω j ∂μ))
    (hRelevance : 0 < variance M.instrument μ)
    (W : Fin 2 × ℕ → S → Ω)
    (hSamples : ∀ i, MeasurePreserving (W i) ν μ)
    (hIndependent : iIndepFun W ν)
    (n₁ n₂ : ℕ → ℕ)
    (hSize₁ : ∀ k, p < n₁ k) (hSize₂ : ∀ k, p < n₂ k)
    (hGrowth₁ : Tendsto n₁ atTop atTop) (hGrowth₂ : Tendsto n₂ atTop atTop)
    (hIntegrable : ∀ k, Integrable (fun ω => reverseSlope
      (sampleData (n₁ k) (n₂ k) p M.exposure M.outcome Z W ω)) ν) :
    let d := fun k ω => sampleData (n₁ k) (n₂ k) p M.exposure M.outcome Z W ω
    let e := fun k ω => sampleErrors (n₁ k) ε W ω
    let θ := M.coefficient
    let R₂ := variance M.instrument μ
    let θhat := fun k ω => reverseSlope (d k ω)
    let κ := fun k ω => unexplainedFraction (d k ω).x₁ (e k ω)
    let rAdj := fun k ω => adjustedRSquared (d k ω).x₁ (d k ω).Z₁
    let θoracle := fun k ω => θhat k ω / (1 - κ k ω)
    let θadj := fun k ω => θhat k ω / rAdj k ω
    let v := fun k => correctedVariance μ θ R₂ ε M.residual (n₁ k) (n₂ k)
    (∀ k, ∀ᵐ ω ∂ν,
      dotProduct (d k ω).x₁ (d k ω).x₁ ≠ 0 ∧
      θhat k ω = θ - θ * κ k ω -
        θ * dotProduct ((d k ω).Z₁.mulVec β) (e k ω) /
          dotProduct (d k ω).x₁ (d k ω).x₁ +
        dotProduct (d k ω).x₁ ((d k ω).Z₁.mulVec
          (olsEstimator (d k ω).Z₂ (d k ω).y₂ - θ • β)) /
          dotProduct (d k ω).x₁ (d k ω).x₁) ∧
    (θ = 0 → ∀ k, ∫ ω, θhat k ω ∂ν = 0) ∧
    TendstoInMeasure ν κ atTop (fun _ => 1 - R₂) ∧
    TendstoInMeasure ν θhat atTop (fun _ => θ * R₂) ∧
    TendstoInMeasure ν rAdj atTop (fun _ => R₂) ∧
    TendstoInMeasure ν θoracle atTop (fun _ => θ) ∧
    TendstoInMeasure ν θadj atTop (fun _ => θ) ∧
    TendstoInDistribution (fun k ω => (θoracle k ω - θ) / Real.sqrt (v k))
      atTop (fun x : ℝ => x) (fun _ => ν) (gaussianReal 0 1) ∧
    TendstoInDistribution (fun k ω => (θadj k ω - θ) / Real.sqrt (v k))
      atTop (fun x : ℝ => x) (fun _ => ν) (gaussianReal 0 1) := by
  intro d e θ R t κ r tor ta v
  -- Population moment identities and the strong laws for the two fitted regressions.
  have h0e : ∫ ω, ε ω ∂μ = 0 := hεLaw.integral_eq.trans integral_id_gaussianReal
  have h0ξ : ∫ ω, M.residual ω ∂μ = 0 := by
    have hy : M.outcome = fun ω => θ * M.exposure ω + M.residual ω := funext fun ω => by
      rw [M.outcome_eq, hIntercept, zero_add]
    rw [hy, integral_add (f := fun ω => θ * M.exposure ω)
      ((M.memLp_exposure.const_mul θ).integrable one_le_two)
          (M.memLp_residual.integrable one_le_two),
      integral_const_mul, hXMean, mul_zero, zero_add] at hYMean
    exact hYMean
  have he2 : MemLp ε 2 μ := hεLaw.memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have heI : IndepFun Z ε μ := hExogeneity.comp measurable_id measurable_fst
  have hz2 (j) := (hZFourth j).mono_exponent (show (2 : ENNReal) ≤ 4 by norm_num)
  have hdot : Measurable (fun z : Fin p → ℝ => z ⬝ᵥ β) := by unfold dotProduct; fun_prop
  have hgI : IndepFun M.instrument ε μ := by
    rw [funext hSignal]; exact heI.comp hdot measurable_id
  let u := fun ω => θ * ε ω + M.residual ω
  have hum : Measurable u := (measurable_const.mul hε).add hξ
  have hu2 : MemLp u 2 μ := (he2.const_mul θ).add M.memLp_residual
  have hu0 : ∫ ω, u ω ∂μ = 0 := by
    simp [u, integral_add ((he2.const_mul θ).integrable one_le_two)
      (M.memLp_residual.integrable one_le_two), integral_const_mul, h0e, h0ξ]
  have huI : IndepFun Z u μ := hExogeneity.comp measurable_id
    ((measurable_const.mul measurable_fst).add measurable_snd)
  have hreg (ω) : M.outcome ω = Z ω ⬝ᵥ (θ • β) + u ω := by
    rw [M.outcome_eq, hIntercept, zero_add, hFirstStage, hSignal, dotProduct_smul]
    dsimp [θ, u]; ring
  have hreg₁ (ω) : M.exposure ω = Z ω ⬝ᵥ β + ε ω := by rw [hFirstStage, hSignal]
  have hfit₁ := rowOLS_model hSamples hIndependent hZ hε hz2 he2 h0e heI hGram hreg₁ 0 hGrowth₁
  have hfit₂ := rowOLS_model hSamples hIndependent hZ hum hz2 hu2 hu0 huI hGram hreg 1 hGrowth₂
  have hmom := momentLimits hSamples hIndependent hGrowth₁ hX hε hZ M.memLp_exposure
    M.memLp_instrument he2 hz2 hXMean h0e hXVar hSignal hFirstStage hgI
  obtain ⟨hc, hav⟩ := hmom
  let c := fun j => ∫ ω, M.exposure ω * Z ω j ∂μ
  change c ⬝ᵥ β = R at hc
  have hdf : Tendsto (fun k => (n₁ k : ℝ) / ((n₁ k : ℝ) - p)) atTop (𝓝 1) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (p : ℝ)).comp hGrowth₁
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at h'
    have hh := h'.inv₀ one_ne_zero
    rw [inv_one] at hh
    refine hh.congr fun k => ?_
    have hn : (n₁ k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt (hSize₁ k)).ne'
    change (1 - p / (n₁ k : ℝ))⁻¹ = _
    rw [one_sub_div hn, inv_div]
  have halim : ∀ᵐ s ∂ν, Tendsto (fun k => κ k s) atTop (𝓝 (1 - R)) ∧
      Tendsto (fun k => t k s) atTop (𝓝 (θ * R)) ∧ Tendsto (fun k => r k s) atTop (𝓝 R) := by
    filter_upwards [hav, hfit₁, hfit₂] with s havs h₁ h₂
    obtain ⟨hxx, hee, hcross⟩ := havs
    have hκ := hee.div hxx one_ne_zero
    rw [div_one] at hκ
    have hpred {b : ℕ → Fin p → ℝ} {b₀ : Fin p → ℝ} (hb : Tendsto b atTop (𝓝 b₀)) :
        Tendsto (fun k => ((d k s).x₁ ⬝ᵥ ((d k s).Z₁ *ᵥ b k)) /
          ((d k s).x₁ ⬝ᵥ (d k s).x₁)) atTop (𝓝 (c ⬝ᵥ b₀)) := by
      have hprod := (continuous_fst.dotProduct continuous_snd).continuousAt.tendsto.comp
        (hcross.prodMk_nhds hb)
      have h := hprod.div hxx one_ne_zero
      rw [div_one] at h
      refine h.congr fun k => ?_
      exact (row_prediction (Nat.zero_lt_of_lt (hSize₁ k)).ne' _ _ _).symm
    have ht := hpred h₂
    rw [dotProduct_smul, hc, smul_eq_mul] at ht
    have hfit := hpred h₁
    rw [hc] at hfit
    have hr := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hfit).mul hdf)
    rw [mul_one, sub_sub_cancel] at hr
    refine ⟨hκ.congr fun k => ?_, ht, hr.congr fun k => ?_⟩
    · simp only [Pi.div_apply, κ, e, d, sampleData, sampleErrors, unexplainedFraction, rowMean,
        div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt (hSize₁ k)).ne' :
          (n₁ k : ℝ) ≠ 0), dotProduct, sq]
    · change 1 - _ * (_ / _) = 1 - _ * _ / _
      rw [mul_div_assoc]
      rfl
  have hWm (i) : Measurable (W i) := (hSamples i).measurable
  have hkM (k) : Measurable (κ k) := by
    unfold κ unexplainedFraction d e sampleData sampleErrors dotProduct
    fun_prop (disch := exact (hSamples _).measurable)
  have htM (k) : Measurable (t k) := by
    have fit := measurable_fit (Z := fun s => (d k s).Z₂) (y := fun s => (d k s).y₂)
      (by dsimp [d, sampleData]; fun_prop (disch := exact (hSamples _).measurable))
      (by dsimp [d, sampleData]; fun_prop (disch := exact (hSamples _).measurable))
    unfold t reverseSlope; dsimp [d, sampleData] at fit ⊢
    unfold dotProduct Matrix.mulVec; fun_prop (disch := exact (hSamples _).measurable)
  have hrM (k) : Measurable (r k) := by
    have fit := measurable_fit (Z := fun s => (d k s).Z₁) (y := fun s => (d k s).x₁)
      (by dsimp [d, sampleData]; fun_prop (disch := exact (hSamples _).measurable))
      (by dsimp [d, sampleData]; fun_prop (disch := exact (hSamples _).measurable))
    unfold r adjustedRSquared; dsimp [d, sampleData] at fit ⊢
    unfold dotProduct Matrix.mulVec; fun_prop (disch := exact (hSamples _).measurable)
  refine ⟨fun k => ae_slope_decomposition M hSignal hFirstStage hZ hε hεLaw hεVar hExogeneity
      hSamples
    (Nat.zero_lt_of_lt (hSize₁ k)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h k
    have hy : M.outcome = M.residual := funext fun ω => by
      rw [M.outcome_eq, hIntercept, show M.coefficient = 0 from h]; ring
    have hnull : HasLaw M.outcome (gaussianReal 0 σξ₂) μ := hy ▸ hξLaw
    rw [hnull.variance_eq, variance_id_gaussianReal] at hYVar
    have hunit : σξ₂ = 1 := NNReal.eq hYVar
    exact integral_null hSamples hIndependent _ _ hX hY hZ (hunit ▸ hnull :
      HasLaw M.outcome (gaussianReal 0 1) μ) (hy ▸ hExogeneity.comp measurable_id measurable_snd)
  · exact tendstoInMeasure_of_tendsto_ae (fun k => (hkM k).aestronglyMeasurable)
      (halim.mono fun _ h => h.1)
  · exact tendstoInMeasure_of_tendsto_ae (fun k => (hIntegrable k).aestronglyMeasurable)
      (halim.mono fun _ h => h.2.1)
  · exact tendstoInMeasure_of_tendsto_ae (fun k => (hrM k).aestronglyMeasurable)
      (halim.mono fun _ h => h.2.2)
  · apply tendstoInMeasure_of_tendsto_ae (f := tor) (g := fun _ => θ)
      (fun k => ((htM k).div (measurable_const.sub (hkM k))).aestronglyMeasurable)
    filter_upwards [halim] with s h
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub h.1
    rw [sub_sub_cancel] at hh
    simpa only [Pi.div_def, mul_div_cancel_right₀ _ (show R ≠ 0 from hRelevance.ne')]
        using h.2.1.div hh hRelevance.ne'
  · apply tendstoInMeasure_of_tendsto_ae (fun k => ((htM k).div (hrM k)).aestronglyMeasurable)
    filter_upwards [halim] with s h
    simpa only [Pi.div_def, mul_div_cancel_right₀ _ (show R ≠ 0 from hRelevance.ne')]
        using h.2.1.div h.2.2 hRelevance.ne'
  · -- Normalize the scores, including the case where the outcome error vanishes almost surely.
    let E := variance ε μ
    let U := variance u μ
    have hE : 0 < E := by
      change 0 < variance ε μ
      rw [hεLaw.variance_eq, variance_id_gaussianReal]
      exact_mod_cast hεVar
    have hU : 0 ≤ U := variance_nonneg _ _
    have hpos : θ ≠ 0 ∨ 0 < U := by
      by_cases h : θ = 0
      · right
        have heq : u = M.residual := funext fun ω => by simp [u, h]
        change 0 < variance u μ
        rw [heq, hξLaw.variance_eq, variance_id_gaussianReal]
        exact_mod_cast hξVar
      · exact Or.inl h
    let se := Real.sqrt E
    let su := Real.sqrt U
    let sr := Real.sqrt R
    have hR : 0 < R := hRelevance
    have hsr : 0 < sr := Real.sqrt_pos.mpr hR
    have hse : 0 < se := Real.sqrt_pos.mpr hE
    let e₀ := fun ω => se⁻¹ * ε ω
    have ⟨he₂, he₀, hev, heeq⟩ := rescale_unit he2 h0e hE
    have hem : Measurable e₀ := hε.const_mul _
    have hei : IndepFun Z e₀ μ := heI.comp measurable_id (measurable_const_mul _)
    obtain ⟨u₀, hum₀, hu₂, hμu, huv, hui, hueq⟩ := standardize_or_fallback hum hu2 hu0 huI hem he₂
        he₀ hev hei
    let f := fun ω => sr⁻¹ * e₀ ω
    let g := fun ω => sr⁻¹ * u₀ ω
    have ⟨hfm, hf2, hf0, hfv, hfi, hfe⟩ := rescaled_error hem he₂ he₀ hev hei hR
    have ⟨hgm, hg2, hg0, hgv, hgi, hge⟩ := rescaled_error hum₀ hu₂ hμu huv hui hR
    have hef (ω) : ε ω = (se * sr) * f ω := by rw [mul_assoc, hfe]; exact heeq ω
    have hug : u =ᵐ[μ] fun ω => (su * sr) * g ω := by
      filter_upwards [hueq] with ω hω
      rw [mul_assoc, hge]; exact hω
    have hsig2 : MemLp (fun ω => Z ω ⬝ᵥ β) 2 μ := funext hSignal ▸ M.memLp_instrument
    have hsigm : (∫ ω, Z ω ⬝ᵥ β ∂μ) = 0 := by
      simp only [dotProduct, integral_finsetSum (f := fun j ω => Z ω j * β j) Finset.univ
        (fun j _ => ((hz2 j).integrable one_le_two).mul_const _), integral_mul_const, hZMean,
            zero_mul,
        Finset.sum_const_zero]
    have hsigv : variance (fun ω => Z ω ⬝ᵥ β) μ = R := by rw [← funext hSignal]
    let A₁ := fun k s => (d k s).Z₁
    let A₂ := fun k s => (d k s).Z₂
    let f₁ := fun k (s : S) (i : Fin (n₁ k)) => f (W (0, i.val) s)
    let g₂ := fun k (s : S) (i : Fin (n₂ k)) => g (W (1, i.val) s)
    let T₁ := fun k s => score (A₁ k s) (f₁ k s)
    let T₂ := fun k s => score (A₂ k s) (g₂ k s)
    obtain ⟨ht₁, htβ, het⟩ := design_scores hSamples hIndependent β 0 hGrowth₁ hZ hfm hz2 hZMean
        hZVar hf2 hf0 hfi hsig2 hsigm (hsigv ▸ hfv)
    obtain ⟨ht₂, huβ, heu⟩ := design_scores hSamples hIndependent β 1 hGrowth₂ hZ hgm hz2 hZMean
        hZVar hg2 hg0 hgi hsig2 hsigm (hsigv ▸ hgv)
    have hind (k) : IndepFun (fun s => β ⬝ᵥ T₁ k s) (fun s => β ⬝ᵥ T₂ k s) ν := by
      exact (score_indep hSamples hIndependent ((hdot.comp hZ).mul hfm) ((hdot.comp hZ).mul hgm)
          _ _).congr
        (.of_forall fun s => (het k s).symm) (.of_forall fun s => (heu k s).symm)
    let a := fun k => -θ * se / (sr * Real.sqrt (v k) * Real.sqrt (n₁ k))
    let b := fun k => su / (sr * Real.sqrt (v k) * Real.sqrt (n₂ k))
    have hw (k) : 0 < v k ∧ a k ^ 2 + b k ^ 2 = 1 := weight_scales hR hE hU hpos
      (Nat.zero_lt_of_lt (hSize₁ k)) (Nat.zero_lt_of_lt (hSize₂ k))
    have hab (k) := weights_equations (E := E) (U := U) (θ := θ) hR (hw k).1
      (Nat.zero_lt_of_lt (hSize₁ k)) (Nat.zero_lt_of_lt (hSize₂ k))
    let C := fun k s => cross (A₁ k s) (d k s).x₁
    let K₁ := fun k s => (C k s) ᵥ* (gram (A₁ k s))⁻¹
    let K₂ := fun k s => (C k s) ᵥ* (gram (A₂ k s))⁻¹
    have hCp := cross_pop hZ hz2 he2 h0e heI hreg₁
    change c = β ᵥ* popGram Z μ at hCp
    have hC : ∀ᵐ s ∂ν, Tendsto (fun k => C k s) atTop (𝓝 (β ᵥ* popGram Z μ)) := by
      rw [← hCp]
      filter_upwards [hav] with s h
      exact h.2.2.congr fun k => funext fun j => by
        simp [C, cross, vecMul, dotProduct, rowMean, A₁, d, sampleData, div_eq_inv_mul]
    have hK₁ := contrast_coeff_limit (q := popGram Z μ) hGram.isUnit hC
      (gram_limit hZ hz2 hSamples hIndependent 0 hGrowth₁)
    have hK₂ := contrast_coeff_limit (q := popGram Z μ) hGram.isUnit hC
      (gram_limit hZ hz2 hSamples hIndependent 1 hGrowth₂)
    have hAm₁ (k) : Measurable (A₁ k) := by dsimp [A₁, d, sampleData]; fun_prop
    have hAm₂ (k) : Measurable (A₂ k) := by dsimp [A₂, d, sampleData]; fun_prop
    have hCm (k) : Measurable (C k) := by
      dsimp [C, cross, A₁, d, sampleData, vecMul, dotProduct]
      fun_prop
    -- The two leading contrasts agree in the limit; only the exposure coefficients differ.
    let H₁ := fun k s => a k * (β ⬝ᵥ T₁ k s) + b k * (K₂ k s ⬝ᵥ T₂ k s)
    let H₂ := fun k s => a k * (K₁ k s ⬝ᵥ T₁ k s) + b k * (K₂ k s ⬝ᵥ T₂ k s)
    have hH₁ : TendstoInDistribution H₁ atTop id (fun _ => ν) (gaussianReal 0 1) :=
      random_contrasts (L := fun _ _ => β) (K := K₂) ht₁ ht₂ htβ huβ hind (fun k => (hw k).2)
        (.of_forall fun _ => tendsto_const_nhds) (hK₂.mono fun _ h => h.1)
            (fun _ => measurable_const)
        (fun k => measurable_coeff (hAm₂ k) (hCm k))
    have hH₂ : TendstoInDistribution H₂ atTop id (fun _ => ν) (gaussianReal 0 1) :=
      random_contrasts (L := K₁) (K := K₂) ht₁ ht₂ htβ huβ hind (fun k => (hw k).2)
        (hK₁.mono fun _ h => h.1) (hK₂.mono fun _ h => h.1)
        (fun k => measurable_coeff (hAm₁ k) (hCm k)) (fun k => measurable_coeff (hAm₂ k) (hCm k))
    let ss := fun k s => ((d k s).x₁ ⬝ᵥ (d k s).x₁) / (n₁ k : ℝ)
    let res := fun k s => ss k s - C k s ⬝ᵥ olsEstimator (A₁ k s) (d k s).x₁
    let df := fun k => -((p : ℝ) * Real.sqrt (n₁ k) / ((n₁ k : ℝ) - p)) / (se * sr)
    let bias := fun k s => a k * df k * res k s
    let qO := fun k s => ss k s * (1 - κ k s) / R
    let qA := fun k s => ss k s * r k s / R
    have hss : ∀ᵐ s ∂ν, Tendsto (fun k => ss k s) atTop (𝓝 1) := by
      filter_upwards [hav] with s h
      simpa only [ss, rowMean, d, sampleData, dotProduct, sq] using h.1
    have hres : ∀ᵐ s ∂ν, Tendsto (fun k => res k s) atTop (𝓝 (1 - R)) := by
      filter_upwards [hss, hC, hfit₁] with s hs hcs hfs
      rw [← hCp] at hcs
      have h := (continuous_fst.dotProduct continuous_snd).continuousAt.tendsto.comp
          (hcs.prodMk_nhds hfs)
      rw [← hc]
      exact hs.sub h
    have hadf : Tendsto (fun k => a k * df k) atTop (𝓝 0) := by
      have h := (corrected_bias_factor hGrowth₁ hSize₁).neg.div_const (se * sr)
      refine bdd_le_mul_tendsto_zero' 1 (.of_forall fun k => ?_) (by simpa only [neg_zero,
          zero_div] using h)
      have hb := (hw k).2
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (b k)]
    have hbias : ∀ᵐ s ∂ν, Tendsto (fun k => bias k s) atTop (𝓝 0) := by
      filter_upwards [hres] with s hs
      simpa only [zero_mul] using hadf.mul hs
    have hq : ∀ᵐ s ∂ν, Tendsto (fun k => qO k s) atTop (𝓝 1) ∧ Tendsto (fun k => qA k s)
        atTop (𝓝 1) := by
      filter_upwards [hss, halim] with s hs h
      refine ⟨?_, ?_⟩
      · simpa only [sub_sub_cancel, one_mul, div_self hR.ne'] using
          (hs.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h.1)).div_const R
      · simpa only [one_mul, div_self hR.ne'] using (hs.mul h.2.2).div_const R
    have hxm (k) : Measurable (fun s => (d k s).x₁) := by dsimp [d, sampleData]; fun_prop
    have hsm (k) : Measurable (ss k) := by dsimp [ss, dotProduct, d, sampleData]; fun_prop
    have hfitm (k) := measurable_fit (hAm₁ k) (hxm k)
    have hbim (k) : Measurable (bias k) := by dsimp [bias, res, dotProduct]; fun_prop
    have hug' : ∀ᵐ s ∂ν, ∀ i : ℕ, u (W (1, i) s) = (su * sr) * g (W (1, i) s) :=
      ae_all_iff.mpr (fun i => (hSamples (1, i)).quasiMeasurePreserving.ae hug)
    -- On the eventually full-rank designs these are exact, not asymptotic, identities.
    have heqs : ∀ᵐ s ∂ν, ∀ᶠ k in atTop,
        ((tor k s - θ) / Real.sqrt (v k) = (H₁ k s + 0) / qO k s) ∧
        ((ta k s - θ) / Real.sqrt (v k) = (H₂ k s + bias k s) / qA k s) := by
      filter_upwards [hss, halim, hK₁, hK₂, hug'] with s hss' hlim hk₁ hk₂ hugω
      have ho := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim.1
      rw [sub_sub_cancel] at ho
      filter_upwards [hss'.eventually_ne one_ne_zero, ho.eventually_ne hR.ne',
        hlim.2.2.eventually_ne hR.ne', hk₁.2, hk₂.2] with k hsn hok hak hunit₁ hunit₂
      have hn := Nat.zero_lt_of_lt (hSize₁ k)
      have hm := Nat.zero_lt_of_lt (hSize₂ k)
      have hn' := (Nat.cast_pos.mpr hn : (0 : ℝ) < n₁ k).ne'
      have hxzero : (d k s).x₁ ⬝ᵥ (d k s).x₁ ≠ 0 := by
        intro h; exact hsn (by simp [ss, h])
      have he' : e k s = (se * sr) • f₁ k s := funext fun i => hef _
      have hx : (d k s).x₁ = A₁ k s *ᵥ β + e k s := funext fun i => hreg₁ _
      have hy : (d k s).y₂ = A₂ k s *ᵥ (θ • β) + (su * sr) • g₂ k s := by
        funext i
        exact (hreg _).trans (congrArg (_ + ·) (hugω i.val))
      have htEq : t k s = (C k s ⬝ᵥ olsEstimator (A₂ k s) (d k s).y₂) / ss k s := by
        rw [show C k s = cross (A₁ k s) (d k s).x₁ from rfl, cross_dot,
          show ss k s = (d k s).x₁ ⬝ᵥ (d k s).x₁ / n₁ k from rfl, div_div_div_cancel_right₀ hn']
        rfl
      have hγ := contrast_fit (A₂ k s) (θ • β) (C k s) _ (g₂ k s) (su * sr) hy hm hunit₂
      rw [dotProduct_smul, smul_eq_mul] at hγ
      have hV := (Real.sqrt_pos.mpr (hw k).1).ne'
      have ha := (hab k).1
      have hb := (hab k).2
      constructor
      · have hgap := oracle_gap (A₁ k s) β (d k s).x₁ (e k s) (f₁ k s) _ he' hx hxzero hn
        change (t k s / (1 - κ k s) - θ) / _ = _
        rw [htEq]
        simpa only [add_zero, mul_zero, zero_div]
            using ratio_linearize (D := 0) hR.ne' hV hsn hok hγ
          (by simpa only [add_zero] using hgap) ha hb
      · have hgap := adjust_gap (A₁ k s) β (d k s).x₁ (f₁ k s) _ (hx.trans (congrArg (_ + ·) he'))
          hxzero (hSize₁ k) hunit₁
        have hd : (n₁ k : ℝ) - p ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr (hSize₁ k))).ne'
        have hnr := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
        have ha' : a k * R * Real.sqrt (v k) = -θ * ((se * sr) / Real.sqrt (n₁ k)) := ha
        have hbias' : θ * (((p : ℝ) / ((n₁ k : ℝ) - p)) * res k s) / (R * Real.sqrt (v k))
            = bias k s := by
          exact bias_rescale ha' hR.ne' hV hnr (mul_ne_zero hse.ne' hsr.ne') hd
        change (t k s / r k s - θ) / _ = _
        rw [htEq]
        exact (ratio_linearize hR.ne' hV hsn hak hγ hgap ha hb).trans (by rw [hbias'])
    constructor
    · apply transfer_ratio (Q := qO) (D := fun _ _ => 0) hH₁ (hq.mono fun _ h => h.1)
        (.of_forall fun _ => tendsto_const_nhds) _ (fun _ => measurable_const) _
        (heqs.mono fun _ h => h.mono fun _ hk => hk.1)
      · intro k; dsimp [qO]; fun_prop
      · intro k; dsimp only [tor]; fun_prop
    · apply transfer_ratio (Q := qA) hH₂ (hq.mono fun _ h => h.2) hbias _ hbim _
        (heqs.mono fun _ h => h.mono fun _ hk => hk.2)
      · intro k; dsimp [qA]; fun_prop
      · intro k; dsimp only [ta]; fun_prop

end WantedExt.Biology.StatisticalGenetics.ReverseTwoStageLeastSquaresWanted
