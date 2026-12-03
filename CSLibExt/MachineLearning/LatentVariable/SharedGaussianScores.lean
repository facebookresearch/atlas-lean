/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LatentVariable.ProbabilisticPCA
public import CSLibExt.MachineLearning.KMeans
public import MathlibExt.Probability.Distributions.GaussianConditioning
public import MathlibExt.Analysis.Convex.SoftThresholdBlock
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Shared Gaussian scores for matched views

A feature belongs to one view; the fiber of the view map is its row index set, so different
views need not have the same number of features. Columns refer to the same observations in every
view. For `q + 1` proposed groups there are `q` latent coordinates. The centered Gaussian model
has no intercept. Centering is a convention on the input, not a constraint that independent
Gaussian draws have sample mean exactly zero.

Source: R. Shen, A. B. Olshen and M. Ladanyi, *Integrative clustering of multiple genomic data
types using a joint latent variable model with application to breast and lung cancer subtype
analysis*, Bioinformatics 25 (2009), 2906–2912, §§2.2–2.4, doi:10.1093/bioinformatics/btp543.
-/

@[expose] public noncomputable section

namespace Cslib.MachineLearning.LatentVariable.SharedGaussianScores

open MeasureTheory ProbabilityTheory Matrix

/-- Parameters for `T` matched views with `d` stacked rows. The rows over `t` give the loading
matrix and diagonal noise variances for that view. Strict positivity is imposed on noise alone,
not on the rank of the loadings. -/
structure Model (T d q : ℕ) where
  view : Fin d → Fin T
  W : Matrix (Fin d) (Fin q) ℝ
  ψ : Fin d → ℝ
  positive : ∀ i, 0 < ψ i

namespace Model

variable {T d q : ℕ} (m : Model T d q)

/-- One paired draw: an independent standard score and centered diagonal Gaussian noise. -/
def columnLaw : Measure (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)) :=
  (stdGaussian _).prod (multivariateGaussian 0 (diagonal m.ψ))

instance : IsProbabilityMeasure m.columnLaw := by unfold columnLaw; infer_instance

/-- Given a score `z` and noise `ε`, the stacked observation is `x = Wz + ε`. Every
feature uses the same vector `z`; the assignment of rows to views does not change this map. -/
def observe (u : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := toEuclideanLin m.W u.1 + u.2

/-- For a feature row `i` in view `t`, the observed coordinate is
`xᵢ = ∑ₖ Wᵢₖ zₖ + εᵢ`. The sum uses the latent vector of this observation, not a separate
vector for each view. -/
theorem observe_view (t : Fin T) (i : {i // m.view i = t})
    (u : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)) :
    m.observe u i = (∑ k, m.W i k * u.1 k) + u.2 i := rfl

/-- The stacked feature covariance is `Σ = WWᵀ + diag(ψ)`: the loadings contribute
`WWᵀ` across all feature rows, and the independent noise adds `ψᵢ > 0` to diagonal entry `i`. -/
def covariance : Matrix (Fin d) (Fin d) ℝ := m.W * m.Wᵀ + diagonal m.ψ

/-- For features `i` and `j` in distinct views, `Σᵢⱼ = ∑ₖ Wᵢₖ Wⱼₖ`, the dot
product of their loading rows. There is no diagonal noise contribution; the sum may vanish. -/
theorem covariance_cross {i j : Fin d} (h : m.view i ≠ m.view j) :
    m.covariance i j = ∑ k, m.W i k * m.W j k := by
  have hij : i ≠ j := fun e => h (congrArg m.view e)
  simp only [covariance, Matrix.add_apply, Matrix.mul_apply, transpose_apply,
    diagonal_apply_ne _ hij, add_zero]

/-- The shared signal has rank at most the number of latent coordinates, not necessarily equal. -/
theorem signal_rank_le : (m.W * m.Wᵀ).rank ≤ q := by
  simpa using (rank_mul_le_left m.W m.Wᵀ).trans m.W.rank_le_card_width

/-- Positive unique variances keep the stacked covariance invertible even for singular signal. -/
theorem covariance_posDef : m.covariance.PosDef := by
  apply PosDef.posSemidef_add _ (posDef_diagonal_iff.mpr m.positive)
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose m.W

theorem measurable_observe : Measurable m.observe :=
  ((MetaMathlibExt.continuous_toEuclideanLin m.W).measurable.comp measurable_fst).add measurable_snd

private theorem scoreNoise_indep : IndepFun Prod.fst Prod.snd m.columnLaw :=
  indepFun_prod (X := id) (Y := id) measurable_id measurable_id

private theorem score_hasLaw : HasLaw Prod.fst (stdGaussian _) m.columnLaw :=
  measurePreserving_fst.hasLaw

private theorem noise_hasLaw :
    HasLaw Prod.snd (multivariateGaussian 0 (diagonal m.ψ)) m.columnLaw :=
  measurePreserving_snd.hasLaw

/-- With independent `z ∼ N(0,I)` and `ε ∼ N(0,diag(ψ))`, the observed column
`Wz + ε` has law `N(0,Σ)`, where `Σ = WWᵀ + diag(ψ)`. All `ψᵢ` are positive, but no
full-rank hypothesis on `W` is needed. -/
theorem map_observe : m.columnLaw.map m.observe = multivariateGaussian 0 m.covariance := by
  unfold observe covariance
  simpa only [add_zero] using
    ProbabilisticPCA.factorAnalysis_map_eq (fun i => (m.positive i).le) m.score_hasLaw
      m.noise_hasLaw m.scoreNoise_indep m.W 0

/-- The product law of `n` independent latent/noise pairs before forming the
observations. In each pair, `zⱼ ∼ N(0,I)` is independent of `εⱼ ∼ N(0,diag(ψ))`. -/
def sampleLaw (n : ℕ) := Measure.pi (fun _ : Fin n => m.columnLaw)

instance (n : ℕ) : IsProbabilityMeasure (m.sampleLaw n) := by unfold sampleLaw; infer_instance

/-- Observed columns remain independent after applying the shared-score observation map. -/
theorem independent_columns (n : ℕ) :
    iIndepFun (fun j u => m.observe (u j)) (m.sampleLaw n) :=
  iIndepFun_pi (fun _ => m.measurable_observe.aemeasurable)

/-- Mapping each of `n` independent pairs to `xⱼ = Wzⱼ + εⱼ` gives the product
over **columns** of `N(0,Σ)`, where `Σ = WWᵀ + diag(ψ)`. This does not assert independence
or dependence between views of one column. For two one-feature views, `W = I₂` and unit noise
variances give `Σ = 2I₂`, so the two observed coordinates are independent in that case. -/
theorem map_samples (n : ℕ) :
    (m.sampleLaw n).map (fun u j => m.observe (u j)) =
      Measure.pi (fun _ : Fin n => multivariateGaussian 0 m.covariance) := by
  rw [sampleLaw, Measure.pi_map_pi (fun _ => m.measurable_observe.aemeasurable)]
  simp only [m.map_observe]

/-- For a stacked observation `x` at fixed parameters, the score is `Ax`, where
`Σ = WWᵀ + diag(ψ)` and `A = WᵀΣ⁻¹`. Positive noise variances make `Σ` invertible. Using
estimates for `W` and `ψ` gives a plug-in score; this map does not fit parameters or labels. -/
def score (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin q) :=
  toEuclideanLin (m.Wᵀ * m.covariance⁻¹) x

/-- Let `Σ = WWᵀ + diag(ψ)` and `A = WᵀΣ⁻¹`. In the model `x = Wz + ε` with
independent standard Gaussian `z` and Gaussian noise `ε ∼ N(0,diag(ψ))`, all `ψᵢ > 0`, the
conditional law of `z` given the entire column `x` is `N(Ax, I − AW)` for almost every `x`
under its observed law. -/
theorem conditional_law : ∀ᵐ x ∂m.columnLaw.map m.observe,
    condDistrib Prod.fst m.observe m.columnLaw x = multivariateGaussian (m.score x)
      (1 - m.Wᵀ * m.covariance⁻¹ * m.W) := by
  have hunit := (isUnit_iff_isUnit_det _).mp m.covariance_posDef.isUnit
  have h := MetaMathlibExt.condDistrib_linear_add_of_indepFun
    measurable_fst measurable_snd m.scoreNoise_indep PosSemidef.one
    (posSemidef_diagonal_iff.mpr (fun i => (m.positive i).le))
    (m := 0) (by simpa only [multivariateGaussian_zero_one] using m.score_hasLaw.map_eq)
    m.noise_hasLaw.map_eq m.W (by simpa only [Matrix.mul_one, covariance] using hunit)
  unfold observe score covariance
  simpa only [Matrix.one_mul, Matrix.mul_one, map_zero, sub_zero, zero_add] using h

/-- For one column `x = Wz + ε` drawn from the shared Gaussian model,
`E[z | x] = WᵀΣ⁻¹x` almost surely under the latent/noise law, with
`Σ = WWᵀ + diag(ψ)` and `ψᵢ > 0`. Conditioning is on all observed features of that column. -/
theorem condExp_score :
    m.columnLaw[Prod.fst | MeasurableSpace.comap m.observe inferInstance] =ᵐ[m.columnLaw]
      fun u => m.score (m.observe u) := by
  refine (condExp_ae_eq_integral_condDistrib' m.measurable_observe
    m.score_hasLaw.hasGaussianLaw.integrable).trans ?_
  filter_upwards [ae_of_ae_map m.measurable_observe.aemeasurable m.conditional_law] with u hu
  rw [hu, integral_id_multivariateGaussian]

/-- The vector of noise blocks is an independent family across views, including unequal-sized
blocks. This is stronger than merely asserting that different blocks have zero covariance. -/
theorem independent_view_noise : iIndepFun
    (fun t (u : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d))
      (i : {i // m.view i = t}) => u.2 i) m.columnLaw := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ((t : Fin T) → {i // m.view i = t} → ℝ) :=
    ContinuousLinearMap.pi fun t => ContinuousLinearMap.pi fun i => EuclideanSpace.proj i.val
  apply HasGaussianLaw.iIndepFun_of_covariance_eval (m.noise_hasLaw.hasGaussianLaw.map_fun L)
  intro t s h i j
  have hij : i.val ≠ j.val := fun e =>
    h (i.property.symm.trans ((congrArg m.view e).trans j.property))
  have he := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d)))
    (posSemidef_diagonal_iff.mpr (fun k => (m.positive k).le)) i.val j.val
  rw [← m.noise_hasLaw.map_eq] at he
  rw [covariance_map_fun (by fun_prop) (by fun_prop) measurable_snd.aemeasurable] at he
  exact he.trans (diagonal_apply_ne _ hij)

/-- For a stacked data matrix `X` with `n` columns, the fitted score matrix is
`M = AX`, where `A = WᵀΣ⁻¹` and `Σ = WWᵀ + diag(ψ)`. Fitted parameter values may be
substituted here; the multiplication does not estimate them. -/
def fittedScores {n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin q) (Fin n) ℝ :=
  (m.Wᵀ * m.covariance⁻¹) * X

/-- Column `j` of the fitted matrix `M = AX` is `A X[:,j]`, the score of
column `j` using all its features. Here `A = Wᵀ(WWᵀ + diag(ψ))⁻¹` uses the same model
parameters for each observation. -/
theorem fittedScores_col {n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    WithLp.toLp 2 ((m.fittedScores X).col j) = m.score (WithLp.toLp 2 (X.col j)) := rfl

/-- The final clustering step acts on plug-in scores, with `q + 1` centers. From any initial
labels and centers there is a Lloyd run on those scores with non-increasing squared-distance
cost. The objective is not the Gaussian likelihood, and labels need not be unique. -/
theorem exists_clustering {n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (a₀ : Fin n → Fin (q + 1)) (c₀ : Fin (q + 1) → EuclideanSpace ℝ (Fin q)) :
    let z := fun j => WithLp.toLp 2 ((m.fittedScores X).col j)
    ∃ a c, a 0 = a₀ ∧ c 0 = c₀ ∧ KMeans.IsRun z a c ∧
      Antitone (fun t => KMeans.cost z (a t) (c t)) := by
  intro z
  obtain ⟨a, c, ha, hc, h⟩ := KMeans.exists_run z (Nat.zero_lt_succ q) a₀ c₀
  exact ⟨a, c, ha, hc, h, h.antitone⟩

/-- Penalized complete-data log likelihood, up to constants independent of
the parameters. For `n` columns, residuals `E = X − WZ`, positive variances `ψᵢ`, and `λ ≥ 0`,
its value is

`−½ [n ∑ᵢ log ψᵢ + ∑ⱼ (∑ᵢ Eᵢⱼ²/ψᵢ + ∑ₖ Zₖⱼ²)] − λ ∑ᵢₖ |Wᵢₖ|`.

The penalty is subtracted once for the whole array. Setting `λ = 0` removes it.

Source: R. Shen, A. B. Olshen and M. Ladanyi, Bioinformatics 25 (2009), §§2.3–2.4,
equations (9)–(11), <https://doi.org/10.1093/bioinformatics/btp543>. -/
def completeCriterion {n : ℕ} (lam : NNReal) (X : Matrix (Fin d) (Fin n) ℝ)
    (Z : Matrix (Fin q) (Fin n) ℝ) : ℝ :=
  let E := X - m.W * Z
  (-1 / 2 : ℝ) * ((n : ℝ) * (∑ i, Real.log (m.ψ i)) +
    (∑ j, ((∑ i, (E i j) ^ 2 / m.ψ i) + ∑ k, (Z k j) ^ 2))) -
    (lam : ℝ) * (∑ i, ∑ k, abs (m.W i k))

/-- For every feature vector `v`, `score(Σv) = Wᵀv`: in the score map
`x ↦ WᵀΣ⁻¹x`, the inverse cancels `Σ = WWᵀ + diag(ψ)` since `ψᵢ > 0`. The loading matrix
need not have full rank. -/
theorem score_covariance_mulVec (v : Fin d → ℝ) :
    m.score (WithLp.toLp 2 (m.covariance *ᵥ v)) = WithLp.toLp 2 (m.Wᵀ *ᵥ v) := by
  change WithLp.toLp 2 ((m.Wᵀ * m.covariance⁻¹) *ᵥ (m.covariance *ᵥ v)) = _
  rw [mulVec_mulVec, Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp m.covariance_posDef.isUnit), Matrix.mul_one]

/-- The second conditional moment of one score vector, entry by entry (equation 12):
conditional covariance plus the outer product of its conditional mean. -/
theorem conditional_second_moment (k l : Fin q) : ∀ᵐ x ∂m.columnLaw.map m.observe,
    (∫ z, z k * z l ∂condDistrib Prod.fst m.observe m.columnLaw x) =
      ((1 : Matrix (Fin q) (Fin q) ℝ) - m.Wᵀ * m.covariance⁻¹ * m.W) k l +
        m.score x k * m.score x l := by
  have hS : (1 - m.Wᵀ * m.covariance⁻¹ * m.W).PosSemidef := by
    simpa only [covariance, Matrix.one_mul, Matrix.mul_one] using
      MetaMathlibExt.posSemidef_sub_mul_inv_mul (S := 1) PosSemidef.one
        (posDef_diagonal_iff.mpr m.positive) m.W
  filter_upwards [m.conditional_law] with x hx
  rw [hx]
  let G := multivariateGaussian (m.score x) (1 - m.Wᵀ * m.covariance⁻¹ * m.W)
  have he (a : Fin q) := measurePreserving_eval_multivariateGaussian (μ := m.score x) hS (i := a)
  have hμ (a : Fin q) : (∫ z, z a ∂G) = m.score x a := by
    exact (he a).hasLaw.integral_eq.trans (by simp)
  have hc := covariance_eval_multivariateGaussian (μ := m.score x) hS k l
  rw [covariance_eq_sub ((he k).hasLaw.hasGaussianLaw.memLp_two)
    ((he l).hasLaw.hasGaussianLaw.memLp_two)] at hc
  change (∫ z, z k * z l ∂G) - (∫ z, z k ∂G) * (∫ z, z l ∂G) = _ at hc
  rw [hμ, hμ] at hc
  exact sub_eq_iff_eq_add.mp hc

private theorem setIntegral_column {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {n : ℕ} (j : Fin (n + 1))
    (g : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d) → F)
    (hg : Integrable g m.columnLaw) {B : Set (Fin (n + 1) → EuclideanSpace ℝ (Fin d))}
    (hB : MeasurableSet B) :
    ∫ u in (fun u i => m.observe (u i)) ⁻¹' B, g (u j) ∂m.sampleLaw (n + 1) =
      ∫ r, ∫ v in m.observe ⁻¹' ((fun x => j.insertNth x (fun i => m.observe (r i))) ⁻¹' B),
        g v ∂m.columnLaw ∂m.sampleLaw n := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) =>
    EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)) j
  let eX := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => EuclideanSpace ℝ (Fin d)) j
  let U := EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)
  let A := fun (u : Fin (n + 1) → U) i => m.observe (u i)
  have hA : Measurable A := Measurable.of_eval fun i =>
    m.measurable_observe.comp (measurable_pi_apply i)
  let S := fun (r : Fin n → U) => (fun x => eX.symm (x, fun i => m.observe (r i))) ⁻¹' B
  have hS r : MeasurableSet (S r) := hB.preimage (eX.symm.measurable.comp
    (measurable_id.prodMk measurable_const))
  let f := fun (p : U × (Fin n → U)) => (m.observe ⁻¹' S p.2).indicator g p.1
  have he : MeasurePreserving e (m.sampleLaw (n + 1)) (m.columnLaw.prod (m.sampleLaw n)) :=
    measurePreserving_piFinSuccAbove _ j
  have hcomp : f ∘ e = (A ⁻¹' B).indicator (fun u => g (u j)) := by
    funext u
    have hs : (e u).1 ∈ m.observe ⁻¹' S (e u).2 ↔ u ∈ A ⁻¹' B := by
      change eX.symm (eX (A u)) ∈ B ↔ A u ∈ B
      rw [eX.symm_apply_apply]
    by_cases h : u ∈ A ⁻¹' B
    · exact (Set.indicator_of_mem (hs.mpr h) g).trans
        (Set.indicator_of_mem h (fun w => g (w j))).symm
    · exact (Set.indicator_of_notMem (hs.not.mpr h) g).trans (Set.indicator_of_notMem h _).symm
  have hint : Integrable f (m.columnLaw.prod (m.sampleLaw n)) := by
    apply (he.integrable_comp_emb e.measurableEmbedding).mp
    rw [hcomp]
    exact ((measurePreserving_eval (fun _ : Fin (n + 1) => m.columnLaw) j
      ).integrable_comp_of_integrable hg).indicator (hA hB)
  change ∫ u in A ⁻¹' B, g (u j) ∂_ = _
  rw [← integral_indicator (hA hB), ← hcomp]
  simp only [Function.comp_apply]
  rw [he.integral_comp' f, integral_prod_symm f hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun r =>
    integral_indicator (m.measurable_observe (hS r)))

private theorem condExp_column_given_array {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (f : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d) → F)
    (g : EuclideanSpace ℝ (Fin d) → F) (hf : Integrable f m.columnLaw) (hgm : Measurable g)
    (hfg : m.columnLaw[f | MeasurableSpace.comap m.observe inferInstance] =ᵐ[m.columnLaw]
      fun u => g (m.observe u)) {n : ℕ} (j : Fin n) :
    let A := fun (u : Fin n → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)) i =>
      m.observe (u i)
    (m.sampleLaw n)[fun u => f (u j) | MeasurableSpace.comap A inferInstance] =ᵐ[m.sampleLaw n]
      fun u => g (A u j) := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    intro A
    have hA : Measurable A := Measurable.of_eval fun i =>
      m.measurable_observe.comp (measurable_pi_apply i)
    have hg : Integrable (fun u => g (m.observe u)) m.columnLaw := integrable_condExp.congr hfg
    have he := measurePreserving_eval (fun _ : Fin (n + 1) => m.columnLaw) j
    refine (ae_eq_condExp_of_forall_setIntegral_eq hA.comap_le (he.integrable_comp_of_integrable hf)
      (fun _ _ _ => (he.integrable_comp_of_integrable hg).integrableOn) ?_ ?_).symm
    · intro s hs _
      obtain ⟨B, hB, rfl⟩ := hs
      apply (m.setIntegral_column j _ hg hB).trans
      apply Eq.trans _ (m.setIntegral_column j _ hf hB).symm
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro r
      let eX := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => EuclideanSpace ℝ (Fin d)) j
      let S := (fun x => eX.symm (x, fun i => m.observe (r i))) ⁻¹' B
      have hS : MeasurableSet S := hB.preimage (eX.symm.measurable.comp
        (measurable_id.prodMk measurable_const))
      have hs' : MeasurableSet[MeasurableSpace.comap m.observe inferInstance] (m.observe ⁻¹' S) :=
        ⟨S, hS, rfl⟩
      exact (setIntegral_congr_ae (m.measurable_observe hS)
        (hfg.symm.mono fun _ h _ => h)).trans
        (setIntegral_condExp m.measurable_observe.comap_le hf hs')
    · have hA' : Measurable[MeasurableSpace.comap A inferInstance] A :=
        Measurable.of_comap_le le_rfl
      exact (hgm.comp ((measurable_pi_apply j).comp hA')).stronglyMeasurable.aestronglyMeasurable

/-- Conditioning on the **whole matched array**, not just column `j`, gives the shared score
of that column. The other observations disappear by the product law, even though views of
a single observation need not be independent. Together with `fittedScores_col` this is the
matrix formula `Wᵀ (WWᵀ + Ψ)⁻¹ X` at fixed parameters. -/
theorem condExp_given_array {n : ℕ} (j : Fin n) :
    let A := fun (u : Fin n → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)) i =>
      m.observe (u i)
    (m.sampleLaw n)[fun u => (u j).1 | MeasurableSpace.comap A inferInstance] =ᵐ[m.sampleLaw n]
      fun u => m.score (A u j) :=
  m.condExp_column_given_array Prod.fst m.score m.score_hasLaw.hasGaussianLaw.integrable
    (MetaMathlibExt.continuous_toEuclideanLin _).measurable m.condExp_score j

/-- The EM auxiliary criterion for a proposed parameter, averaged over the *current* posterior
of the missing scores. The likelihood sums over columns; the entrywise loading penalty is
subtracted once for the whole fit (equations 10–12). No labels enter either term. -/
def emObjective {n : ℕ} (candidate : Model T d q) (lam : NNReal)
    (X : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  (∑ j, ∫ z, candidate.completeCriterion 0 (Matrix.of fun i (_ : Fin 1) => X i j)
      (Matrix.of fun k (_ : Fin 1) => z k) ∂multivariateGaussian
        (m.score (WithLp.toLp 2 (X.col j))) (1 - m.Wᵀ * m.covariance⁻¹ * m.W)) -
    (lam : ℝ) * ∑ i, ∑ k, abs (candidate.W i k)

/-- Specification of an exact constrained M-step for the fixed view layout: compare the expected
penalized complete-data criterion over positive diagonal variances and unit loading columns.
It is a relation, not a choice or a uniqueness assumption. -/
def IsMStep {n : ℕ} (lam : NNReal) (X : Matrix (Fin d) (Fin n) ℝ) (next : Model T d q) : Prop :=
  IsMaxOn (fun p => m.emObjective p lam X)
    {p | p.view = m.view ∧ ∀ k, ‖WithLp.toLp 2 (p.W.col k)‖ = 1} next ∧
    next.view = m.view ∧ ∀ k, ‖WithLp.toLp 2 (next.W.col k)‖ = 1

/-- The expected latent scatter for `n` matched columns is `S = nV + MMᵀ`,
where `Σ = WWᵀ + diag(ψ)`, `A = WᵀΣ⁻¹`, `V = I − AW`, and `M = AX`. A single column
with posterior mean `mⱼ` contributes `V + mⱼ mⱼᵀ`. The sum is not divided by `n`. -/
def scoreScatter {n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  (n : ℝ) • (1 - m.Wᵀ * m.covariance⁻¹ * m.W) + m.fittedScores X * (m.fittedScores X)ᵀ

/-- Each scatter entry sums the per-column covariance-plus-mean-product expression. -/
theorem scoreScatter_apply {n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (k l : Fin q) :
    m.scoreScatter X k l = ∑ j : Fin n,
      (((1 : Matrix (Fin q) (Fin q) ℝ) - m.Wᵀ * m.covariance⁻¹ * m.W) k l +
        m.fittedScores X k j * m.fittedScores X l j) := by
  simp [scoreScatter, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply,
    Finset.sum_add_distrib, mul_sub]

/-- Under independent Gaussian column draws, conditioning on the
**entire** observed array `X` gives `E[ZZᵀ | X] = nV + MMᵀ` entrywise almost surely. Here
`Σ = WWᵀ + diag(ψ)`, `A = WᵀΣ⁻¹`, `V = I − AW`, and `M = AX`, with fixed parameters and
positive noise variances. The posterior covariance occurs once per column, including zero
times for an empty array. -/
theorem condExp_scatter_given_array {n : ℕ} (k l : Fin q) :
    let A := fun (u : Fin n → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)) i =>
      m.observe (u i)
    (m.sampleLaw n)[fun u => ∑ j, (u j).1 k * (u j).1 l | MeasurableSpace.comap A inferInstance]
      =ᵐ[m.sampleLaw n] fun u => m.scoreScatter (Matrix.of fun i j => A u j i) k l := by
  intro A
  let f := fun (u : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)) => u.1 k * u.1 l
  let g := fun x => ((1 : Matrix (Fin q) (Fin q) ℝ) - m.Wᵀ * m.covariance⁻¹ * m.W) k l +
    m.score x k * m.score x l
  have hcoord (a : Fin q) := m.score_hasLaw.hasGaussianLaw.map_fun (EuclideanSpace.proj a)
  have hf : Integrable f m.columnLaw := (hcoord k).memLp_two.integrable_mul (hcoord l).memLp_two
  have hscore : Measurable m.score := (MetaMathlibExt.continuous_toEuclideanLin _).measurable
  have hgm : Measurable g := by dsimp [g]; fun_prop
  have hs : m.columnLaw[f | MeasurableSpace.comap m.observe inferInstance] =ᵐ[m.columnLaw]
      fun u => g (m.observe u) :=
    (condExp_ae_eq_integral_condDistrib m.measurable_observe measurable_fst.aemeasurable
      (f := fun z : EuclideanSpace ℝ (Fin q) => z k * z l) (by fun_prop) hf).trans
      (ae_of_ae_map m.measurable_observe.aemeasurable (m.conditional_second_moment k l))
  let F := fun (j : Fin n) (u : Fin n → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)) =>
    f (u j)
  have hF (j : Fin n) : Integrable (F j) (m.sampleLaw n) :=
    (measurePreserving_eval (fun _ : Fin n => m.columnLaw) j).integrable_comp_of_integrable hf
  have hadd := condExp_finsetSum (s := Finset.univ) (fun j _ => hF j)
    (MeasurableSpace.comap A inferInstance)
  have hje := ae_all_iff.mpr fun j : Fin n => m.condExp_column_given_array f g hf hgm hs j
  have hsum : (fun u => ∑ j, (u j).1 k * (u j).1 l) = ∑ j, F j := by
    funext u; simp [F, f]
  rw [hsum]
  refine hadd.trans ?_
  filter_upwards [hje] with u hu
  rw [m.scoreScatter_apply]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hu j

/-- One sparse update for stacked data `X`, current loadings `W`, positive variances
`ψᵢ`, and threshold `λ ≥ 0`. Form `A = Wᵀ(WWᵀ + diag(ψ))⁻¹`, `M = AX`, and
`S = n(I − AW) + MMᵀ`. The new variances are the diagonal entries of `(XXᵀ − WMXᵀ)/n`,
using the **current** `W`. Soft-threshold each entry `b` of `B = XMᵀS⁻¹` to
`sign(b) max(|b| − λ, 0)`, then normalize each resulting column to unit Euclidean norm.

Return `none` for empty data, singular `S`, a nonpositive updated variance, or a zero
thresholded column. The proposed update is not asserted to maximize the EM objective.

Source: R. Shen, A. B. Olshen and M. Ladanyi, Bioinformatics 25 (2009), §2.4,
equations (13)–(14), <https://doi.org/10.1093/bioinformatics/btp543>. -/
def sparseStep {n : ℕ} (lam : NNReal) (X : Matrix (Fin d) (Fin n) ℝ) : Option (Model T d q) := by
  classical
  let Z := m.fittedScores X
  let S := m.scoreScatter X
  let ψ' := fun i => ((X * Xᵀ - (m.W * Z) * Xᵀ) i i) / n
  let B := (X * Zᵀ) * S⁻¹
  let u := fun k => SoftThresholdBlock.residual (WithLp.toLp 2 (B.col k)) lam
  exact if h : 0 < n ∧ IsUnit S.det ∧ (∀ i, 0 < ψ' i) ∧ (∀ k, u k ≠ 0) then
    some ⟨m.view, Matrix.of fun i k => NormedSpace.normalize (u k) i, ψ', h.2.2.1⟩
  else none

/-- Every returned sparse update keeps the view layout and has unit loading columns. -/
theorem sparseStep_normalized {n : ℕ} {lam : NNReal} {X : Matrix (Fin d) (Fin n) ℝ}
    {next : Model T d q} (h : m.sparseStep lam X = some next) :
    next.view = m.view ∧ ∀ k, ‖WithLp.toLp 2 (next.W.col k)‖ = 1 := by
  classical
  dsimp only [sparseStep] at h
  split at h
  · rename_i ok
    cases h
    exact ⟨rfl, fun k => NormedSpace.norm_normalize_eq_one_iff.mpr (ok.2.2.2 k)⟩
  · contradiction

end Model

end Cslib.MachineLearning.LatentVariable.SharedGaussianScores
