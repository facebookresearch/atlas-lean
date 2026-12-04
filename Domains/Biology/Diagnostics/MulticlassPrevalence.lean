/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.Variance

/-!
# Multiclass prevalence estimation and optimal diagnostic classification

A measurement has a density with respect to a common reference measure. Its class is unobserved.
Prevalence estimation uses a measurable bin label, whereas classification uses the largest
prior-weighted density. These two partitions need not agree. The real-valued inverse estimate
is not projected onto the simplex. The source uses a continuous measurement region with Lebesgue
reference measure; Appendix A assumes bounded densities and zero singleton mass. Neither condition
is needed here: normalized integrable densities suffice, including on spaces with atoms.
Labels are zero-based: where the paper has `N ≥ 2` classes, take `N = n + 1` here. The reference
class `Fin.last n` has index `n` and corresponds to the paper's one-based label `N`.

Source: R. A. Luke, A. J. Kearsley and P. N. Patrone, *Optimal classification and generalized
prevalence estimates for diagnostic settings with more than two classes*, §3.1–3.2, equations
(1)–(14), and Appendix A, <https://arxiv.org/abs/2210.02366>.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Matrix

namespace Domains.Biology.Diagnostics.MulticlassPrevalence

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- Normalized class-conditional densities for `n + 1` labels relative to `μ`. -/
structure ClassDensities (μ : Measure X) (n : ℕ) where
  density : Fin (n + 1) → X → ℝ
  measurable : ∀ k, Measurable (density k)
  nonneg : ∀ k x, 0 ≤ density k x
  integrable : ∀ k, Integrable (density k) μ
  integral_eq_one : ∀ k, ∫ x, density k x ∂μ = 1

variable (P : ClassDensities μ n) (q : Convexity.StdSimplex ℝ (Fin (n + 1)))

/-- Marginal density of an unlabeled measurement, equation (2). -/
def mixture (x : X) : ℝ := ∑ k, q.weights k * P.density k x

/-- The distribution from which an unlabeled measurement is drawn. -/
def observationLaw : Measure X := μ.withDensity fun x ↦ ENNReal.ofReal (mixture P q x)

private lemma mixture_integrable : Integrable (mixture P q) μ :=
  integrable_finsetSum _ fun k _ ↦ (P.integrable k).const_mul _

private lemma mixture_nonneg (x : X) : 0 ≤ mixture P q x :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (q.nonneg k) (P.nonneg k x)

/-- Integrating the mixture over a bin gives its class probabilities weighted by prevalence. -/
theorem integral_mixture (s : Set X) :
    ∫ x in s, mixture P q x ∂μ = ∑ k, q.weights k * ∫ x in s, P.density k x ∂μ := by
  unfold mixture
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · exact fun k _ ↦ (P.integrable k).integrableOn.const_mul _

private lemma law_apply {s : Set X} (hs : MeasurableSet s) :
    observationLaw P q s = ENNReal.ofReal (∫ x in s, mixture P q x ∂μ) := by
  rw [observationLaw, withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal]
  · exact (mixture_integrable P q).integrableOn
  · exact ae_of_all _ (mixture_nonneg P q)

instance : IsProbabilityMeasure (observationLaw P q) where
  measure_univ := by
    rw [law_apply P q MeasurableSet.univ, integral_mixture]
    simp [P.integral_eq_one]

/-- The real probability of a measurable event is the integral of the measurement density. -/
theorem observationLaw_real {s : Set X} (hs : MeasurableSet s) :
    (observationLaw P q).real s = ∫ x in s, mixture P q x ∂μ := by
  rw [measureReal_def, law_apply P q hs,
    ENNReal.toReal_ofReal (integral_nonneg (mixture_nonneg P q))]

variable (b : X → Fin (n + 1))

/-- Entry `(j,k)` integrates class density `k` on bin `j`. A partition is represented by its
bin label `b`; a partition into nonempty bins corresponds to a surjective label. -/
def binMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun j k ↦ ∫ x in {x | b x = j}, P.density k x ∂μ

/-- Reference column subtracted when eliminating the last prevalence. -/
def offset (j : Fin n) : ℝ := binMatrix P b j.castSucc (Fin.last n)

/-- The reduced square design matrix, with the last class as reference. -/
def contrast : Matrix (Fin n) (Fin n) ℝ :=
  fun j k ↦ binMatrix P b j.castSucc k.castSucc - offset P b j

/-- Invert the reduced system, then take one minus the sum for its final coordinate. No clipping
is applied. Statistical interpretations below require a nonsingular contrast. -/
def recover (m : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  let v := (contrast P b)⁻¹ *ᵥ (m - offset P b)
  Fin.snoc v (1 - ∑ i, v i)

private lemma affine_system :
    (fun j : Fin n ↦ ∫ x in {x | b x = j.castSucc}, mixture P q x ∂μ) - offset P b =
      contrast P b *ᵥ (fun k ↦ q.weights k.castSucc) := by
  funext j
  simp only [Pi.sub_apply, integral_mixture, Matrix.mulVec, dotProduct, contrast, sub_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Fin.sum_univ_castSucc]
  have ht := q.total_of_fintype
  rw [Fin.sum_univ_castSucc] at ht
  simp only [offset, binMatrix]
  simp_rw [mul_comm (q.weights (Fin.castSucc _))]
  linear_combination (∫ x in {x | b x = j.castSucc}, P.density (Fin.last n) x ∂μ) * ht

/-- If the bin label `b` is measurable and the reduced contrast `contrast P b` has nonzero
determinant, the actual mixture probabilities of the retained bins (every bin but the last)
recover every prevalence, including the omitted one. -/
theorem recover_binProbabilities (hb : Measurable b) (hdet : (contrast P b).det ≠ 0) :
    recover P b (fun j ↦ (observationLaw P q).real {x | b x = j.castSucc}) = q.weights := by
  simp_rw [observationLaw_real P q (measurableSet_eq_fun hb measurable_const)]
  simp only [recover, affine_system, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  funext i
  cases i using Fin.lastCases with
  | last =>
    have ht := q.total_of_fintype
    rw [Fin.sum_univ_castSucc] at ht
    simpa only [Fin.snoc_last] using (show 1 - ∑ j : Fin n, q.weights j.castSucc = _ by linarith)
  | cast i => simp

/-- The number of the `S` observations in each retained bin, divided by `S`, equation (8). For
`S > 0` this is the fraction of the observations in that bin; for `S = 0` it is `0`. -/
def frequencies {S : ℕ} (sample : Fin S → X) (j : Fin n) : ℝ :=
  (S : ℝ)⁻¹ * ∑ t, {x | b x = j.castSucc}.indicator (fun _ ↦ (1 : ℝ)) (sample t)

/-- Raw prevalence estimate: replace the bin probabilities by sample frequencies in the inverse. -/
def estimate {S : ℕ} (sample : Fin S → X) : Fin (n + 1) → ℝ :=
  recover P b (frequencies b sample)

private def coefficient (k : Fin (n + 1)) (j : Fin n) : ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ (contrast P b)⁻¹ i j) (-∑ i, (contrast P b)⁻¹ i j) k

private lemma recover_affine (m : Fin n → ℝ) (k : Fin (n + 1)) :
    recover P b m k = recover P b 0 k + ∑ j, coefficient P b k j * m j := by
  cases k using Fin.lastCases with
  | cast i =>
    simp only [recover, coefficient, Fin.snoc_castSucc, Matrix.mulVec, dotProduct,
      Pi.sub_apply, Pi.zero_apply, zero_sub, Pi.neg_apply, mul_sub, mul_neg,
      Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    ring
  | last =>
    simp only [recover, coefficient, Fin.snoc_last, Matrix.mulVec, dotProduct, Pi.sub_apply,
      Pi.zero_apply, zero_sub, mul_sub, mul_neg, neg_mul, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun j i ↦ (contrast P b)⁻¹ i j * m j)]
    ring

private def score (k : Fin (n + 1)) (x : X) : ℝ := recover P b 0 k +
  ∑ j, coefficient P b k j * {y | b y = j.castSucc}.indicator (fun _ ↦ (1 : ℝ)) x

private lemma estimate_average {S : ℕ} (hS : S ≠ 0) (sample : Fin S → X) (k : Fin (n + 1)) :
    estimate P b sample k = (S : ℝ)⁻¹ * ∑ t, score P b k (sample t) := by
  rw [estimate, recover_affine]
  simp only [score, frequencies, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_add]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hS), one_mul]
  congr 1
  simp_rw [mul_left_comm (coefficient P b k _) (S : ℝ)⁻¹, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma score_memLp (hb : Measurable b) (k : Fin (n + 1)) :
    MemLp (score P b k) 2 (observationLaw P q) := by
  apply (memLp_const _).add
  apply memLp_finsetSum
  intro j _
  exact ((memLp_const (1 : ℝ)).indicator
    (measurableSet_eq_fun hb measurable_const).nullMeasurableSet).const_mul _

private lemma score_mean (hb : Measurable b) (hdet : (contrast P b).det ≠ 0)
    (k : Fin (n + 1)) : ∫ x, score P b k x ∂observationLaw P q = q.weights k := by
  have hi (j : Fin n) : Integrable
      (fun x ↦ coefficient P b k j * {y | b y = j.castSucc}.indicator (fun _ ↦ (1 : ℝ)) x)
      (observationLaw P q) := ((integrable_const _).indicator
        (measurableSet_eq_fun hb measurable_const)).const_mul _
  unfold score
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ ↦ hi j),
    integral_const, integral_finsetSum _ (fun j _ ↦ hi j)]
  have hunit : (observationLaw P q).real univ = 1 := by simp [measureReal_def]
  simp only [hunit, one_mul, integral_const_mul,
    integral_indicator_const _ (measurableSet_eq_fun hb measurable_const), smul_eq_mul, mul_one]
  rw [← recover_affine]
  exact congrFun (recover_binProbabilities P q b hb hdet) k

/-- If the bin label `b` is measurable and `contrast P b` has nonzero determinant, then for every
positive sample size `S`, with `S` independent observations each drawn from the mixture (the
`S`-fold product of the observation law), the raw estimator is unbiased in every coordinate,
including the last. Independence is across observations, not across bin counts. -/
theorem estimate_unbiased (hb : Measurable b) (hdet : (contrast P b).det ≠ 0)
    {S : ℕ} (hS : S ≠ 0) (k : Fin (n + 1)) :
    ∫ s : Fin S → X, estimate P b s k ∂Measure.pi (fun _ ↦ observationLaw P q) = q.weights k := by
  have h := score_memLp P q b hb k
  simp_rw [estimate_average P b hS]
  rw [integral_const_mul, integral_finsetSum _ (fun _ _ ↦
    integrable_comp_eval (h.integrable (by norm_num)))]
  simp only [integral_comp_eval (μ := fun _ : Fin S ↦ observationLaw P q) h.aestronglyMeasurable,
    score_mean P q b hb hdet,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hS), one_mul]

private lemma estimate_mse (hb : Measurable b) (hdet : (contrast P b).det ≠ 0)
    {S : ℕ} (hS : S ≠ 0) (k : Fin (n + 1)) :
    ∫ s : Fin S → X, (estimate P b s k - q.weights k) ^ 2 ∂Measure.pi (fun _ ↦ observationLaw P q) =
      variance (score P b k) (observationLaw P q) / S := by
  let ν := observationLaw P q
  let Y : (Fin S → X) → ℝ := ∑ t : Fin S, fun s ↦ score P b k (s t)
  have h := score_memLp P q b hb k
  have hY : Integrable Y (Measure.pi (fun _ ↦ ν)) :=
    integrable_finsetSum' _ fun _ _ ↦ integrable_comp_eval (h.integrable (by norm_num))
  have he : (fun s : Fin S → X ↦ estimate P b s k) = fun s ↦ (S : ℝ)⁻¹ * Y s := by
    funext s
    simpa [Y] using estimate_average P b hS s k
  have hm : AEMeasurable (fun s : Fin S → X ↦ estimate P b s k) (Measure.pi (fun _ ↦ ν)) :=
    he ▸ (hY.const_mul _).aemeasurable
  calc
    _ = variance (fun s : Fin S → X ↦ estimate P b s k) (Measure.pi (fun _ ↦ ν)) := by
      rw [variance_eq_integral hm, estimate_unbiased P q b hb hdet hS k]
    _ = _ := by
      rw [he, variance_const_mul, show variance Y _ = _ from variance_sum_pi (fun _ ↦ h)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.mpr hS]

/-- If the bin label `b` is measurable and `contrast P b` has nonzero determinant, then for each of
the original classes, the mean squared error of the raw estimator from `S` independent
observations each drawn from the mixture (the `S`-fold product of the observation law) tends to
zero as the sample size `S` tends to infinity. -/
theorem estimate_tendsto_meanSquare (hb : Measurable b) (hdet : (contrast P b).det ≠ 0)
    (k : Fin (n + 1)) : Tendsto (fun S : ℕ ↦
      ∫ s : Fin S → X, (estimate P b s k - q.weights k) ^ 2
        ∂Measure.pi (fun _ ↦ observationLaw P q))
      atTop (𝓝 0) := by
  apply (tendsto_const_div_atTop_nhds_zero_nat (variance (score P b k) (observationLaw P q))).congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with S hS
  exact (estimate_mse P q b hb hdet hS k).symm

/-- If the bin label `b` is measurable and `contrast P b` has nonzero determinant, the expected
sum of squared coordinate errors of the raw estimator from `S` independent observations each drawn
from the mixture (the `S`-fold product of the observation law) tends to zero as the sample size `S`
tends to infinity. The coordinate errors need not be independent. -/
theorem estimate_tendsto_totalMeanSquare (hb : Measurable b) (hdet : (contrast P b).det ≠ 0) :
    Tendsto (fun S : ℕ ↦ ∫ s : Fin S → X, ∑ k, (estimate P b s k - q.weights k) ^ 2
      ∂Measure.pi (fun _ ↦ observationLaw P q)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ (fun k _ ↦ estimate_tendsto_meanSquare P q b hb hdet k)
  simp only [Finset.sum_const_zero] at h
  apply h.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with S hS
  symm
  apply integral_finsetSum
  intro k _
  have hr : MemLp (fun s : Fin S → X ↦ estimate P b s k) 2
      (Measure.pi (fun _ ↦ observationLaw P q)) := by
    simp_rw [estimate_average P b hS]
    apply MemLp.const_mul
    exact memLp_finsetSum _ fun t _ ↦ (score_memLp P q b hb k).comp_measurePreserving
      (measurePreserving_eval _ t)
  exact (hr.sub (memLp_const _)).integrable_sq

private def maximal (x : X) (j : Fin (n + 1)) : Prop :=
  ∀ i, q.weights i * P.density i x ≤ q.weights j * P.density j x

/-- The least index maximizing the prior-weighted class density, also on positive-mass ties. -/
def classify (x : X) : Fin (n + 1) := by
  classical
  exact Fin.find (fun j ↦ ∀ i, q.weights i * P.density i x ≤ q.weights j * P.density j x)
    (Finite.exists_max (fun j ↦ q.weights j * P.density j x))

/-- The chosen label maximizes the score; no strictly earlier label is also a maximizer. -/
theorem classify_eq_iff (x : X) (j : Fin (n + 1)) : classify P q x = j ↔
    (∀ i, q.weights i * P.density i x ≤ q.weights j * P.density j x) ∧
    ∀ i < j, ¬ ∀ l, q.weights l * P.density l x ≤ q.weights i * P.density i x := by
  classical
  exact Fin.find_eq_iff _

/-- The finite comparisons defining the classifier have measurable decision domains. -/
theorem measurable_classify : Measurable (classify P q) := by
  apply measurable_to_countable'
  intro j
  change MeasurableSet {x | classify P q x = j}
  simp_rw [classify_eq_iff]
  apply Measurable.setOf
  have hm (j : Fin (n + 1)) : Measurable (fun x ↦ maximal P q x j) :=
    Measurable.forall fun i ↦ measurableSet_setOfPred.mp (measurableSet_le
      (measurable_const.mul (P.measurable i)) (measurable_const.mul (P.measurable j)))
  exact (hm j).and (Measurable.forall fun i ↦ measurable_const.imp (hm i).not)

/-- Prevalence-weighted false-class loss: integrate each class density outside its own domain. -/
def loss (D : Fin (n + 1) → Set X) : ℝ :=
  ∑ j, q.weights j * ∫ x in (D j)ᶜ, P.density j x ∂μ

private def correct (D : Fin (n + 1) → Set X) (x : X) : ℝ :=
  ∑ j, (D j).indicator (fun y ↦ q.weights j * P.density j y) x

private lemma correct_integrable {D : Fin (n + 1) → Set X} (hD : ∀ j, MeasurableSet (D j)) :
    Integrable (correct P q D) μ := integrable_finsetSum _ fun j _ ↦
  ((P.integrable j).const_mul (q.weights j)).indicator (hD j)

private lemma loss_eq {D : Fin (n + 1) → Set X} (hD : ∀ j, MeasurableSet (D j)) :
    loss P q D = 1 - ∫ x, correct P q D x ∂μ := by
  unfold loss correct
  rw [integral_finsetSum _ (fun j _ ↦ ((P.integrable j).const_mul _).indicator (hD j))]
  simp only [setIntegral_compl (hD _) (P.integrable _), P.integral_eq_one, integral_indicator,
    hD, integral_const_mul, mul_sub, mul_one, Finset.sum_sub_distrib, q.total_of_fintype]

private lemma correct_unique {D : Fin (n + 1) → Set X} {x : X} {i : Fin (n + 1)}
    (hi : x ∈ D i) (hu : ∀ j, x ∈ D j → j = i) : correct P q D x = q.weights i * P.density i x := by
  classical
  unfold correct
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hi _
  · exact fun j _ hji ↦ indicator_of_notMem (fun hj ↦ hji (hu j hj)) _
  · simp

/-- Any measurable assignment maximizing the prior-weighted class density at every measurement is
optimal for the actual integrated loss among competing families of cells such that each cell is
measurable and, under **each class law**, almost every measurement lies in exactly one cell. The
reference measure itself may charge uncovered or overlapping regions of zero class density. -/
theorem loss_minimal_of_maximizes (a : X → Fin (n + 1)) (ha : Measurable a)
    (hmax : ∀ x j, q.weights j * P.density j x ≤ q.weights (a x) * P.density (a x) x)
    (D : Fin (n + 1) → Set X) (hD : ∀ j, MeasurableSet (D j))
    (hpart : ∀ l, ∀ᵐ x ∂μ.withDensity (fun y ↦ ENNReal.ofReal (P.density l y)),
      ∃! j, x ∈ D j) : loss P q (fun j ↦ {x | a x = j}) ≤ loss P q D := by
  have ha' (j) : MeasurableSet {x | a x = j} := measurableSet_eq_fun ha measurable_const
  rw [loss_eq P q ha', loss_eq P q hD]
  apply sub_le_sub_left
  apply integral_mono_ae (correct_integrable P q hD) (correct_integrable P q ha')
  have hall := ae_all_iff.mpr (fun l ↦
    (ae_withDensity_iff (P.measurable l).ennreal_ofReal).mp (hpart l))
  filter_upwards [hall] with x hx
  rw [correct_unique P q (D := fun j ↦ {y | a y = j}) (i := a x) rfl (fun _ hj ↦ hj.symm)]
  by_cases hp : ∃ l, 0 < P.density l x
  · obtain ⟨l, hl⟩ := hp
    obtain ⟨j, hj, hu⟩ := hx l (ENNReal.ofReal_ne_zero_iff.mpr hl)
    rw [correct_unique P q hj hu]
    exact hmax x j
  · have hz (j) : P.density j x = 0 := le_antisymm (not_lt.mp (fun h ↦ hp ⟨j, h⟩)) (P.nonneg j x)
    rw [hz, mul_zero]
    apply Finset.sum_nonpos
    intro j _
    by_cases hj : x ∈ D j <;> simp [hj, hz]

/-- Among competing families of cells such that each cell is measurable and, under each class law,
almost every measurement lies in exactly one cell, the lowest-index maximizer of the
prior-weighted class density minimizes weighted misclassification, including when ties have
positive probability. No bin matrix need be invertible. -/
theorem classify_minimizes_loss (D : Fin (n + 1) → Set X) (hD : ∀ j, MeasurableSet (D j))
    (hpart : ∀ l, ∀ᵐ x ∂μ.withDensity (fun y ↦ ENNReal.ofReal (P.density l y)), ∃! j, x ∈ D j) :
    loss P q (fun j ↦ {x | classify P q x = j}) ≤ loss P q D :=
  loss_minimal_of_maximizes P q _ (measurable_classify P q)
    (fun x ↦ ((classify_eq_iff P q x _).mp rfl).1) D hD hpart

/-- The attained risk is one minus the integrated maximum joint class score. -/
theorem loss_classify : loss P q (fun j ↦ {x | classify P q x = j}) =
    1 - ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ q.weights j * P.density j x) ∂μ := by
  rw [loss_eq P q (fun _ ↦ measurableSet_eq_fun (measurable_classify P q) measurable_const)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [correct_unique P q (D := fun j ↦ {y | classify P q y = j}) (i := classify P q x)
    rfl (fun _ hj ↦ hj.symm)]
  exact le_antisymm
    (Finset.le_sup' (fun j ↦ q.weights j * P.density j x) (Finset.mem_univ (classify P q x)))
    (Finset.sup'_le _ _ (fun j _ ↦ ((classify_eq_iff P q x _).mp rfl).1 j))

private lemma class_integral_congr (j : Fin (n + 1)) {s t : Set X} (hs : MeasurableSet s)
    (ht : MeasurableSet t)
    (hst : s =ᵐ[μ.withDensity (fun x ↦ ENNReal.ofReal (P.density j x))] t) :
    ∫ x in s, P.density j x ∂μ = ∫ x in t, P.density j x ∂μ := by
  have h {u : Set X} (hu : MeasurableSet u) :
      (μ.withDensity fun x ↦ ENNReal.ofReal (P.density j x)).real u =
        ∫ x in u, P.density j x ∂μ := by
    rw [withDensity_real_apply _ hu, ← ofReal_integral_eq_lintegral_ofReal
      (P.integrable j).integrableOn (ae_of_all _ (P.nonneg j)),
      ENNReal.toReal_ofReal (integral_nonneg (P.nonneg j))]
  rw [← h hs, ← h ht, measureReal_def, measureReal_def, measure_congr hst]

/-- If maximal ties are null under each class law, strict-winner domains attain the same loss as
the lowest-index maximizer `classify`. The strict cells leave out every measurement at which
several labels attain the maximum. -/
theorem loss_strict_of_unique_ae
    (hu : ∀ l, ∀ᵐ x ∂μ.withDensity (fun y ↦ ENNReal.ofReal (P.density l y)),
      ∃! j, ∀ i, q.weights i * P.density i x ≤ q.weights j * P.density j x) :
    loss P q (fun j ↦ {x | ∀ i ≠ j, q.weights i * P.density i x < q.weights j * P.density j x}) =
    loss P q (fun j ↦ {x | classify P q x = j}) := by
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply class_integral_congr
  · apply MeasurableSet.compl
    exact (Measurable.forall fun i ↦ measurable_const.imp (measurableSet_setOfPred.mp
      (measurableSet_lt (measurable_const.mul (P.measurable i))
        (measurable_const.mul (P.measurable j))))).setOf
  · exact (measurableSet_eq_fun (measurable_classify P q) measurable_const).compl
  filter_upwards [hu j] with x hx
  apply not_congr
  have hc := ((classify_eq_iff P q x _).mp rfl).1
  constructor
  · intro h
    by_contra hne
    exact (not_lt_of_ge (hc j)) (h _ hne)
  · intro he i hne
    change classify P q x = j at he
    obtain ⟨k, _, hk⟩ := hx
    rw [he] at hc
    apply lt_of_le_of_ne (hc i)
    intro heq
    exact hne ((hk i (fun l ↦ heq ▸ hc l)).trans (hk j hc).symm)

/-- Multiclass prevalence estimation and optimal diagnostic classification. For every measurable
bin label whose reduced contrast has nonzero determinant, the inverse recovers the prior from the
actual mixture probabilities of the retained bins (every bin but the last), and replacing these by
the observed frequencies of `S` independent observations each drawn from the mixture (the `S`-fold
product of the observation law) gives an estimate that is unbiased for every positive `S` and whose
mean squared error tends to zero as `S` tends to infinity, in every coordinate including the last.
Independently of the bins, the least maximizer is measurable, and it and every other measurable
assignment maximizing the prior-weighted class density at every measurement minimize loss among
competing families of cells such that each cell is measurable and, under each class law, almost
every measurement lies in exactly one cell. Strict-winner cells attain that same minimum if the
maximum is unique almost everywhere under each class law. -/
theorem multiclassPrevalenceEstimation_and_optimalDiagnosticClassification :
    (∀ b : X → Fin (n + 1), Measurable b → (contrast P b).det ≠ 0 →
      recover P b (fun j ↦ (observationLaw P q).real {x | b x = j.castSucc}) = q.weights ∧
      ∀ k, (∀ S : ℕ, S ≠ 0 → (∫ s : Fin S → X, estimate P b s k
        ∂Measure.pi (fun _ ↦ observationLaw P q)) = q.weights k) ∧
        Tendsto (fun S : ℕ ↦ ∫ s : Fin S → X, (estimate P b s k - q.weights k) ^ 2
          ∂Measure.pi (fun _ ↦ observationLaw P q)) atTop (𝓝 0)) ∧
    Measurable (classify P q) ∧
    (∀ D : Fin (n + 1) → Set X, (∀ j, MeasurableSet (D j)) →
      (∀ l, ∀ᵐ x ∂μ.withDensity (fun y ↦ ENNReal.ofReal (P.density l y)), ∃! j, x ∈ D j) →
      loss P q (fun j ↦ {x | classify P q x = j}) ≤ loss P q D ∧
      ∀ a : X → Fin (n + 1), Measurable a →
        (∀ x j, q.weights j * P.density j x ≤ q.weights (a x) * P.density (a x) x) →
        loss P q (fun j ↦ {x | a x = j}) ≤ loss P q D) ∧
    ((∀ l, ∀ᵐ x ∂μ.withDensity (fun y ↦ ENNReal.ofReal (P.density l y)),
      ∃! j, ∀ i, q.weights i * P.density i x ≤ q.weights j * P.density j x) →
      loss P q (fun j ↦ {x | ∀ i ≠ j, q.weights i * P.density i x < q.weights j * P.density j x}) =
        loss P q (fun j ↦ {x | classify P q x = j})) :=
  ⟨fun b hb hd ↦ ⟨recover_binProbabilities P q b hb hd, fun k ↦
    ⟨fun _ hS ↦ estimate_unbiased P q b hb hd hS k, estimate_tendsto_meanSquare P q b hb hd k⟩⟩,
    measurable_classify P q, fun D hD hp ↦ ⟨classify_minimizes_loss P q D hD hp,
      fun a ha hm ↦ loss_minimal_of_maximizes P q a ha hm D hD hp⟩, loss_strict_of_unique_ae P q⟩

end Domains.Biology.Diagnostics.MulticlassPrevalence
