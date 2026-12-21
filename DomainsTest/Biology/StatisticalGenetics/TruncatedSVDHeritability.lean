/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.TruncatedSVDHeritability
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Truncated-SVD estimator tests

`DomainsTest.Biology.StatisticalGenetics.TruncatedSVDHeritability.single_model` derives
expectations, a null variance, and an exact approximation bound for a two-coordinate Gaussian
model retaining one coordinate.
`DomainsTest.Biology.StatisticalGenetics.TruncatedSVDHeritability.retained_model` exercises
unbiasedness when a non-null effect lies entirely in the retained direction.
`DomainsTest.Biology.StatisticalGenetics.TruncatedSVDHeritability.coupled_model` derives
non-null and null variances, coupled corrections, and a random-total correction with nonzero
covariance for two such loci.
`DomainsTest.Biology.StatisticalGenetics.TruncatedSVDHeritability.mismatched_model` computes
the expectation and approximation bound for distinct two-dimensional reference panels.
The remaining examples exercise both sides and the boundary of the strict amplification
threshold and distinguish the panels' actions on a shared unit eigenvector.
-/

namespace DomainsTest.Biology.StatisticalGenetics.TruncatedSVDHeritability

open MeasureTheory
open WantedExt.Biology.TruncatedSVDHeritabilityWanted

private theorem single_model {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (t : ℝ) (ht : 2 * t ^ 2 ≤ 1) (B : Ω → Fin 2 → ℝ)
    (hB : ProbabilityTheory.HasGaussianLaw B μ)
    (hmean : ∀ j, (∫ ω, B ω j ∂μ) = t)
    (hcov : ∀ j l, ProbabilityTheory.covariance (fun ω => B ω j) (fun ω => B ω l) μ =
      (1 - 2 * t ^ 2) / 10 * (1 : Matrix (Fin 2) (Fin 2) ℝ) j l) :
    let u := fun i j : Fin 2 => if i = j then (1 : ℝ) else 0
    let g := fun ω => truncatedForm 1 (fun _ => 1) u (B ω)
    let a := fun ω => ((10 : ℝ) * g ω - 1) / 9
    (∫ ω, g ω ∂μ) = (1 + 8 * t ^ 2) / 10 ∧
      (∫ ω, a ω ∂μ) = 8 * t ^ 2 / 9 ∧
      (t = 0 → ProbabilityTheory.variance a μ = 2 / 81) ∧
      |(∫ ω, g ω ∂μ) - (1 + 8 * t ^ 2) / 10| ≤ 0 := by
  classical
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let u := fun i j : Fin 2 => if i = j then (1 : ℝ) else 0
  have hu : ∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [u, dotProduct, Fin.sum_univ_two]
  have he : ∀ i, V.mulVec (u i) = (1 : ℝ) • u i := by
    intro i
    simp only [V, Matrix.one_mulVec, one_smul]
  have hb : V.toQuadraticForm' (fun _ => t) = 2 * t ^ 2 := by
    simp only [V, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply, Fin.sum_univ_two, smul_eq_mul]
    norm_num
    ring
  have hs : retainedSignal 1 (fun _ => 1) u (fun _ => t) = t ^ 2 := by
    unfold retainedSignal
    rw [Finset.sum_filter, Fin.sum_univ_two]
    norm_num [u, dotProduct, Fin.sum_univ_two]
  have h := (truncatedSVDHeritability_estimators μ 10 (by norm_num)).1
    2 1 V V (fun _ => t) B (fun _ => 1) u Matrix.PosSemidef.one
    (by intro j; simp [V]) Matrix.PosSemidef.one (by intro j; simp [V])
    (by norm_num) (by norm_num [V, Matrix.rank_one]) (by norm_num)
    (by intro i j _; rfl) hu he (by intro i _; norm_num)
    (by rw [hb]; exact ⟨by nlinarith [sq_nonneg t], ht⟩) hB
    (by intro j; simpa only [V, Matrix.one_mulVec] using hmean j)
    (by intro j l; simpa [hb, V] using hcov j l)
  have hm := (h.2.2.2.2.1 (fun _ => 1) (fun i _ => he i)).2.2 (fun _ _ => rfl)
  have ha : (fun ω => WantedExt.Biology.LocalSNPHeritabilityWanted.heritabilityEstimator
      10 1 (truncatedPrecision 1 (fun _ => 1) u) (B ω)) =
      (fun ω => ((10 : ℝ) * truncatedForm 1 (fun _ => 1) u (B ω) - 1) / 9) := by
    funext ω
    rw [h.2.1]
    norm_num
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hh := hm.1
    rw [hb, hs] at hh
    convert hh using 1
    ring
  · have hh := hm.2.2.2.1
    rw [ha, hb, hs] at hh
    convert hh using 1
    norm_num
    ring
  · intro ht0
    have hh := (hm.2.2.2.2.2 (by rw [ht0]; rfl)).2
    rw [ha] at hh
    norm_num at hh ⊢
    exact hh
  · have hh := (h.2.2.2.2.2 0 0 (by norm_num) (by norm_num)
      (by intro i _; fin_cases i <;>
        norm_num [V, u, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
          Matrix.toLinearMap₂'_apply, Fin.sum_univ_two])
      (by intro i _; simp [V, Matrix.one_mulVec])).1
    rw [hb, hs] at hh
    norm_num at hh
    have heq : (∫ ω, truncatedForm 1 (fun _ => 1) u (B ω) ∂μ) =
        (1 + 8 * t ^ 2) / 10 := by linarith
    change |(∫ ω, truncatedForm 1 (fun _ => 1) u (B ω) ∂μ) - (1 + 8 * t ^ 2) / 10| ≤ 0
    rw [heq]
    simp

private theorem retained_model {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (t : ℝ) (ht : t ^ 2 ≤ 1) (B : Ω → Fin 2 → ℝ)
    (hB : ProbabilityTheory.HasGaussianLaw B μ)
    (hmean : ∀ j, (∫ ω, B ω j ∂μ) = if j = 0 then t else 0)
    (hcov : ∀ j l, ProbabilityTheory.covariance (fun ω => B ω j) (fun ω => B ω l) μ =
      (1 - t ^ 2) / 10 * (1 : Matrix (Fin 2) (Fin 2) ℝ) j l) :
    let u := fun i j : Fin 2 => if i = j then (1 : ℝ) else 0
    (∫ ω, ((10 : ℝ) * truncatedForm 1 (fun _ => 1) u (B ω) - 1) / 9 ∂μ) = t ^ 2 := by
  classical
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let u := fun i j : Fin 2 => if i = j then (1 : ℝ) else 0
  let β := fun j : Fin 2 => if j = 0 then t else 0
  have hu : ∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [u, dotProduct, Fin.sum_univ_two]
  have he : ∀ i, V.mulVec (u i) = (1 : ℝ) • u i := by
    intro i
    simp only [V, Matrix.one_mulVec, one_smul]
  have hb : V.toQuadraticForm' β = t ^ 2 := by
    simp only [V, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply, Fin.sum_univ_two, smul_eq_mul]
    norm_num [β]
    ring
  have hs : retainedSignal 1 (fun _ => 1) u β = t ^ 2 := by
    unfold retainedSignal
    rw [Finset.sum_filter, Fin.sum_univ_two]
    norm_num [u, β, dotProduct, Fin.sum_univ_two]
  have h := (truncatedSVDHeritability_estimators μ 10 (by norm_num)).1
    2 1 V V β B (fun _ => 1) u Matrix.PosSemidef.one
    (by intro j; simp [V]) Matrix.PosSemidef.one (by intro j; simp [V])
    (by norm_num) (by norm_num [V, Matrix.rank_one]) (by norm_num)
    (by intro i j _; rfl) hu he (by intro i _; norm_num)
    (by rw [hb]; exact ⟨sq_nonneg t, ht⟩) hB
    (by intro j; simpa only [V, Matrix.one_mulVec] using hmean j)
    (by intro j l; simpa [hb, V] using hcov j l)
  have hm := (h.2.2.2.2.1 (fun _ => 1) (fun i _ => he i)).2.2 (fun _ _ => rfl)
  have hh := hm.2.2.2.2.1 (by rw [hs, hb])
  simp_rw [h.2.1] at hh
  rw [hb] at hh
  norm_num only [show (10 : ℝ) - 1 = 9 by norm_num] at hh
  exact hh

private theorem coupled_model {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (t : ℝ) (X B : Fin 2 → Ω → Fin 2 → ℝ) (ε : Ω → ℝ)
    (hX : ∀ i j, MemLp (fun ω => X i ω j) 2 μ)
    (hXm : ∀ i j, (∫ ω, X i ω j ∂μ) = 0)
    (hXc : ∀ i j l, ProbabilityTheory.covariance (fun ω => X i ω j) (fun ω => X i ω l) μ =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) j l)
    (hXi : ∀ i j, i ≠ j → ProbabilityTheory.IndepFun (X i) (X j) μ)
    (hXε : ∀ i, ProbabilityTheory.IndepFun (X i) ε μ) (hε : MemLp ε 2 μ)
    (hy : ProbabilityTheory.variance (fun ω =>
      (∑ i, dotProduct (fun _ => t) (X i ω)) + ε ω) μ = 1)
    (hB : ∀ i, ProbabilityTheory.HasGaussianLaw (B i) μ)
    (hBi : ∀ i j, i ≠ j → ProbabilityTheory.IndepFun (B i) (B j) μ)
    (hBm : ∀ i j, (∫ ω, B i ω j ∂μ) = t)
    (hBc : ∀ i j l, ProbabilityTheory.covariance (fun ω => B i ω j) (fun ω => B i ω l) μ =
      (1 - 4 * t ^ 2) / 10 * (1 : Matrix (Fin 2) (Fin 2) ℝ) j l) :
    let u := fun i j : Fin 2 => if i = j then (1 : ℝ) else 0
    let g := fun i ω => truncatedForm 1 (fun _ => 1) u (B i ω)
    let T := fun ω => genomeEstimator 10 (fun _ => 1) (fun i => g i ω)
    let F := 2 * (1 - 4 * t ^ 2) ^ 2 / 100 + 4 * (1 - 4 * t ^ 2) / 10 * t ^ 2
    (∫ ω, knownTotalEstimator 10 1 (g 0 ω) (4 * t ^ 2) ∂μ) = t ^ 2 ∧
      ProbabilityTheory.variance (g 0) μ = F ∧
      ProbabilityTheory.variance T μ = 25 / 8 * F ∧
      ProbabilityTheory.variance (fun ω => knownTotalEstimator 10 1 (g 0 ω) (g 0 ω)) μ =
        121 / 100 * F ∧
      (t = 0 → ProbabilityTheory.variance T μ = 1 / 16) ∧
      reportedGenomeVariance 10 2 1 = 25 / 324 ∧
      (∀ ω, CoupledEstimates 10 (fun _ => 1) (fun i => g i ω)
        (fun i => knownTotalEstimator 10 1 (g i ω) (T ω))) ∧
      (∀ ω, (∑ i, knownTotalEstimator 10 1 (g i ω) (T ω)) = T ω) ∧
      ProbabilityTheory.variance (fun ω => knownTotalEstimator 10 1 (g 0 ω) (4 * t ^ 2)) μ = F := by
  classical
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let u := fun i j : Fin 2 => if i = j then (1 : ℝ) else 0
  have hu : ∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [u, dotProduct, Fin.sum_univ_two]
  have he : ∀ i, V.mulVec (u i) = (1 : ℝ) • u i := by
    intro i
    simp only [V, Matrix.one_mulVec, one_smul]
  have hb : V.toQuadraticForm' (fun _ => t) = 2 * t ^ 2 := by
    simp only [V, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply, Fin.sum_univ_two, smul_eq_mul]
    norm_num
    ring
  have hs : retainedSignal 1 (fun _ => 1) u (fun _ => t) = t ^ 2 := by
    unfold retainedSignal
    rw [Finset.sum_filter, Fin.sum_univ_two]
    norm_num [u, dotProduct, Fin.sum_univ_two]
  have hH : (∑ _i : Fin 2, V.toQuadraticForm' (fun _ => t)) = 4 * t ^ 2 := by
    simp only [hb, Fin.sum_univ_two]
    ring
  have h := (truncatedSVDHeritability_estimators μ 10 (by norm_num)).2.1
    2 (fun _ => 2) (fun _ => V) (fun _ => V) (fun _ _ => t) X B ε (fun _ => 1)
    (fun _ _ => 1) (fun _ => u)
    (by intro i; exact ⟨Matrix.PosSemidef.one, by intro j; simp [V]⟩)
    (by intro i; exact ⟨Matrix.PosSemidef.one, by intro j; simp [V]⟩)
    (by intro i; norm_num [V, Matrix.rank_one]) (by norm_num [Fin.sum_univ_two])
    (by intro i j l _; rfl) (by intro i; exact hu) (by intro i; exact he)
    (by intro i j _; norm_num) hX hXm hXc hXi hXε hε hy hB hBi
    (by intro i j; simpa only [V, Matrix.one_mulVec] using hBm i j)
    (by intro i j l; simpa [hH, V] using hBc i j l)
  rcases h with ⟨_, _, _, _, _, hgLp, _, hex, hsum, hgenvar, hcommon, hmatch, hdet, hrandom⟩
  rcases hmatch (by intro i j _; exact he j) with ⟨_, hknown, hvars, hnull⟩
  let F := 2 * (1 - 4 * t ^ 2) ^ 2 / 100 + 4 * (1 - 4 * t ^ 2) / 10 * t ^ 2
  have hv (i : Fin 2) : ProbabilityTheory.variance
      (fun ω => truncatedForm 1 (fun _ => 1) u (B i ω)) μ = F := by
    have hh := hvars i
    rw [hH, hs] at hh
    convert hh using 1
    norm_num [F]
  dsimp only
  refine ⟨?_, hv 0, ?_, ?_, ?_, ?_, hex, hsum, ?_⟩
  · have hh := hknown 0
    rw [hH, hs] at hh
    exact hh
  · simp only [Fin.sum_univ_two] at hgenvar
    rw [hv 0, hv 1] at hgenvar
    norm_num at hgenvar
    convert hgenvar using 1
    ring
  · have hh := (hrandom (fun ω => truncatedForm 1 (fun _ => 1) u (B 0 ω)) (hgLp 0) 0).1
    rw [ProbabilityTheory.covariance_self (hgLp 0).aemeasurable, hv 0] at hh
    norm_num at hh
    convert hh using 1
    ring
  · intro ht0
    have hh := hnull (by intro i; rw [ht0]; rfl)
    norm_num [Fin.sum_univ_two] at hh
    exact hh
  · have hh := (hcommon 1 (fun _ => rfl)).2
    norm_num at hh
    exact hh
  · have hh := (hrandom (fun _ => 4 * t ^ 2) (memLp_const _) 0).2
      (ProbabilityTheory.covariance_const_right (4 * t ^ 2))
    have hc0 : ProbabilityTheory.variance (fun _ : Ω => 4 * t ^ 2) μ = 0 := by
      rw [← ProbabilityTheory.covariance_self measurable_const.aemeasurable,
        ProbabilityTheory.covariance_const_right]
    rw [hv 0, hc0] at hh
    simpa using hh

private theorem mismatched_model {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → Fin 2 → ℝ)
    (hB : ProbabilityTheory.HasGaussianLaw B μ)
    (hmean : ∀ j, (∫ ω, B ω j ∂μ) = 0)
    (hcov : ∀ j l, ProbabilityTheory.covariance (fun ω => B ω j) (fun ω => B ω l) μ =
      (1 / 10 : ℝ) * (if j = l then 1 else 1 / 2)) :
    let w := fun i : Fin 2 => if i = 0 then (5 / 4 : ℝ) else 3 / 4
    let r := Real.sqrt 2 / 2
    let u := fun i j : Fin 2 => if i = 0 ∨ j = 0 then r else -r
    let g := fun ω => truncatedForm 1 w u (B ω)
    (∫ ω, g ω ∂μ) = 3 / 25 ∧ |(∫ ω, g ω ∂μ) - 1 / 10| ≤ 1 / 50 := by
  classical
  let V : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 1 else 1 / 2
  let Vhat : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 1 else 1 / 4
  let w := fun i : Fin 2 => if i = 0 then (5 / 4 : ℝ) else 3 / 4
  let r := Real.sqrt 2 / 2
  let u := fun i j : Fin 2 => if i = 0 ∨ j = 0 then r else -r
  have hr : r ^ 2 = 1 / 2 := by
    dsimp only [r]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hu : ∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [u, dotProduct, Fin.sum_univ_two] <;> nlinarith
  have he : ∀ i, Vhat.mulVec (u i) = w i • u i := by
    intro i
    ext j
    fin_cases i <;> fin_cases j <;>
      norm_num [Vhat, u, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hQ : V.toQuadraticForm' (u 0) = 3 / 2 := by
    simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply, Fin.sum_univ_two, smul_eq_mul]
    norm_num [V, u]
    nlinarith
  have hpanels := (truncatedSVDHeritability_estimators μ 10 (by norm_num)).2.2.2
  have hdet : Vhat.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [Vhat]
  have hrank : Vhat.rank = 2 := by
    rw [Matrix.rank_of_det_ne_zero hdet]
    norm_num
  have h := (truncatedSVDHeritability_estimators μ 10 (by norm_num)).1
    2 1 V Vhat 0 B w u hpanels.1 (by intro j; simp [V]) hpanels.2.1
    (by intro j; simp [Vhat]) (by norm_num) (by rw [hrank]; norm_num) (by norm_num)
    (by intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [w] at *)
    hu he (by intro i hi; fin_cases i <;> norm_num [w]) (by simp) hB
    (by intro j; simpa using hmean j) (by intro j l; simpa [V] using hcov j l)
  have hg : (fun ω => truncatedForm 1 w u (B ω)) =
      (fun ω => dotProduct (u 0) (B ω) ^ 2 / (5 / 4 : ℝ)) := by
    funext ω
    unfold truncatedForm
    rw [Finset.sum_filter, Fin.sum_univ_two]
    norm_num [w]
  have hdir := h.2.2.2.1 (0 : Fin 2) (by norm_num)
  rw [hQ] at hdir
  norm_num [w] at hdir
  dsimp only
  constructor
  · change (∫ ω, truncatedForm 1 w u (B ω) ∂μ) = _
    rw [hg]
    simpa only [dotProduct, Fin.sum_univ_two] using hdir
  · have hh := (h.2.2.2.2.2 (1 / 5) 0 (by norm_num) (by norm_num)
      (by intro i hi; fin_cases i
          · norm_num [hQ, w]
          · norm_num at hi)
      (by intro i _; simp)).1
    norm_num [retainedSignal, dotProduct_zero] at hh
    exact hh

example : (13 : ℝ) / (13 - 3 * 2) < 2 := by
  apply ((truncatedSVDHeritability_estimators (Measure.dirac (0 : ℝ)) 13
    (by norm_num)).2.2.1 3 2 (by norm_num)).mpr
  norm_num

example : ¬ (10 : ℝ) / (10 - 3 * 2) < 2 := by
  intro h
  have hh := ((truncatedSVDHeritability_estimators (Measure.dirac (0 : ℝ)) 10
    (by norm_num)).2.2.1 3 2 (by norm_num)).mp h
  norm_num at hh

example : ¬ (12 : ℝ) / (12 - 3 * 2) < 2 := by
  intro h
  have hh := ((truncatedSVDHeritability_estimators (Measure.dirac (0 : ℝ)) 12
    (by norm_num)).2.2.1 3 2 (by norm_num)).mp h
  norm_num at hh

example :
    let V : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 1 else 1 / 2
    let Vhat : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 1 else 1 / 4
    ∃ v : Fin 2 → ℝ, dotProduct v v = 1 ∧
      V.mulVec v = (3 / 2 : ℝ) • v ∧ Vhat.mulVec v = (5 / 4 : ℝ) • v ∧
      V.mulVec v ≠ Vhat.mulVec v := by
  have h := (truncatedSVDHeritability_estimators (Measure.dirac (0 : ℝ)) 13
    (by norm_num)).2.2.2
  rcases h.2.2 with ⟨v, hunit, hV, hVhat, _, _⟩
  refine ⟨v, hunit, hV, hVhat, ?_⟩
  intro heq
  rw [hV, hVhat] at heq
  have hv : v = 0 := by
    ext i
    have hi := congrFun heq i
    change (3 / 2 : ℝ) * v i = (5 / 4 : ℝ) * v i at hi
    change v i = 0
    linarith
  rw [hv] at hunit
  norm_num [dotProduct] at hunit

end DomainsTest.Biology.StatisticalGenetics.TruncatedSVDHeritability
