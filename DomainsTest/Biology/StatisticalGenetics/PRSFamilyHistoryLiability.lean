/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PRSFamilyHistoryLiability
import MathlibExt.Probability.Distributions.GaussianCdf

/-!
# Tests for liability risk from a polygenic score and family history

The test population has score variance one half and a nonzero family-history regression coefficient.
The singleton test uses both relative statuses and sets the threshold above the conditional mean.
-/

open MeasureTheory ProbabilityTheory Matrix BerryEsseenModel
open WantedExt.Biology.PRSFamilyHistoryLiabilityWanted
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability
open scoped ProbabilityTheory ENNReal NNReal

private noncomputable def S : Matrix (Fin 5) (Fin 5) ℝ :=
  familyCovariance (1 / 2) 0 0 0

private lemma hS : S.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [S, familyCovariance, Matrix.conjTranspose_apply]
  · intro x
    simp only [star_trivial]
    simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [S, familyCovariance, Fin.succ_zero_eq_one]
    calc
      0 ≤ (x 0 + x 1 / 2) ^ 2 + (x 2 + x 1 / 4) ^ 2 +
          (x 3 + x 1 / 4) ^ 2 + (x 4 + x 1 / 4) ^ 2 + (x 1 / 4) ^ 2 := by positivity
      _ = _ := by ring

private noncomputable def P : Measure (EuclideanSpace ℝ (Fin 5)) := multivariateGaussian 0 S

private instance : IsProbabilityMeasure P := by
  unfold P
  infer_instance

example :
    (∀ i : Fin 4, HasLaw (fun x => x (liabilityCoordinate i)) (gaussianReal 0 1) P) ∧
    (∀ i : Fin 4,
      (∀ x : EuclideanSpace ℝ (Fin 5),
        caseInd (fun y => y (liabilityCoordinate i)) 0 x = 1 ↔ 0 ≤ x (liabilityCoordinate i)) ∧
      P.real {x | 0 ≤ x (liabilityCoordinate i)} = prevalence 0 ∧
      prevalence 0 = 1 - normalCDF 0) ∧
    Var[fun x => x 1; P] = 1 / 2 ∧ cov[fun x => x 1, fun x => x 0; P] = 1 / 2 ∧
    (1 / 2 : ℝ) = corrSq P (fun x => x 1) (caseInd (fun x => x 0) 0) *
      (prevalence 0 * (1 - prevalence 0) / thresholdDensity 0 ^ 2) ∧
    normalCDF (Function.invFun normalCDF (1 - 1 / 4)) = 1 - 1 / 4 ∧
    prevalence (Function.invFun normalCDF (1 - 1 / 4)) = 1 / 4 ∧
    (scoreCovariance S (1 / 2)).PosSemidef ∧
    familyCovariance (1 / 2) 1 1 1 =
      !![1, 1 / 2, 1 / 2, 1 / 2, 1 / 2;
         1 / 2, 1 / 2, 1 / 4, 1 / 4, 1 / 4;
         1 / 2, 1 / 4, 1, 0, 1 / 2;
         1 / 2, 1 / 4, 0, 1, 1 / 2;
         1 / 2, 1 / 4, 1 / 2, 1 / 2, 1] := by
  obtain ⟨hL, hcase, hvar, hcov, hcal, hinv, hC, _, heq⟩ :=
    liabilityRisk_prs_familyHistory P id measurable_id (1 / 2) 0 0 0
      (by norm_num) hS (Measure.map_id (μ := P))
  obtain ⟨hleft, hright⟩ := hinv (1 / 4) (by norm_num) (by norm_num)
  refine ⟨hL, fun i => hcase i 0, hvar, hcov, hcal 0, hleft, hright, hC, ?_⟩
  norm_num at heq ⊢
  exact heq 1

private def relatives : Finset (Fin 3) := {0}

private def parent : relatives := ⟨0, by decide⟩

private noncomputable def C := scoreCovariance S (1 / 2)

private lemma relative_eq (j : relatives) : j = parent := by
  apply Subtype.ext
  simpa [relatives, parent] using j.property

private lemma relative_cov (j k : relatives) : C j.val.succ k.val.succ = 7 / 8 := by
  rw [relative_eq j, relative_eq k]
  norm_num [C, S, scoreCovariance, familyCovariance, liabilityCoordinate, parent]

private lemma target_cov : C 0 parent.val.succ = -(1 / 4) := by
  norm_num [C, S, scoreCovariance, familyCovariance, liabilityCoordinate, parent]

private lemma parent_target_cov : C parent.val.succ 0 = -(1 / 4) := by
  norm_num [C, S, scoreCovariance, familyCovariance, liabilityCoordinate, parent]

private lemma parent_mean (s : ℝ) : scoreMean S (1 / 2) s parent.val.succ = s / 2 := by
  change ((1 / 2 / 2) / (1 / 2)) * s = s / 2
  ring

example :
    ∀ᵐ s ∂P.map (fun x => x 1),
      let m := scoreMean S (1 / 2) s
      let Q := multivariateGaussian m C
      let L : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 4) :=
        fun x => WithLp.toLp 2 fun i => x (liabilityCoordinate i)
      let keep : Unit ⊕ relatives → Fin 4 :=
        Sum.elim (fun _ => 0) (fun j => j.val.succ)
      let project : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Unit ⊕ relatives) :=
        fun x => WithLp.toLp 2 fun j => x (keep j)
      let U : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ relatives :=
        fun x => WithLp.toLp 2 fun j => x j.val.succ
      let retained := multivariateGaussian (WithLp.toLp 2 fun j => m (keep j))
        (C.submatrix keep keep)
      let G := multivariateGaussian (WithLp.toLp 2 fun j : relatives => m j.val.succ)
        (C.submatrix (fun j : relatives => j.val.succ) (fun j : relatives => j.val.succ))
      let t := s / 2 + 1
      condDistrib L (fun x => x 1) P s = Q ∧ Q.map project = retained ∧ Q.map U = G ∧
      ∀ b : Bool,
        let A := historyEvent relatives (fun _ => t) (fun _ => b)
        let B : Set (EuclideanSpace ℝ (Unit ⊕ relatives)) :=
          {x | ∀ j : relatives, if b then t ≤ x (Sum.inr j) else x (Sum.inr j) < t}
        let E : Set (EuclideanSpace ℝ relatives) :=
          {x | ∀ j : relatives, if b then t ≤ x j else x j < t}
        let z := 1 / Real.sqrt (7 / 8)
        let lam := if b then thresholdDensity z / prevalence z
          else -thresholdDensity z / (1 - prevalence z)
        let eta := ∫ x, x parent ∂G[|E]
        let w := cov[fun x => x parent, fun x => x parent; G[|E]]
        let mu := s - (2 / 7) * (eta - s / 2)
        let v := 3 / 7 + (4 / 49) * w
        let risk := 1 - normalCDF ((0 - mu) / Real.sqrt v)
        Q[|A].map project = retained[|B] ∧ (∫ x, x 0 ∂Q[|A]) = mu ∧
        Var[fun x => x 0; Q[|A]] = v ∧
        eta = s / 2 + Real.sqrt (7 / 8) * lam ∧
        w = 7 / 8 * (1 + z * lam - lam ^ 2) ∧
        (gaussianReal mu v.toNNReal).real (Set.Ici 0) = risk ∧
        0 ≤ risk ∧ risk ≤ 1 ∧ prevalence 0 = 1 / 2 := by
  obtain ⟨_, _, _, _, _, _, hC, hcond, _⟩ :=
    liabilityRisk_prs_familyHistory P id measurable_id (1 / 2) 0 0 0
      (by norm_num) hS (Measure.map_id (μ := P))
  filter_upwards [hcond] with s hs
  dsimp only
  obtain ⟨hkernel, hhist⟩ := hs
  obtain ⟨hproject, hrelative, _⟩ := hhist relatives (fun _ => s / 2 + 1) (fun _ => true)
  refine ⟨hkernel, hproject, hrelative, ?_⟩
  intro b
  let f : relatives → Fin 4 := fun j => j.val.succ
  let D := C.submatrix f f
  let m := scoreMean S (1 / 2) s
  let Q := multivariateGaussian m C
  let t := s / 2 + 1
  have hd : D parent parent = 7 / 8 := relative_cov parent parent
  let : Unique relatives := ⟨⟨parent⟩, relative_eq⟩
  have hdet : IsUnit D.det := by
    rw [Matrix.det_eq_elem_of_subsingleton D parent, hd]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have he := measurePreserving_eval_multivariateGaussian (μ := m) (show C.PosSemidef from hC)
    (i := parent.val.succ)
  have hm : m parent.val.succ = s / 2 := parent_mean s
  have hne : ((7 / 8 : ℝ).toNNReal) ≠ 0 := by norm_num
  have hprob : Q (historyEvent relatives (fun _ => t) (fun _ => b)) ≠ 0 := by
    let E : Set ℝ := if b then Set.Ici t else Set.Iio t
    have hE : MeasurableSet E := by cases b <;> simp [E]
    have hpre : historyEvent relatives (fun _ => t) (fun _ => b) =
        (fun x : EuclideanSpace ℝ (Fin 4) => x parent.val.succ) ⁻¹' E := by
      ext x
      simp [historyEvent, E, relative_eq]
      cases b <;> simp
    rw [hpre, ← Measure.map_apply he.measurable hE, he.map_eq]
    change gaussianReal (m parent.val.succ) (D parent parent).toNNReal E ≠ 0
    rw [hm, hd]
    have ht := measureReal_Iio_gaussianReal (s / 2) t hne
    have hpos := prevalence_pos ((t - s / 2) / Real.sqrt (↑((7 / 8 : ℝ).toNNReal) : ℝ))
    have hlt := prevalence_lt_one ((t - s / 2) / Real.sqrt (↑((7 / 8 : ℝ).toNNReal) : ℝ))
    intro hzero
    have hz : (gaussianReal (s / 2) (7 / 8 : ℝ).toNNReal).real E = 0 := by
      rw [Measure.real_def, hzero, ENNReal.toReal_zero]
    cases b
    · rw [show E = Set.Iio t from rfl, ht] at hz
      rw [prevalence, cdf_gaussianReal_neg] at hlt
      linarith
    · rw [show E = Set.Ici t from rfl, ← Set.compl_Iio, measureReal_compl measurableSet_Iio,
        probReal_univ, ht] at hz
      rw [prevalence, cdf_gaussianReal_neg] at hpos
      linarith
  obtain ⟨hmap, hmean, hvar, hsingleton, hrisk⟩ :=
    (hhist relatives (fun _ => t) (fun _ => b)).2.2 hdet hprob
  let mR : EuclideanSpace ℝ relatives := WithLp.toLp 2 fun j => m (f j)
  let G := multivariateGaussian mR D
  let E : Set (EuclideanSpace ℝ relatives) :=
    {x | ∀ j : relatives, if b then t ≤ x j else x j < t}
  let eta (j : relatives) := ∫ x, x j ∂G[|E]
  let W (j k : relatives) := cov[fun x => x j, fun x => x k; G[|E]]
  let B (j : relatives) := ∑ k : relatives, C 0 (f k) * D⁻¹ k j
  let mu := s + ∑ j, B j * (eta j - mR j)
  let v := 1 - 1 / 2 - (∑ j, B j * C (f j) 0) + ∑ j, ∑ k, B j * W j k * B k
  have hB : B parent = -(2 / 7) := by
    dsimp only [B]
    rw [Fintype.sum_unique]
    change C 0 parent.val.succ * D⁻¹ parent parent = _
    rw [target_cov, Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, hd, Ring.inverse_eq_inv]
    norm_num
  have hmu : mu = s - (2 / 7) * (eta parent - s / 2) := by
    dsimp only [mu]
    rw [Fintype.sum_unique]
    change s + B parent * (eta parent - m parent.val.succ) = _
    rw [hB, hm]
    ring
  have hvEq : v = 3 / 7 + (4 / 49) * W parent parent := by
    dsimp only [v]
    simp only [Fintype.sum_unique]
    change 1 - 1 / 2 - B parent * C parent.val.succ 0 + B parent * W parent parent * B parent = _
    rw [hB, parent_target_cov]
    ring
  have hw : 0 ≤ W parent parent := by
    have heval : Measurable (fun x : EuclideanSpace ℝ relatives => x parent) := by fun_prop
    exact (covariance_self heval.aemeasurable).trans_ge (variance_nonneg _ _)
  have hv : 0 < v := by rw [hvEq]; linarith
  have hdpos : 0 < D parent parent := by rw [hd]; norm_num
  obtain ⟨hsmean, hsvar⟩ := hsingleton parent (by decide) hdpos
  let z := (t - m parent.val.succ) / Real.sqrt (D parent parent)
  let lam := if b then thresholdDensity z / prevalence z
    else -thresholdDensity z / (1 - prevalence z)
  change eta parent = m parent.val.succ + Real.sqrt (D parent parent) * lam at hsmean
  change W parent parent = D parent parent * (1 + z * lam - lam ^ 2) at hsvar
  have hz : z = 1 / Real.sqrt (7 / 8) := by
    dsimp only [z]
    rw [hm, hd, show t - s / 2 = 1 by dsimp [t]; ring]
  simp only [lam, hm, hd, hz] at hsmean
  simp only [lam, hd, hz] at hsvar
  change (∫ x, x 0 ∂Q[|historyEvent relatives (fun _ => t) (fun _ => b)]) = mu at hmean
  change Var[fun x => x 0; Q[|historyEvent relatives (fun _ => t) (fun _ => b)]] = v at hvar
  obtain ⟨hr, hr0, hr1, hp⟩ := hrisk hv 0
  change (gaussianReal mu v.toNNReal).real (Set.Ici 0) =
    1 - normalCDF ((0 - mu) / Real.sqrt v) at hr
  change 0 ≤ 1 - normalCDF ((0 - mu) / Real.sqrt v) at hr0
  change 1 - normalCDF ((0 - mu) / Real.sqrt v) ≤ 1 at hr1
  rw [hmu] at hmean
  rw [hvEq] at hvar
  rw [hmu, hvEq] at hr hr0 hr1
  have hnorm : normalCDF 0 = 1 - 1 / 2 :=
    (cdf_gaussianReal_zero).trans (by norm_num)
  exact ⟨hmap, hmean, hvar, hsmean, hsvar, hr, hr0, hr1,
    hp (1 / 2) (by norm_num) (by norm_num) hnorm⟩

example :
    ∀ᵐ s ∂P.map (fun x => x 1),
      let Q := multivariateGaussian (scoreMean S (1 / 2) s) C
      let A := historyEvent ∅ (fun _ => 0) (fun _ => true)
      (∫ x, x 0 ∂Q[|A]) = s ∧ Var[fun x => x 0; Q[|A]] = 1 / 2 := by
  obtain ⟨_, _, _, _, _, _, _, hcond, _⟩ :=
    liabilityRisk_prs_familyHistory P id measurable_id (1 / 2) 0 0 0
      (by norm_num) hS (Measure.map_id (μ := P))
  filter_upwards [hcond] with s hs
  let R : Finset (Fin 3) := ∅
  have : IsEmpty R := ⟨fun j => Finset.notMem_empty j.val j.property⟩
  have hA : historyEvent R (fun _ => 0) (fun _ => true) = Set.univ := by
    ext x
    simp [historyEvent]
  have hQ : (multivariateGaussian (scoreMean (familyCovariance (1 / 2) 0 0 0) (1 / 2) s)
      (scoreCovariance (familyCovariance (1 / 2) 0 0 0) (1 / 2)))
        (historyEvent R (fun _ => 0) (fun _ => true)) ≠ 0 := by
    rw [hA, measure_univ]
    exact one_ne_zero
  obtain ⟨_, hm, hv, _, _⟩ := (hs.2 R (fun _ => 0) (fun _ => true)).2.2
    (by rw [Matrix.det_isEmpty]; exact isUnit_one) hQ
  simp only [Finset.sum_of_isEmpty, add_zero, sub_zero] at hm hv
  exact ⟨hm, hv.trans (by norm_num)⟩
