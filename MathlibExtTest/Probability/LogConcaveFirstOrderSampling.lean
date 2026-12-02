/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LogConcaveFirstOrderSampling

/-! # Boundary and adaptive execution tests for the first-order sampling API -/

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Probability.LogConcaveFirstOrderSampling

noncomputable section

private def e : Point 1 := EuclideanSpace.single 0 1

private def noQueries : OracleAlgorithm ℝ 1 0 where
  query := Fin.elim0
  query_measurable i := i.elim0
  output s := s.1 • e
  output_measurable := measurable_fst.smul measurable_const

-- Even an arbitrary oracle cannot affect the budget-zero output.
example (oracle : Point 1 → Reply 1) (ω : ℝ) : noQueries.run oracle ω = ω • e := by
  rw [noQueries.run_eq, noQueries.history_zero]
  rfl

-- The oracle for this fixture comes from an actual potential, x ↦ ⟨e,x⟩².
private def coord : Point 1 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Point 1) e

private def quadratic (x : Point 1) : ℝ := coord x * coord x

private theorem coord_on_line (t : ℝ) : coord (t • e) = t := by
  have he : coord e = 1 := by simp [coord, InnerProductSpace.toDual_apply_apply, e]
  simp [he]

private theorem gradient_quadratic (x : Point 1) :
    gradient quadratic x = (2 * coord x) • e := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  change HasFDerivAt quadratic ((2 * coord x) • coord) x
  have h : HasFDerivAt coord coord x := coord.hasFDerivAt
  rw [two_mul, add_smul]
  exact h.mul h

private theorem reply_on_line (t : ℝ) :
    firstOrderReply quadratic (t • e) = (t * t, (2 * t) • e) := by
  simp only [firstOrderReply_eq, gradient_quadratic, quadratic, coord_on_line]

private def firstQuery (s : ℝ × Transcript 1 2) : Point 1 := s.1 • e + (s.2 1).2

private def nextQuery (s : ℝ × Transcript 1 2) : Point 1 :=
  (s.2 0).1 • e + (s.2 0).2 + (s.2 1).2

private def terminal (s : ℝ × Transcript 1 2) : Point 1 :=
  ((s.2 1).1 - (s.2 0).1) • e + (s.2 1).2

private theorem measurable_slot (i : Fin 2) : Measurable (fun s : ℝ × Transcript 1 2 ↦ s.2 i) :=
  (measurable_pi_apply i).comp measurable_snd

private def twoQueries : OracleAlgorithm ℝ 1 2 where
  query i := if i = 0 then firstQuery else nextQuery
  query_measurable i := by
    split
    · exact (measurable_fst.smul (measurable_const (a := e))).add (measurable_slot 1).snd
    · exact (((measurable_slot 0).fst.smul (measurable_const (a := e))).add
        (measurable_slot 0).snd).add (measurable_slot 1).snd
  output := terminal
  output_measurable :=
    (((measurable_slot 1).fst.sub (measurable_slot 0).fst).smul
      (measurable_const (a := e))).add (measurable_slot 1).snd

private abbrev reply := firstOrderReply quadratic

private def oneReply : Transcript 1 2 :=
  Function.update (0 : Transcript 1 2) 0 (9, (6 : ℝ) • e)

private def twoReplies : Transcript 1 2 := Function.update oneReply 1 (225, (30 : ℝ) • e)

private theorem afterFirst : twoQueries.history reply 3 1 = oneReply := by
  rw [twoQueries.history_succ reply 3 (n := 0) (by decide), twoQueries.history_zero]
  change Function.update (0 : Transcript 1 2) 0 (reply ((3 : ℝ) • e + 0)) = _
  rw [add_zero, reply, reply_on_line]
  norm_num [oneReply]

example : twoQueries.history reply 3 1 0 = (9, (6 : ℝ) • e) := by
  rw [afterFirst, oneReply, Function.update_self]

-- Slot 1 matters to the second query and must still be zero after writing slot 0.
example : twoQueries.history reply 3 1 1 = (0, 0) := by
  rw [afterFirst, oneReply, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  rfl

private theorem afterSecond : twoQueries.history reply 3 2 = twoReplies := by
  rw [twoQueries.history_succ reply 3 (n := 1) (by decide), afterFirst]
  change Function.update oneReply 1 (reply (twoQueries.query 1 (3, oneReply))) = _
  have hPoint : twoQueries.query 1 (3, oneReply) = (15 : ℝ) • e := by
    change nextQuery (3, oneReply) = _
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [nextQuery, oneReply, Function.update_self, Function.update_of_ne h10,
      Pi.zero_apply, Prod.snd_zero, add_zero, ← add_smul]
    norm_num
  rw [hPoint, reply, reply_on_line]
  norm_num [twoReplies]

example : twoQueries.history reply 3 2 0 = (9, (6 : ℝ) • e) := by
  rw [afterSecond, twoReplies, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    oneReply, Function.update_self]

example : twoQueries.history reply 3 2 1 = (225, (30 : ℝ) • e) := by
  rw [afterSecond, twoReplies, Function.update_self]

example : twoQueries.run reply 3 = (246 : ℝ) • e := by
  rw [twoQueries.run_eq, afterSecond]
  simp only [twoQueries, terminal, twoReplies, Function.update_self,
    Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), oneReply, ← add_smul]
  norm_num

example : Measurable (twoQueries.run reply) := by
  apply twoQueries.measurable_run
  have hreply : reply = fun x ↦ (coord x * coord x, gradient quadratic x) :=
    funext (firstOrderReply_eq quadratic)
  rw [hreply]
  have hc : Measurable (fun x ↦ coord x) := coord.continuous.measurable
  have hg : Measurable (fun x ↦ gradient quadratic x) := by
    simp_rw [gradient_quadratic]
    exact (measurable_const.mul hc).smul measurable_const
  exact (hc.mul hc).prodMk hg

-- Compute the gradient and its derivative on the whole Euclidean space, not just on a line.
private theorem gradient_scaled_norm_sq {d : ℕ} (c : ℝ) (x : Point d) :
    gradient (fun y : Point d ↦ c * ‖y‖ ^ 2) x = (c * 2) • x := by
  let I := ContinuousLinearMap.id ℝ (Point d)
  have hId : HasFDerivAt (fun y : Point d ↦ y) I x := hasFDerivAt_id x
  have hInner : HasFDerivAt (fun y : Point d ↦ inner ℝ y y)
      ((fderivInnerCLM ℝ (x, x)).comp (I.prod I)) x := hId.inner ℝ hId
  have hFun : (fun y : Point d ↦ inner ℝ y y) = (fun y ↦ ‖y‖ ^ 2) :=
    funext real_inner_self_eq_norm_sq
  have hLinear : (fderivInnerCLM ℝ (x, x)).comp (I.prod I) =
      (2 : ℝ) • InnerProductSpace.toDual ℝ (Point d) x := by
    ext v
    simp only [I, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, two_smul, add_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_comm v x]
  rw [hFun, hLinear] at hInner
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt, map_smul, mul_smul]
  exact hInner.const_smul c

private theorem hessian_scaled_norm_sq {d : ℕ} (c : ℝ) (x v : Point d) :
    inner ℝ v (fderiv ℝ (gradient (fun y : Point d ↦ c * ‖y‖ ^ 2)) x v) =
      (c * 2) * ‖v‖ ^ 2 := by
  let T := (c * 2) • ContinuousLinearMap.id ℝ (Point d)
  have hGrad : gradient (fun y : Point d ↦ c * ‖y‖ ^ 2) = fun y ↦ T y := by
    funext y
    simpa [T] using gradient_scaled_norm_sq c y
  have hT : HasFDerivAt (fun y : Point d ↦ T y) T x := T.hasFDerivAt
  rw [hGrad, hT.fderiv]
  change inner ℝ v ((c * 2) • v) = _
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]

private theorem admissible_scaled_norm_sq (d : ℕ) (c : ℝ) (hl : 1 ≤ c * 2) (hu : c * 2 ≤ 2) :
    Admissible (fun x : Point d ↦ c * ‖x‖ ^ 2) where
  smooth := by
    simpa only [smul_eq_mul] using
      (contDiff_norm_sq ℝ : ContDiff ℝ 2 (fun x : Point d ↦ ‖x‖ ^ 2)).const_smul c
  value_zero := by simp
  gradient_zero := by rw [gradient_scaled_norm_sq, smul_zero]
  hessian_bounds x v := by
    rw [hessian_scaled_norm_sq]
    have hnorm : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
    exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right hl hnorm,
      mul_le_mul_of_nonneg_right hu hnorm⟩

-- The inclusive lower and upper bounds are attained in every dimension.
example (d : ℕ) : Admissible (fun x : Point d ↦ ‖x‖ ^ 2 / 2) := by
  simpa only [div_eq_inv_mul, mul_one] using
    admissible_scaled_norm_sq d (1 / 2) (by norm_num) (by norm_num)

example (d : ℕ) : Admissible (fun x : Point d ↦ ‖x‖ ^ 2) := by
  simpa only [one_mul] using admissible_scaled_norm_sq d 1 (by norm_num) (by norm_num)

-- With Hessian (1/2)I, the lower bound fails in a nonzero direction.
example : ¬ Admissible (fun x : Point 1 ↦ ‖x‖ ^ 2 / 4) := by
  intro hV
  have hScaled : Admissible (fun x : Point 1 ↦ (1 / 4 : ℝ) * ‖x‖ ^ 2) := by
    simpa only [div_eq_inv_mul, mul_one] using hV
  have he : e ≠ 0 := by
    intro h
    have hcoord := coord_on_line 1
    simp [h] at hcoord
  have hnorm : 0 < ‖e‖ ^ 2 := pow_pos (norm_pos_iff.mpr he) 2
  have hLower := (hScaled.hessian_bounds 0 e).1
  rw [hessian_scaled_norm_sq] at hLower
  have hSmall : (1 / 4 : ℝ) * 2 < 1 := by norm_num
  exact (not_le_of_gt ((mul_lt_iff_lt_one_left hnorm).2 hSmall)) hLower

-- In dimension zero the Hessian condition is vacuous and volume has mass one.
private theorem zeroDimAdmissible : Admissible (fun _ : Point 0 ↦ (0 : ℝ)) where
  smooth := contDiff_const
  value_zero := rfl
  gradient_zero := gradient_fun_const (0 : Point 0) (0 : ℝ)
  hessian_bounds := by
    intro x v
    have hv : v = 0 := by
      ext i
      exact i.elim0
    simp [hv]

example : IsProbabilityMeasure (gibbsMeasure (fun _ : Point 0 ↦ 0)) :=
  zeroDimAdmissible.isProbabilityMeasure_gibbsMeasure

example : gibbsMeasure (fun _ : Point 0 ↦ 0) = Measure.dirac 0 := by
  change (volume : Measure (Point 0)).tilted (fun _ ↦ -(0 : ℝ)) = _
  rw [volume_euclideanSpace_eq_dirac]
  exact tilted_const _ _

example {d : ℕ} {V : Point d → ℝ} (hV : Admissible V) :
    IsProbabilityMeasure (gibbsMeasure V) := hV.isProbabilityMeasure_gibbsMeasure

private def zeroDimClient : OracleAlgorithm Unit 0 0 where
  query := Fin.elim0
  query_measurable i := i.elim0
  output := fun _ ↦ 0
  output_measurable := measurable_const

-- On the one-point space, the same zero-query client works for every admissible potential.
private theorem canSample_zero_zero : CanSample 0 0 := by
  let μ : Measure Unit := Measure.dirac ()
  have hμ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  unfold CanSample
  refine ⟨Unit, inferInstance, μ, hμ, zeroDimClient, ?_⟩
  intro V hV
  have hRun := zeroDimClient.measurable_run _ hV.measurable_firstOrderReply
  refine ⟨hRun, ?_⟩
  have := hV.isProbabilityMeasure_gibbsMeasure
  have : IsProbabilityMeasure (μ.map (zeroDimClient.run (firstOrderReply V))) :=
    ⟨by rw [Measure.map_apply hRun MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hEq : μ.map (zeroDimClient.run (firstOrderReply V)) = gibbsMeasure V := by
    have hzero (x : Point 0) : x = 0 := by
      ext i
      exact i.elim0
    -- Each event is empty or the entire space, so the probability masses agree.
    apply Measure.ext
    intro s _
    by_cases h : (0 : Point 0) ∈ s
    · have hs : s = Set.univ := by
        ext x
        simp [hzero x, h]
      simp [hs]
    · have hs : s = ∅ := by
        ext x
        simp [hzero x, h]
      simp [hs]
  rw [TotalVariationDistance.totalVariationDist_eq_zero_iff.mpr hEq]
  norm_num

example : queryComplexity 0 = 0 := by
  refine le_antisymm ?_ zero_le
  unfold queryComplexity
  simpa using
    (iInf_le (fun q : {q : ℕ // CanSample 0 q} ↦ (q.val : ℕ∞)) ⟨0, canSample_zero_zero⟩)

example (d : ℕ) (h : ∀ q, ¬ CanSample d q) : queryComplexity d = ⊤ := by
  have : IsEmpty {q : ℕ // CanSample d q} := ⟨fun q ↦ h q.val q.property⟩
  simp [queryComplexity]

end

end MathlibExt.Probability.LogConcaveFirstOrderSampling
