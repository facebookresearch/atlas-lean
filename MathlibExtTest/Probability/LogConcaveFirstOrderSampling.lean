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

example : partition (fun _ : Point 0 ↦ 0) = 1 := by
  rw [partition_eq, volume_euclideanSpace_eq_dirac]
  simp [gibbsDensity_eq]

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
