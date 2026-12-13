/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.WeightedL1GapRoots
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace WeightedL1GapRootsTest
open Polynomial Polynomial.WeightedApproximation MeasureTheory Set Filter

private def domain (c : ℝ) := Icc (-1) (-c) ∪ Icc c 1
private def line (d : ℝ) : ℝ[X] := X - C d
private def obj (c : ℝ) (p : ℝ[X]) := ∫ x in domain c, |p.eval x|

-- Foucart–Lasserre, p. 3, footnote 2: every root in the closed gap is optimal, not just its centre.
private theorem gap_best {c d : ℝ} (hc : 0 < c) (h1 : c < 1) (hd : d ∈ Icc (-c) c) :
    ∀ p : ℝ[X], p.IsMonicOfDegree 1 → obj c (line d) ≤ obj c p := by
  have md : (line d).IsMonicOfDegree 1 := ⟨natDegree_X_sub_C d, monic_X_sub_C d⟩
  have crit := minimizing_iff_sign_moments (domain c) (isCompact_Icc.union isCompact_Icc)
    (fun _ ↦ 1) continuousOn_const (fun _ _ ↦ zero_lt_one) (line d) md
  suffices moment : ∀ q : ℝ[X], q.degree < (1 : WithBot ℕ) →
      (∫ x in domain c, (if 0 < x - d then 1 else if x - d < 0 then -1 else 0) * q.eval x) = 0 by
    simpa [obj] using crit.mpr (by simpa [line] using moment)
  intro q hq
  have de : q.natDegree = 0 := by
    by_cases qz : q = 0
    · simp [qz]
    · have lt : q.natDegree < 1 := (natDegree_lt_iff_degree_lt qz).mpr hq; omega
  let v := q.coeff 0
  let f (x : ℝ) := (if 0 < x - d then 1 else if x - d < 0 then -1 else 0) * v
  have eql : f =ᵐ[volume.restrict (Icc (-1) (-c))] (fun _ ↦ -v) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      (finite_singleton d).countable.ae_notMem (volume.restrict (Icc (-1) (-c)))] with x hx ne
    have h : x < d := lt_of_le_of_ne (hx.2.trans hd.1) ne
    simp only [f, ite_eq_right (not_lt.mpr (sub_nonpos.mpr h.le)),
      ite_eq_left (sub_neg.mpr h), neg_one_mul]
  have eqr : f =ᵐ[volume.restrict (Icc c 1)] (fun _ ↦ v) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      (finite_singleton d).countable.ae_notMem (volume.restrict (Icc c 1))] with x hx ne
    have h : d < x := lt_of_le_of_ne (hd.2.trans hx.1) (Ne.symm (show x ≠ d from ne))
    simp only [f, ite_eq_left (sub_pos.mpr h), one_mul]
  have il : IntegrableOn f (Icc (-1) (-c)) :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).congr eql.symm
  have ir : IntegrableOn f (Icc c 1) :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).congr eqr.symm
  have dis : Disjoint (Icc (-1 : ℝ) (-c)) (Icc c 1) :=
    Set.disjoint_left.mpr fun x hx hy ↦ by linarith [hx.2, hy.1]
  have E := eq_C_of_natDegree_eq_zero de
  conv_lhs => enter [2, x]; rw [E, eval_C]
  change (∫ x in Icc (-1) (-c) ∪ Icc c 1, f x) = 0
  rw [setIntegral_union dis measurableSet_Icc il ir, integral_congr_ae eql, integral_congr_ae eqr,
    setIntegral_const, setIntegral_const, Real.volume_real_Icc_of_le (by linarith),
    Real.volume_real_Icc_of_le h1.le]
  simp only [smul_eq_mul]; ring

-- In particular both tips are distinct optimal roots for the symmetric gap.
example (c : ℝ) (hc : 0 < c) (h1 : c < 1) :
    line (-c) ≠ line c ∧ ∀ q : ℝ[X], q.IsMonicOfDegree 1 →
      obj c (line (-c)) ≤ obj c q ∧ obj c (line c) ≤ obj c q := by
  constructor
  · intro h; have eq := congrArg (eval 0) h; simp [line] at eq; linarith
  · intro q hq; have le : -c ≤ c := by linarith
    exact ⟨gap_best hc h1 (left_mem_Icc.mpr le) q hq, gap_best hc h1 (right_mem_Icc.mpr le) q hq⟩


-- On one interval a minimizing line with its root strictly inside is unique, even for a weight.
example (w : ℝ → ℝ) (hw : ContinuousOn w (Icc (-1) 1)) (wp : ∀ x ∈ Icc (-1) 1, 0 < w x)
    (best : ∀ q : ℝ[X], q.IsMonicOfDegree 1 →
      (∫ x in Icc (-1) 1, |x| / w x) ≤ ∫ x in Icc (-1) 1, |q.eval x| / w x)
    (q : ℝ[X]) (hq : q.IsMonicOfDegree 1)
    (same : (∫ x in Icc (-1) 1, |q.eval x| / w x) = ∫ x in Icc (-1) 1, |x| / w x) : q = X := by
  let _ : Nonempty (Fin (0 + 1)) := ⟨0⟩
  have dom : (⋃ _ : Fin (0 + 1), Icc (-1 : ℝ) 1) = Icc (-1) 1 := iUnion_const _
  have md : (X : ℝ[X]).IsMonicOfDegree 1 := ⟨natDegree_X, monic_X⟩
  have crit := unique_minimizer_iff_interior_roots (m := 0) (fun _ ↦ -1) (fun _ ↦ 1)
    (fun _ ↦ by norm_num) (fun i j lt ↦ by omega) w (dom.symm ▸ hw) (dom.symm ▸ wp) X md
  simp only [dom, eval_X] at crit
  apply (crit best).mpr ?_ q hq same
  simp [roots_X]

end WeightedL1GapRootsTest
