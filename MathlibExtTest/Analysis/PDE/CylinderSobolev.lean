/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.CylinderSobolev
import Mathlib.Tactic.NormNum

/-!
Tests for the Sobolev and Bochner–Sobolev classes on a space-time cylinder: the multi-indices of
order at most `k`, cylinder membership, the zero function in every class, and constants in
`L^p` as order-`0` Sobolev functions and time-independent `L^∞`-in-time functions.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.PDE.CylinderSobolev

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev

/-! ### Multi-indices -/

example : (multiIndices 2 0).card = 1 := by decide

example : (multiIndices 2 1).card = 3 := by decide

example : (multiIndices 2 2).card = 6 := by decide

example : (multiIndices 3 2).card = 10 := by decide

example : (fun i : Fin 2 => if i = 0 then 1 else 1) ∈ multiIndices 2 2 := by decide

example : (fun i : Fin 2 => if i = 0 then 2 else 1) ∉ multiIndices 2 2 := by decide

example : multiIndices 2 0 = {0} := multiIndices_zero

/-! ### The cylinder -/

example : ((1 / 2 : ℝ), (0 : E 2)) ∈ cylinder 1 (Metric.ball (0 : E 2) 1) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  simp

example : ((1 : ℝ), (0 : E 2)) ∉ cylinder 1 (Metric.ball (0 : E 2) 1) := by
  rintro ⟨⟨-, h⟩, -⟩
  exact lt_irrefl _ h

/-! ### The zero function -/

example (U : Set (E 2)) : sobolevNorm 5 2 U 0 = 0 := sobolevNorm_zero 5 2 U

example (U : Set (E 2)) : MemSobolevOn 3 2 U 0 := memSobolevOn_zero 3 2 U

example (T : ℝ) (U : Set (E 2)) : MemLqSobolev ⊤ 1 2 T U 0 := memLqSobolev_zero ⊤ 1 2 T U

example (T : ℝ) (U : Set (E 2)) : MemCSobolev 3 T U 0 := memCSobolev_zero 3 T U

example (T : ℝ) (U : Set (E 2)) : MemH1TimeSobolev 1 T U 0 := memH1TimeSobolev_zero 1 T U

example (T : ℝ) (U : Set (E 2)) : dualTimeDerivNorm T U 0 = 0 := dualTimeDerivNorm_zero T U

example (T : ℝ) (U : Set (E 2)) : l2H1Norm T U 0 = 0 := l2H1Norm_zero T U

example (U : Set (E 2)) : HasZeroNormalDerivOn U 0 := hasZeroNormalDerivOn_zero U

example (U : Set (E 2)) : HasZeroNormalComponentOn U 0 := hasZeroNormalComponentOn_zero U

/-! ### Constants -/

instance : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E 2) 1)) :=
  isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

example (f : E 2 → ℝ) : IsWeakDerivOn (Metric.ball 0 1) 0 f f := isWeakDerivOn_zero_self _ f

example (c : ℝ) : MemSobolevOn 0 3 (Metric.ball (0 : E 2) 1) (fun _ => c) :=
  memSobolevOn_zero_order (memLp_const c)

example (c T : ℝ) : MemLqSobolev ⊤ 0 4 T (Metric.ball (0 : E 2) 1) (fun _ _ => c) :=
  memLqSobolev_top_const (memSobolevOn_zero_order (memLp_const c))

example (c : ℝ) : spatialMean (Metric.ball (0 : E 2) 1) (fun _ => c) = c := by
  have h : 0 < (volume (Metric.ball (0 : E 2) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  simp only [spatialMean, setIntegral_const, smul_eq_mul, Measure.real]
  field_simp

end MathlibExtTest.Analysis.PDE.CylinderSobolev
