/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.CylinderSobolev
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.NormNum

/-!
Tests for the Sobolev and Bochner–Sobolev classes on a space-time cylinder: the multi-indices of
order at most `k`, cylinder membership, the zero function in every class, constants in `L^p` as
order-`0` Sobolev functions and time-independent `L^∞`-in-time functions, and the rejection of a
weak-derivative witness that is not locally integrable (`x ↦ 1/x₀` on the unit interval of `ℝ¹`),
which an integral-only definition, with integrals `0` for non-integrable integrands, would not
reject.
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

example (f : E 2 → ℝ) (hf : LocallyIntegrableOn f (Metric.ball 0 1)) :
    IsWeakDerivOn (Metric.ball 0 1) 0 f f :=
  isWeakDerivOn_zero_self hf

example (c : ℝ) : MemSobolevOn 0 3 (Metric.ball (0 : E 2) 1) (fun _ => c) :=
  memSobolevOn_zero_order (memLp_const c) (locallyIntegrableOn_const c)

example (c T : ℝ) : MemLqSobolev ⊤ 0 4 T (Metric.ball (0 : E 2) 1) (fun _ _ => c) :=
  memLqSobolev_top_const (memSobolevOn_zero_order (memLp_const c) (locallyIntegrableOn_const c))

example (c : ℝ) : spatialMean (Metric.ball (0 : E 2) 1) (fun _ => c) = c := by
  have h : 0 < (volume (Metric.ball (0 : E 2) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  simp only [spatialMean, setIntegral_const, smul_eq_mul, Measure.real]
  field_simp

/-! ### A witness that is not locally integrable is rejected -/

/-- `x ↦ 1/x₀` is not locally integrable on the unit ball of `ℝ¹`: near `0` it is `y ↦ 1/y`. -/
theorem not_locallyIntegrableOn_inv_coord :
    ¬ LocallyIntegrableOn (fun x : E 1 => (x 0)⁻¹) (Metric.ball 0 1) := by
  intro h
  have h0 : (0 : E 1) ∈ Metric.ball (0 : E 1) 1 := Metric.mem_ball_self one_pos
  obtain ⟨t, ht, hint⟩ := h 0 h0
  rw [nhdsWithin_eq_nhds.2 (Metric.isOpen_ball.mem_nhds h0)] at ht
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
  have hI : IntegrableOn (fun x : E 1 => (x 0)⁻¹) (Metric.ball 0 ε) := hint.mono_set hball
  let e : E 1 ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hpre : e ⁻¹' Ioo (-ε) ε = Metric.ball 0 ε := by
    ext x
    have hx : e x = x 0 := rfl
    rw [mem_preimage, hx, Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq,
      Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, mem_Ioo, abs_lt]
  have hJ : IntegrableOn (fun y : ℝ => y⁻¹) (Ioo (-ε) ε) := by
    rw [← he.integrableOn_comp_preimage e.measurableEmbedding, hpre]
    exact hI
  have hK : IntervalIntegrable (fun y : ℝ => y⁻¹) volume (-(ε / 2)) (ε / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hJ.mono_set (Ioc_subset_Ioo (by linarith) (by linarith))
  rw [intervalIntegrable_inv_iff] at hK
  rcases hK with hK | hK
  · linarith
  · exact hK (by rw [uIcc_of_le (by linarith)]; constructor <;> linarith)

/-- The constant `1/2` has no weak derivative `x ↦ 1/x₀` on the unit ball of `ℝ¹`. -/
example : ¬ IsWeakDerivOn (Metric.ball (0 : E 1) 1) (Pi.single 0 1) (fun _ => 1 / 2)
    (fun x => (x 0)⁻¹) :=
  fun h => not_locallyIntegrableOn_inv_coord h.2.1

/-- A weak derivative must be locally integrable, so it is never `x ↦ 1/x₀` on the unit ball. -/
example (m : Fin 1 → ℕ) (f : E 1 → ℝ) :
    ¬ IsWeakDerivOn (Metric.ball (0 : E 1) 1) m f (fun x => (x 0)⁻¹) :=
  fun h => not_locallyIntegrableOn_inv_coord h.2.1

/-- Nor is it a weak Laplacian or a weak divergence. -/
example (f : E 1 → ℝ) : ¬ IsWeakLaplacianOn (Metric.ball (0 : E 1) 1) f (fun x => (x 0)⁻¹) :=
  fun h => not_locallyIntegrableOn_inv_coord h.2.1

example (w : Fin 1 → E 1 → ℝ) :
    ¬ IsWeakDivergenceOn (Metric.ball (0 : E 1) 1) w (fun x => (x 0)⁻¹) :=
  fun h => not_locallyIntegrableOn_inv_coord h.2.1

end MathlibExtTest.Analysis.PDE.CylinderSobolev
