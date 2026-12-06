/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import MathlibExt.Analysis.PDE.NoFluxFokkerPlanck

/-! Tests for weak solutions of no-flux Fokker–Planck problems.

* The zero density is a weak solution for every drift field (`isNoFluxWeakSolution_zero`).
* A constant density is a weak solution for the zero drift field on a bounded set of `ℝ⁴`, with
  weak gradient `0` (`isNoFluxWeakSolution_const`).
* The constant `1` with initial density `0` is not a weak solution on the unit ball of `ℝ⁴`
  (`not_isNoFluxWeakSolution_one`), by conservation of mass (`integral_eq_integral_initial`).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev
  (cylinder IsWeakDerivOn MemCSobolev isWeakDerivOn_zero memCSobolev_zero memSobolevOn_zero_order
    sobolevNorm_zero)
open MathlibExt.Analysis.PDE.NoFluxFokkerPlanck

@[expose] public section

namespace MathlibExtTest.Analysis.PDE.NoFluxFokkerPlanck

theorem isNoFluxWeakSolution_zero {n : ℕ} (Ω : Set (E n)) (Tf : ℝ) (σ : Fin n → ℝ)
    (V : ℝ → E n → E n) : IsNoFluxWeakSolution Ω Tf σ V 0 0 := by
  refine ⟨MemLp.zero, memCSobolev_zero 0 Tf Ω, MemLp.zero, 0, fun _ => MemLp.zero,
    ae_of_all _ fun _ _ => isWeakDerivOn_zero Ω _, fun ψ _ t _ => ?_⟩
  simp

private theorem mixedDeriv_single (j : Fin 4) (ψ : E 4 → ℝ) :
    mixedDeriv (Pi.single j 1) ψ = partialDeriv j ψ := by
  fin_cases j <;> simp [mixedDeriv, List.finRange_succ, Pi.single_apply]

private theorem setIntegral_partialDeriv_eq_zero {Ω : Set (E 4)} {ψ : E 4 → ℝ}
    (hψ : IsTestFunctionOn Ω ψ) (j : Fin 4) : ∫ x in Ω, partialDeriv j ψ x = 0 := by
  have hdiff : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hcont : Continuous fun x => fderiv ℝ ψ x (EuclideanSpace.single j 1) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint : Integrable fun x => fderiv ℝ ψ x (EuclideanSpace.single j 1) :=
    hcont.integrable_of_hasCompactSupport (hψ.2.1.fderiv_apply (𝕜 := ℝ) _)
  have hout : ∀ x, x ∉ Ω → partialDeriv j ψ x = 0 := fun x hx => by
    have hx' : x ∉ tsupport ψ := fun h => hx (hψ.2.2 h)
    have h0 : fderiv ℝ ψ x = 0 := by
      by_contra h
      exact hx' (support_fderiv_subset ℝ (Function.mem_support.mpr h))
    simp [partialDeriv, h0]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E 4 => (1 : ℝ)) (g := ψ) (v := EuclideanSpace.single j 1)
    (by simp)
    (by simpa using hint)
    (by simpa using hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1)
    (fun _ _ => differentiableAt_const _) (fun x _ => hdiff x)
  simpa [partialDeriv] using key

theorem isNoFluxWeakSolution_const {Ω : Set (E 4)} (hΩb : Bornology.IsBounded Ω) (Tf : ℝ)
    (σ : Fin 4 → ℝ) (c : ℝ) : IsNoFluxWeakSolution Ω Tf σ 0 (fun _ => c) (fun _ _ => c) := by
  have hΩf : volume Ω < ⊤ := hΩb.measure_lt_top
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩf.ne
  have hQ : volume (cylinder Tf Ω) < ⊤ := by
    rw [cylinder, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top hΩf
  have : IsFiniteMeasure (volume.restrict (cylinder Tf Ω)) := isFiniteMeasure_restrict.2 hQ.ne
  refine ⟨memLp_const c, ⟨fun _ _ => memSobolevOn_zero_order (memLp_const c)
    (locallyIntegrableOn_const c), fun t _ => ?_⟩, memLp_const c, 0, fun _ => MemLp.zero,
    ae_of_all _ fun _ j => ⟨locallyIntegrableOn_const c, locallyIntegrableOn_zero,
      fun ψ hψ => ?_⟩, fun ψ _ t _ => ?_⟩
  · simp only [sub_self]
    simpa using tendsto_const_nhds
  · simp [mixedDeriv_single, integral_const_mul, setIntegral_partialDeriv_eq_zero hψ j]
  · simp

theorem not_isNoFluxWeakSolution_one (σ : Fin 4 → ℝ) (V : ℝ → E 4 → E 4) :
    ¬ IsNoFluxWeakSolution (Metric.ball (0 : E 4) 1) 1 σ V 0 (fun _ _ => 1) := fun h => by
  have key := integral_eq_integral_initial Metric.isBounded_ball measurableSet_ball h
    (t := 0) ⟨le_rfl, zero_le_one⟩
  have hpos : 0 < volume.real (Metric.ball (0 : E 4) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  simp only [Pi.zero_apply, integral_zero, setIntegral_const, smul_eq_mul, mul_one] at key
  linarith

end MathlibExtTest.Analysis.PDE.NoFluxFokkerPlanck
