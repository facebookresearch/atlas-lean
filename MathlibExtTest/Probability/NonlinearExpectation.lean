/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NonlinearExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Tests for filtration-consistent nonlinear expectations

The linear expectation `X ↦ E[X]` is a filtration-consistent nonlinear expectation, whose
conditional `ℱ`-expectation is the usual conditional expectation, and constant processes are
`ℰ`-martingales for every filtration-consistent nonlinear expectation `ℰ`.
-/

open MeasureTheory MathlibExt.Probability MathlibExt.Probability.NonlinearExpectation
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.NonlinearExpectation

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 m0} {T : ℝ≥0}

private theorem integrable_lpMeas [IsFiniteMeasure P] (X : lpMeas ℝ ℝ (ℱ T) 2 P) :
    Integrable (⇑(X : Lp ℝ 2 P)) P :=
  (Lp.memLp (X : Lp ℝ 2 P)).integrable one_le_two

private theorem integral_mulIndicator (X : lpMeas ℝ ℝ (ℱ T) 2 P) {A : Set Ω}
    (hA : MeasurableSet[ℱ T] A) :
    ∫ ω, (mulIndicator X hA : Lp ℝ 2 P) ω ∂P = ∫ ω in A, (X : Lp ℝ 2 P) ω ∂P := by
  rw [integral_congr_ae (coeFn_mulIndicator X hA), integral_indicator (ℱ.le T A hA)]

-- The conditional expectation `E[X | ℱ_t]`, `t ≤ T`, as a class of `L²(Ω, ℱ_T, P)`.
private noncomputable def condExpLpMeas [IsFiniteMeasure P] (X : lpMeas ℝ ℝ (ℱ T) 2 P)
    {t : ℝ≥0} (htT : t ≤ T) : lpMeas ℝ ℝ (ℱ T) 2 P :=
  ⟨((Lp.memLp (X : Lp ℝ 2 P)).condExp (m := ℱ t) one_le_two).toLp _,
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨_, stronglyMeasurable_condExp.mono (ℱ.mono htT),
        MemLp.coeFn_toLp ((Lp.memLp (X : Lp ℝ 2 P)).condExp (m := ℱ t) one_le_two)⟩⟩

private theorem condExpLpMeas_mem [IsFiniteMeasure P] (X : lpMeas ℝ ℝ (ℱ T) 2 P) {t : ℝ≥0}
    (htT : t ≤ T) : (condExpLpMeas X htT : Lp ℝ 2 P) ∈ lpMeas ℝ ℝ (ℱ t) 2 P :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_, stronglyMeasurable_condExp,
    MemLp.coeFn_toLp ((Lp.memLp (X : Lp ℝ 2 P)).condExp (m := ℱ t) one_le_two)⟩

private theorem coeFn_condExpLpMeas [IsFiniteMeasure P] (X : lpMeas ℝ ℝ (ℱ T) 2 P) {t : ℝ≥0}
    (htT : t ≤ T) : ⇑(condExpLpMeas X htT : Lp ℝ 2 P) =ᵐ[P] P[⇑(X : Lp ℝ 2 P) | ℱ t] :=
  MemLp.coeFn_toLp ((Lp.memLp (X : Lp ℝ 2 P)).condExp (m := ℱ t) one_le_two)

private theorem integral_mulIndicator_condExpLpMeas [IsFiniteMeasure P]
    (X : lpMeas ℝ ℝ (ℱ T) 2 P) {t : ℝ≥0} (htT : t ≤ T) (A : Set Ω) (hA : MeasurableSet[ℱ t] A) :
    ∫ ω, (mulIndicator X (ℱ.mono htT A hA) : Lp ℝ 2 P) ω ∂P =
      ∫ ω, (mulIndicator (condExpLpMeas X htT) (ℱ.mono htT A hA) : Lp ℝ 2 P) ω ∂P := by
  have h1 : ∫ ω in A, (condExpLpMeas X htT : Lp ℝ 2 P) ω ∂P =
      ∫ ω in A, (P[⇑(X : Lp ℝ 2 P) | ℱ t]) ω ∂P :=
    setIntegral_congr_ae (ℱ.le T A (ℱ.mono htT A hA))
      (by filter_upwards [coeFn_condExpLpMeas X htT] with ω hω _; exact hω)
  rw [integral_mulIndicator, integral_mulIndicator, h1,
    setIntegral_condExp (ℱ.le t) (integrable_lpMeas X) hA]

/-- The linear expectation `X ↦ E[X]` is a filtration-consistent nonlinear expectation; its
conditional version on `ℱ_t` is the conditional expectation `E[X | ℱ_t]`. -/
noncomputable def linear [IsProbabilityMeasure P] : FExpectation P ℱ T where
  toFun X := ∫ ω, (X : Lp ℝ 2 P) ω ∂P
  mono' X₁ X₂ h := integral_mono_ae (integrable_lpMeas X₂) (integrable_lpMeas X₁) h
  ae_eq_of_le_of_eq' X₁ X₂ h he := by
    have h0 : ⇑(X₁ : Lp ℝ 2 P) - ⇑(X₂ : Lp ℝ 2 P) =ᵐ[P] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_
        ((integrable_lpMeas X₁).sub (integrable_lpMeas X₂))).mp ?_
      · filter_upwards [h] with ω hω
        simpa using hω
      · simp only [Pi.sub_apply]
        rw [integral_sub (integrable_lpMeas X₁) (integrable_lpMeas X₂)]
        exact sub_eq_zero.mpr he
    filter_upwards [h0] with ω hω
    simpa [sub_eq_zero] using hω
  map_const' c := by
    simp only [const]
    rw [integral_congr_ae (Lp.coeFn_const 2 P c)]
    simp
  consistent' X t htT :=
    ⟨condExpLpMeas X htT, condExpLpMeas_mem X htT, integral_mulIndicator_condExpLpMeas X htT⟩

/-- The conditional `ℱ`-expectation of the linear expectation is the conditional expectation. -/
example [IsProbabilityMeasure P] (X : lpMeas ℝ ℝ (ℱ T) 2 P) {t : ℝ≥0} (htT : t ≤ T) :
    ⇑((linear : FExpectation P ℱ T).condExp X htT : Lp ℝ 2 P) =ᵐ[P]
      P[⇑(X : Lp ℝ 2 P) | ℱ t] := by
  have h := ((linear : FExpectation P ℱ T).ae_eq_condExp_iff X htT
    (condExpLpMeas_mem X htT)).mpr (integral_mulIndicator_condExpLpMeas X htT)
  exact h.symm.trans (coeFn_condExpLpMeas X htT)

/-- Constant processes are `ℰ`-martingales for every filtration-consistent nonlinear expectation
`ℰ`. -/
example [IsProbabilityMeasure P] (ℰ : FExpectation P ℱ T) (c : ℝ) : ℰ.IsMartingale fun _ _ ↦ c := by
  refine ⟨isProgressive_const ℱ c, fun _ _ ↦ memLp_const c, ?_, fun s t hst htT ↦ ?_⟩
  · simp only [lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_ne_top (by simp) (by simp [Real.volume_Ioc])
  · set Y := FExpectation.toLpMeas (P := P) (isProgressive_const ℱ c) htT (memLp_const c)
    have hY : (Y : Lp ℝ 2 P) ∈ lpMeas ℝ ℝ (ℱ s) 2 P :=
      mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨fun _ ↦ c, stronglyMeasurable_const,
        MemLp.coeFn_toLp (memLp_const c)⟩
    have h := (ℰ.ae_eq_condExp_iff Y (hst.trans htT) hY).mpr fun _ _ ↦ rfl
    filter_upwards [h, MemLp.coeFn_toLp (μ := P) (memLp_const c)] with ω hω hc
    rw [← hω]
    exact hc.symm

end MathlibExtTest.Probability.NonlinearExpectation
