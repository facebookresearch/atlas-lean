/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptFiberCross

/-!
# From the tail conditional law to the adaptive covariance bound

The tail conditional law hypothesis implies the adaptive conditional covariance hypothesis
`AdaptCondBBB`.

## i. Overview

`otc_adaptCondBBB_of_tailCondLaw` derives `AdaptCondBBB μ σ f` from `acp_TailCondLaw μ σ f` for
bounded `f`; it is a conditional implication. This file is one step of the OSSS chain for monotonic
measures: `AdaptMConditional` (OSSS from `AdaptStepCovBound`) ← `AdaptDisintegration`
(`AdaptCondBBB` ⇒ `AdaptStepCovBound`) ← `AdaptCondReduction` (`acp_TailCondLaw` ⇒ `AdaptCondBBB`) ←
`TailCondLawConstant` / `CrossMonotone` (`acp_TailCondLaw` for monotonic measures), assembled
unconditionally in `MonotoneOSSSAssembly.osss_monotone_sharp`.

## ii. Key results

- `otc_adaptCondBBB_of_tailCondLaw`: `acp_TailCondLaw` ⇒ `AdaptCondBBB`.

## iii. Table of contents

- A. Reduction

## iv. References

* R. O'Donnell, M. Saks, O. Schramm, R. Servedio, *Every decision tree has an influential variable*,
  FOCS 2005.
* H. Duminil-Copin, A. Raoufi, V. Tassion, *Sharp phase transition for the random-cluster and Potts
  models via decision trees*, Ann. of Math. 189 (2019).
-/

@[expose] public section

open scoped BigOperators ENNReal
open Finset MeasureTheory


namespace StatMech

namespace OSSS

namespace AdaptDisintegration

open OSSS.Monotonic OSSS.Coding OSSS.GrandCoupling OSSS.GrandCouplingAssembly
open StatMech.Probability OSSS.AdaptiveTau OSSS.AdaptMConditional

variable {E : Type*} [Fintype E] [DecidableEq E]

lemma otc_factor_step (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E)
    (f : ConfigSpace E → ℝ) (t : ℕ)
    {G : (Fin n → ℝ) → ℝ} (hGm : Measurable G) {CG : ℝ} (hGC : ∀ U, |G U| ≤ CG) :
    (∫ U, truncInd μ σ f U (t+1) * G U ∂(cube n))
      = ∫ A, acp_truncHead μ σ f t A
          * (∫ B, G (acp_join t A B) ∂(ubfTail n t)) ∂(ubfHead n t) := by
  have := ubf_integral_factor_of_factors (n := n) (t := t)
    (h := fun U => truncInd μ σ f U (t+1)) (h₀ := acp_truncHead μ σ f t)
    (hfac := acp_truncInd_factors μ σ f t)
    (hh₀m := acp_measurable_truncHead μ σ f t)
    (hh₀C := acp_truncHead_le_one μ σ f t)
    (hFm := hGm) (hFC := hGC)
  convert this using 1
  rfl

lemma otc_truncHead_nonneg (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E)
    (f : ConfigSpace E → ℝ) (t : ℕ) (A : {i : Fin n // (i : ℕ) < t} → ℝ) :
    0 ≤ acp_truncHead μ σ f t A := truncInd_nonneg μ σ f _ (t + 1)

lemma otc_delta_eq (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E)
    (f : ConfigSpace E → ℝ) (t : ℕ) :
    (∫ U, truncInd μ σ f U (t+1) ∂(cube n))
      = ∫ A, acp_truncHead μ σ f t A ∂(ubfHead n t) := by
  have h := otc_factor_step μ σ f t (G := fun _ : Fin n → ℝ => (1:ℝ))
    measurable_const (CG := 1) (fun _ => by norm_num)
  simp only [mul_one] at h
  rw [h]
  apply integral_congr_ae; apply Filter.Eventually.of_forall; intro A
  rw [integral_const]
  simp

/-- For measurable `G` with `|G| ≤ 1` and any constant `c`, the difference
`∫ G * truncInd (t+1) - c * ∫ truncInd (t+1)` over the cube disintegrates over the head block as
`∫ A, truncHead A * ((∫ B, G (acp_join t A B)) - c)`. -/
private lemma otc_integral_mul_truncInd_sub (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E)
    (f : ConfigSpace E → ℝ) (t : ℕ)
    {G : (Fin n → ℝ) → ℝ} (hGm : Measurable G) (hG1 : ∀ U, |G U| ≤ 1) (c : ℝ) :
    (∫ U, G U * truncInd μ σ f U (t+1) ∂(cube n)) - c * ∫ U, truncInd μ σ f U (t+1) ∂(cube n)
      = ∫ A, acp_truncHead μ σ f t A
          * ((∫ B, G (acp_join t A B) ∂(ubfTail n t)) - c) ∂(ubfHead n t) := by
  have hjm : Measurable (fun p : ({i : Fin n // (i : ℕ) < t} → ℝ) × ({i : Fin n // ¬ (i : ℕ) < t}
      → ℝ) => G (acp_join t p.1 p.2)) :=
    hGm.comp (ubfSplit n t).symm.measurable
  have hinnerm : Measurable (fun A : {i : Fin n // (i : ℕ) < t} → ℝ =>
      ∫ B, G (acp_join t A B) ∂(ubfTail n t)) :=
    hjm.stronglyMeasurable.integral_prod_right'.measurable
  have hinner : Integrable (fun A => acp_truncHead μ σ f t A
      * ∫ B, G (acp_join t A B) ∂(ubfTail n t)) (ubfHead n t) := by
    refine ContinuousFKG.integrable_of_bdd _
      ((acp_measurable_truncHead μ σ f t).mul hinnerm) (C := 1 * 1) (fun A => ?_)
    rw [abs_mul]
    refine mul_le_mul (acp_truncHead_le_one μ σ f t A) ?_ (abs_nonneg _) (by norm_num)
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := ubfTail n t) (C := 1)
      (Filter.Eventually.of_forall fun B => (Real.norm_eq_abs _).trans_le (hG1 (acp_join t A B)))
  have hconst : Integrable (fun A => acp_truncHead μ σ f t A * c) (ubfHead n t) :=
    (ContinuousFKG.integrable_of_bdd _ (acp_measurable_truncHead μ σ f t)
      (acp_truncHead_le_one μ σ f t)).mul_const c
  simp_rw [mul_comm (G _) (truncInd μ σ f _ (t+1)), mul_sub]
  rw [otc_factor_step μ σ f t hGm hG1, otc_delta_eq μ σ f t, mul_comm c, ← integral_mul_const,
    integral_sub hinner hconst]

lemma otc_diag_component (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E)
    {f : ConfigSpace E → ℝ} (hfC : ∀ ω, |f ω| ≤ 1) (t : ℕ) (e : E) (s : ℕ)
    (hs : ∀ (A : {i : Fin n // (i : ℕ) < t} → ℝ),
        (∫ B, fiberDiag μ σ f e s (acp_join t A B) ∂(ubfTail n t))
          = Lindeberg.mean μ (fun ω => f ω * Lindeberg.coord e ω)) :
    (∫ U, fiberDiag μ σ f e s U * truncInd μ σ f U (t+1) ∂(cube n))
      = Lindeberg.mean μ (fun ω => f ω * Lindeberg.coord e ω)
          * ∫ U, truncInd μ σ f U (t+1) ∂(cube n) := by
  rw [← sub_eq_zero, otc_integral_mul_truncInd_sub μ σ f t (acp_measurable_fiberDiag μ σ e s)
    (acp_fiberDiag_le_one μ σ hfC e s)]
  simp [hs]

lemma otc_cross_component (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E)
    {f : ConfigSpace E → ℝ} (hfC : ∀ ω, |f ω| ≤ 1) (t : ℕ) (e : E) (s₁ s₂ : ℕ)
    (hs : ∀ (A : {i : Fin n // (i : ℕ) < t} → ℝ),
        Lindeberg.mean μ f * Lindeberg.mean μ (Lindeberg.coord e)
          ≤ ∫ B, fiberCross μ σ f e s₁ s₂ (acp_join t A B) ∂(ubfTail n t)) :
    Lindeberg.mean μ f * Lindeberg.mean μ (Lindeberg.coord e)
        * ∫ U, truncInd μ σ f U (t+1) ∂(cube n)
      ≤ ∫ U, fiberCross μ σ f e s₁ s₂ U * truncInd μ σ f U (t+1) ∂(cube n) := by
  rw [← sub_nonneg, otc_integral_mul_truncInd_sub μ σ f t (acp_measurable_fiberCross μ σ e s₁ s₂)
    (acp_fiberCross_le_one μ σ hfC e s₁ s₂)]
  exact integral_nonneg fun A =>
    mul_nonneg (otc_truncHead_nonneg μ σ f t A) (sub_nonneg.mpr (hs A))

/-! ## A. Reduction -/

lemma otc_adaptCondBBB_of_tailCondLaw {μ : ConfigSpace E → ℝ} {n : ℕ} (σ : Fin n ≃ E)
    {f : ConfigSpace E → ℝ} (hfC : ∀ ω, |f ω| ≤ 1) (hTCL : acp_TailCondLaw μ σ f) :
    AdaptCondBBB μ σ f := by
  intro t htn
  set e := (σ : Fin n → E) ⟨t, htn⟩ with he
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact otc_diag_component μ σ hfC t e t (fun A => (hTCL t htn A).1)
  · exact otc_diag_component μ σ hfC t e (t+1) (fun A => (hTCL t htn A).2.1)
  · exact otc_cross_component μ σ hfC t e t (t+1) (fun A => (hTCL t htn A).2.2.1)
  · exact otc_cross_component μ σ hfC t e (t+1) t (fun A => (hTCL t htn A).2.2.2)

end AdaptDisintegration

end OSSS

end StatMech
