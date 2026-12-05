/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.ControlTheory.TimeVarying.Transition
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix

/-!
# Variation of constants for time-varying linear systems

For continuous real matrix coefficients, the transition of an invertible fundamental matrix
carries both the initial vector and the forcing to the observation time. Factoring out the
fundamental matrix reduces the integral to the fundamental theorem of calculus. The interval
integral is oriented, so the formula also determines the solution before the initial time.

## Reference

E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Springer, 1998, Appendix C.4, equations (C.24) and (C.26), pp. 487–488
(<https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>).
-/

@[expose] public section

open ControlTheory MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator NNReal

namespace MathlibExt.Analysis.ODE.TimeVaryingVariationOfConstants

variable {n m : ℕ}

/-- **Transition formula with forcing.** For a matrix curve `X`, an input matrix `B`, an input
`u` and initial data `(t₀, x₀)`, this is
$x(t) = X(t)X(t₀)^{-1}x₀ + \int_{t₀}^{t} X(t)X(s)^{-1}B(s)u(s)\,ds$.
The integral is oriented, so reversing the integration bounds changes its sign. The inverse
of a singular matrix is zero and the integral is zero when the integrand is not
interval-integrable. The formula therefore defines a function even without the solution
hypotheses of `variationOfConstants_isSolution`. -/
noncomputable def variationOfConstants (X : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (u : ℝ → Fin m → ℝ) (t₀ : ℝ)
    (x₀ : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  (transition X t t₀).mulVec x₀ + ∫ s in t₀..t, (transition X t s).mulVec ((B s).mulVec (u s))

private theorem hasDerivAt_mulVec {C : ℝ → Matrix (Fin n) (Fin m) ℝ} {v : ℝ → Fin m → ℝ}
    {t : ℝ} {C' : Matrix (Fin n) (Fin m) ℝ} {v' : Fin m → ℝ}
    (hC : HasDerivAt C C' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => (C s).mulVec (v s)) (C'.mulVec (v t) + (C t).mulVec v') t := by
  apply hasDerivAt_pi.mpr
  intro i
  have h (j : Fin m) : HasDerivAt (fun s => C s i j * v s j)
      (C' i j * v t j + C t i j * v' j) t := by
    have hd := (hasDerivAt_pi.mp (hasDerivAt_pi.mp hC i) j).mul (hasDerivAt_pi.mp hv j)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
      (Pi.mul_apply (fun q => C q i j) (fun q => v q j) s).symm)
  have hs := HasDerivAt.sum (u := Finset.univ) (fun j _ => h j)
  have heq : (∑ j : Fin m, fun s => C s i j * v s j) =
      (fun s => ∑ j : Fin m, C s i j * v s j) := by
    funext s
    simp only [Finset.sum_apply]
  rw [heq] at hs
  simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib, add_comm] using hs

private theorem homogeneous_unique {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hA : Continuous A) {f g : ℝ → Fin n → ℝ} (h₀ : f t₀ = g t₀)
    (hf : ∀ t, HasDerivAt f ((A t).mulVec (f t)) t)
    (hg : ∀ t, HasDerivAt g ((A t).mulVec (g t)) t) : f = g := by
  obtain ⟨_, _, _, _, h⟩ :=
    LinearSystemFundamentalMatrixWanted.fundamental_matrix_linear_system A t₀ hA
  obtain ⟨_, _, _, _, unique⟩ := h (f t₀)
  exact (unique f rfl hf).trans (unique g h₀.symm hg).symm

/-- **Independence of the fundamental matrix.** If `X` and `Y` solve the same continuous
homogeneous matrix equation and both are invertible at the starting time `s`, then
`X(t) X(s)⁻¹ = Y(t) Y(s)⁻¹` for every `t`. -/
theorem _root_.ControlTheory.transition_eq_of_fundamental {A X Y : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) (hX : ∀ t, HasDerivAt X (A t * X t) t)
    (hY : ∀ t, HasDerivAt Y (A t * Y t) t) (s t : ℝ)
    (hiX : IsUnit (X s).det) (hiY : IsUnit (Y s).det) : transition X t s = transition Y t s := by
  let _ := Matrix.invertibleOfIsUnitDet (X s) hiX
  let _ := Matrix.invertibleOfIsUnitDet (Y s) hiY
  have h (Z : ℝ → Matrix (Fin n) (Fin n) ℝ) (hZ : ∀ t, HasDerivAt Z (A t * Z t) t)
      (v : Fin n → ℝ) (r : ℝ) :
      HasDerivAt (fun q => (transition Z q s).mulVec v)
        ((A r).mulVec ((transition Z r s).mulVec v)) r := by
    simpa only [Matrix.mulVec_mulVec, Matrix.mulVec_zero, add_zero] using
      hasDerivAt_mulVec (transition_hasDerivAt Z A r s (hZ r)) (hasDerivAt_const r v)
  ext i j
  have hcol := homogeneous_unique hA
    (f := fun q => (transition X q s).mulVec (Pi.single j 1))
    (g := fun q => (transition Y q s).mulVec (Pi.single j 1))
    (by rw [transition_self, transition_self]) (h X hX _) (h Y hY _)
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun (congrFun hcol t) i

/-- **Variation of constants on the real line.** For continuous `A`, `B` and `u`, and any
invertible fundamental matrix `X` of `x' = A(t)x`, `variationOfConstants X B u t₀ x₀`
starts at `x₀` at time `t₀` and is the unique solution of `x' = A(t)x + B(t)u(t)` on the real
line, including times before `t₀`. -/
theorem variationOfConstants_isSolution {A X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {u : ℝ → Fin m → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hu : Continuous u)
    (hX : ∀ t, HasDerivAt X (A t * X t) t) (hi : ∀ t, IsUnit (X t).det)
    (t₀ : ℝ) (x₀ : Fin n → ℝ) :
    let x := variationOfConstants X B u t₀ x₀
    x t₀ = x₀ ∧ (∀ t, HasDerivAt x ((A t).mulVec (x t) + (B t).mulVec (u t)) t) ∧
      ∀ y : ℝ → Fin n → ℝ, y t₀ = x₀ →
        (∀ t, HasDerivAt y ((A t).mulVec (y t) + (B t).mulVec (u t)) t) → y = x := by
  intro x
  let _ := Matrix.invertibleOfIsUnitDet (X t₀) (hi t₀)
  have hx₀ : x t₀ = x₀ := by simp [x, variationOfConstants, transition_self]
  let F : ℝ → Fin n → ℝ := fun s => (X s)⁻¹.mulVec ((B s).mulVec (u s))
  let c := (X t₀)⁻¹.mulVec x₀
  have hXc : Continuous X := continuous_iff_continuousAt.mpr fun t => (hX t).continuousAt
  have hXi : Continuous fun t => (X t)⁻¹ := continuous_iff_continuousAt.mpr fun t =>
    (continuousAt_matrix_inv _
      ((hi t).unit_spec ▸ NormedRing.inverse_continuousAt (hi t).unit)).comp hXc.continuousAt
  have hF : Continuous F := hXi.matrix_mulVec (hB.matrix_mulVec hu)
  have hx (t : ℝ) : x t = (X t).mulVec (c + ∫ s in t₀..t, F s) := by
    let L := (X t).mulVecLin.toContinuousLinearMap
    have hL : (∫ s in t₀..t, L (F s)) = L (∫ s in t₀..t, F s) :=
      L.intervalIntegral_comp_comm (hF.intervalIntegrable t₀ t)
    change (∫ s in t₀..t, (X t).mulVec (F s)) = (X t).mulVec (∫ s in t₀..t, F s) at hL
    calc
      x t = (X t).mulVec c + ∫ s in t₀..t, (X t).mulVec (F s) := by
        simp only [x, variationOfConstants, c, F, transition, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
      _ = _ := by rw [hL, Matrix.mulVec_add]
  have hxd (t : ℝ) : HasDerivAt x ((A t).mulVec (x t) + (B t).mulVec (u t)) t := by
    have hprim := ((hF.integral_hasStrictDerivAt t₀ t).hasDerivAt).const_add c
    have hmul := hasDerivAt_mulVec (hX t) hprim
    have hcancel : (X t).mulVec (F t) = (B t).mulVec (u t) := by
      change (X t).mulVec ((X t)⁻¹.mulVec ((B t).mulVec (u t))) = (B t).mulVec (u t)
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hi t), Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, ← hx t, hcancel] at hmul
    exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => hx q)
  refine ⟨hx₀, hxd, fun y hy₀ hy => ?_⟩
  have hd : (fun t => y t - x t) = (fun _ => (0 : Fin n → ℝ)) := by
    refine homogeneous_unique (t₀ := t₀) hA ?_ (fun t => ?_) (fun t => ?_)
    · exact sub_eq_zero.mpr (hy₀.trans hx₀.symm)
    · apply hasDerivAt_pi.mpr
      intro i
      have h := (hasDerivAt_pi.mp (hy t) i).sub (hasDerivAt_pi.mp (hxd t) i)
      have heq : (fun q => (y q - x q) i) = (fun q => y q i) - (fun q => x q i) := by
        funext q
        simp only [Pi.sub_apply]
      rw [heq]
      simpa only [Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply, add_sub_add_right_eq_sub] using h
    · simp only [Matrix.mulVec_zero]
      exact hasDerivAt_const t _
  exact funext fun t => sub_eq_zero.mp (congrFun hd t)

/-- **Existence for continuous time-varying linear systems.** Every continuous real `A` admits
an invertible fundamental matrix `X` normalized at the initial time `t₀`. For continuous `B`
and `u`, `variationOfConstants X B u t₀ x₀` is the unique solution from any initial vector `x₀`. -/
theorem exists_variationOfConstants (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (u : ℝ → Fin m → ℝ)
    (hA : Continuous A) (hB : Continuous B) (hu : Continuous u) (t₀ : ℝ) :
    ∃ X : ℝ → Matrix (Fin n) (Fin n) ℝ, X t₀ = 1 ∧
      (∀ t, HasDerivAt X (A t * X t) t) ∧ (∀ t, IsUnit (X t).det) ∧
      ∀ x₀ : Fin n → ℝ, let x := variationOfConstants X B u t₀ x₀
        x t₀ = x₀ ∧ (∀ t, HasDerivAt x ((A t).mulVec (x t) + (B t).mulVec (u t)) t) ∧
          ∀ y : ℝ → Fin n → ℝ, y t₀ = x₀ →
            (∀ t, HasDerivAt y ((A t).mulVec (y t) + (B t).mulVec (u t)) t) → y = x := by
  obtain ⟨X, h₀, hd, hi, _⟩ :=
    LinearSystemFundamentalMatrixWanted.fundamental_matrix_linear_system A t₀ hA
  exact ⟨X, h₀, hd, hi, variationOfConstants_isSolution hA hB hu hd hi t₀⟩

private theorem solution_unique_on_Icc {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {w f g : ℝ → Fin n → ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b)) (h₀ : f t₀ = g t₀)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f ((A t).mulVec (f t) + w t) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g ((A t).mulVec (g t) + w t) (Icc a b) t) :
    EqOn f g (Icc a b) := by
  obtain ⟨r, _, hr⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀⟩ hA.norm
  have hLip (t : ℝ) (ht : t ∈ Icc a b) :
      LipschitzOnWith ‖A r‖₊ (fun x => (A t).mulVec x + w t) univ := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    simp only [dist_eq_norm, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
    exact (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right (hr ht) (norm_nonneg _))
  have hleft : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
  have hright : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
  have hl : EqOn f g (Icc a t₀) :=
    ODE_solution_unique_of_mem_Icc_left (fun t ht => hLip t (hleft (Ioc_subset_Icc_self ht)))
      (fun t ht => ((hf t (hleft ht)).mono hleft).continuousWithinAt)
      (fun t ht => ((hf t (hleft (Ioc_subset_Icc_self ht))).mono hleft).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ht)) (fun _ _ => mem_univ _)
      (fun t ht => ((hg t (hleft ht)).mono hleft).continuousWithinAt)
      (fun t ht => ((hg t (hleft (Ioc_subset_Icc_self ht))).mono hleft).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ht)) (fun _ _ => mem_univ _) h₀
  have hr' : EqOn f g (Icc t₀ b) :=
    ODE_solution_unique_of_mem_Icc_right (fun t ht => hLip t (hright (Ico_subset_Icc_self ht)))
      (fun t ht => ((hf t (hright ht)).mono hright).continuousWithinAt)
      (fun t ht => ((hf t (hright (Ico_subset_Icc_self ht))).mono hright).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => mem_univ _)
      (fun t ht => ((hg t (hright ht)).mono hright).continuousWithinAt)
      (fun t ht => ((hg t (hright (Ico_subset_Icc_self ht))).mono hright).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => mem_univ _) h₀
  intro t ht
  rcases le_total t t₀ with h | h
  · exact hl ⟨ht.1, h⟩
  · exact hr' ⟨h, ht.2⟩

/-- **Variation of constants on a compact interval.** Let `A`, `B` and `u` be continuous on
`[a,b]` and let `t₀` belong to that interval. There is an invertible fundamental matrix of the
homogeneous equation on `[a,b]`, normalized at `t₀`. For every `x₀`, `variationOfConstants`
starts at `x₀` and solves `x' = A(t)x + B(t)u(t)` within `[a,b]`, with one-sided derivatives
at the endpoints of a nonsingleton interval. Every other solution from `x₀` agrees on `[a,b]`.
If `a = b`, the derivative conditions within the singleton impose no restriction; only the
initial value constrains the solution there. -/
theorem exists_variationOfConstants_on_Icc (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (u : ℝ → Fin m → ℝ) {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hA : ContinuousOn A (Icc a b))
    (hB : ContinuousOn B (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    ∃ X : ℝ → Matrix (Fin n) (Fin n) ℝ, X t₀ = 1 ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt X (A t * X t) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, IsUnit (X t).det) ∧
      ∀ x₀ : Fin n → ℝ, let x := variationOfConstants X B u t₀ x₀
        x t₀ = x₀ ∧
          (∀ t ∈ Icc a b, HasDerivWithinAt x ((A t).mulVec (x t) + (B t).mulVec (u t))
            (Icc a b) t) ∧
          ∀ y : ℝ → Fin n → ℝ, y t₀ = x₀ →
            (∀ t ∈ Icc a b, HasDerivWithinAt y ((A t).mulVec (y t) + (B t).mulVec (u t))
              (Icc a b) t) → EqOn y x (Icc a b) := by
  let c : ℝ → ℝ := fun t => min (max t a) b
  have hab := ht₀.1.trans ht₀.2
  have hc (t : ℝ) : c t ∈ Icc a b := ⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩
  have hcid (t : ℝ) (ht : t ∈ Icc a b) : c t = t := by
    simp only [c, max_eq_left ht.1, min_eq_left ht.2]
  have hcc : Continuous c := (continuous_id.max continuous_const).min continuous_const
  let Abar := A ∘ c
  let Bbar := B ∘ c
  let ubar := u ∘ c
  obtain ⟨X, hX₀, hX, hi, sol⟩ := exists_variationOfConstants Abar Bbar ubar
    (hA.comp_continuous hcc hc) (hB.comp_continuous hcc hc) (hu.comp_continuous hcc hc) t₀
  refine ⟨X, hX₀, fun t ht => ?_, fun t _ => hi t, fun x₀ => ?_⟩
  · refine hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr fun j => ?_
    have hd := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hX t) i) j
    simpa only [Abar, Function.comp_apply, hcid t ht] using hd.hasDerivWithinAt
  · let x := variationOfConstants X B u t₀ x₀
    let z := variationOfConstants X Bbar ubar t₀ x₀
    obtain ⟨hz₀, hz, _⟩ := sol x₀
    have hzx : EqOn z x (Icc a b) := by
      intro t ht
      unfold z x variationOfConstants
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      simp only [Bbar, ubar, Function.comp_apply, hcid s (uIcc_subset_Icc ht₀ ht hs)]
    have hx₀ : x t₀ = x₀ := (hzx ht₀).symm.trans hz₀
    have hx (t : ℝ) (ht : t ∈ Icc a b) :
        HasDerivWithinAt x ((A t).mulVec (x t) + (B t).mulVec (u t)) (Icc a b) t := by
      have hd := (hz t).hasDerivWithinAt.congr_of_mem hzx.symm ht
      change HasDerivWithinAt x ((Abar t).mulVec (z t) + (Bbar t).mulVec (ubar t)) (Icc a b) t at hd
      rw [hzx ht] at hd
      simpa only [Abar, Bbar, ubar, Function.comp_apply, hcid t ht] using hd
    exact ⟨hx₀, hx, fun y hy₀ hy => solution_unique_on_Icc ht₀ hA (hy₀.trans hx₀.symm) hy hx⟩

/-- **Independence of the fundamental matrix on an interval.** If two matrix solutions of the
same continuous homogeneous equation on `[a,b]` are invertible at `s`, they have the same
transition from `s` to every `t` in `[a,b]`. Only derivatives within the interval are needed. -/
theorem _root_.ControlTheory.transition_eq_of_fundamental_on_Icc
    {A X Y : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hA : ContinuousOn A (Icc a b))
    (hX : ∀ q ∈ Icc a b, HasDerivWithinAt X (A q * X q) (Icc a b) q)
    (hY : ∀ q ∈ Icc a b, HasDerivWithinAt Y (A q * Y q) (Icc a b) q)
    (hiX : IsUnit (X s).det) (hiY : IsUnit (Y s).det) : transition X t s = transition Y t s := by
  let _ := Matrix.invertibleOfIsUnitDet (X s) hiX
  let _ := Matrix.invertibleOfIsUnitDet (Y s) hiY
  have hd (Z : ℝ → Matrix (Fin n) (Fin n) ℝ)
      (hZ : ∀ q ∈ Icc a b, HasDerivWithinAt Z (A q * Z q) (Icc a b) q)
      (v : Fin n → ℝ) (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt (fun q => (transition Z q s).mulVec v)
        ((A r).mulVec ((transition Z r s).mulVec v) + 0) (Icc a b) r := by
    let w := (Z s)⁻¹.mulVec v
    let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Fin n → ℝ :=
      ((Matrix.mulVecBilin ℝ ℝ).flip w).toContinuousLinearMap
    have h := L.hasFDerivAt.comp_hasDerivWithinAt r (hZ r hr)
    change HasDerivWithinAt (fun q => (Z q).mulVec w) ((A r * Z r).mulVec w) (Icc a b) r at h
    simpa only [w, transition, Matrix.mulVec_mulVec, Matrix.mul_assoc, add_zero] using h
  ext i j
  have hcol := solution_unique_on_Icc (w := fun _ => 0) hs hA
    (f := fun q => (transition X q s).mulVec (Pi.single j 1))
    (g := fun q => (transition Y q s).mulVec (Pi.single j 1))
    (by rw [transition_self, transition_self]) (hd X hX _) (hd Y hY _) ht
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hcol i

/-- **Variation of constants for a prescribed fundamental matrix on an interval.** Let `A`,
`B` and `u` be continuous on `[a,b]`, let `t₀` lie in that interval, and let `X` be any
invertible fundamental matrix there. Then `variationOfConstants X B u t₀ x₀` starts at `x₀`
and solves `x' = A(t)x + B(t)u(t)` using derivatives within `[a,b]`. Every other such solution
from `x₀` agrees on the interval. The formula needs no regularity of the input data outside
`[a,b]`, and its integral is oriented even when `t < t₀`. -/
theorem variationOfConstants_isSolution_on_Icc {A X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {u : ℝ → Fin m → ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hA : ContinuousOn A (Icc a b))
    (hB : ContinuousOn B (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (hX : ∀ t ∈ Icc a b, HasDerivWithinAt X (A t * X t) (Icc a b) t)
    (hi : ∀ t ∈ Icc a b, IsUnit (X t).det) (x₀ : Fin n → ℝ) :
    let x := variationOfConstants X B u t₀ x₀
    x t₀ = x₀ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt x ((A t).mulVec (x t) + (B t).mulVec (u t))
        (Icc a b) t) ∧
      ∀ y : ℝ → Fin n → ℝ, y t₀ = x₀ →
        (∀ t ∈ Icc a b, HasDerivWithinAt y ((A t).mulVec (y t) + (B t).mulVec (u t))
          (Icc a b) t) → EqOn y x (Icc a b) := by
  obtain ⟨Y, _, hY, hj, hy⟩ := exists_variationOfConstants_on_Icc A B u ht₀ hA hB hu
  let x := variationOfConstants X B u t₀ x₀
  let y := variationOfConstants Y B u t₀ x₀
  obtain ⟨hy₀, hy', huniq⟩ := hy x₀
  have heq : EqOn x y (Icc a b) := by
    intro t ht
    unfold x y variationOfConstants
    rw [transition_eq_of_fundamental_on_Icc ht₀ ht hA hX hY (hi _ ht₀) (hj _ ht₀)]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' := uIcc_subset_Icc ht₀ ht hs
    change (transition X t s).mulVec ((B s).mulVec (u s)) =
      (transition Y t s).mulVec ((B s).mulVec (u s))
    rw [transition_eq_of_fundamental_on_Icc hs' ht hA hX hY (hi _ hs') (hj _ hs')]
  refine ⟨(heq ht₀).trans hy₀, fun t ht => ?_, fun z hz₀ hz => (huniq z hz₀ hz).trans heq.symm⟩
  have hd := (hy' t ht).congr_of_mem heq ht
  change HasDerivWithinAt x ((A t).mulVec (y t) + (B t).mulVec (u t)) (Icc a b) t at hd
  rw [← heq ht] at hd
  exact hd

/-- **Constant coefficients give the exponential transition.** If `X` solves `X' = M X`
for a constant real matrix `M` and is invertible at `s`, then its transition from `s` to `t`
is `exp ((t - s) • M)`. This also holds for `t < s`. -/
theorem _root_.ControlTheory.transition_eq_exp_of_constant (M : Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (hX : ∀ r, HasDerivAt X (M * X r) r)
    (s t : ℝ) (hi : IsUnit (X s).det) :
    transition X t s = NormedSpace.exp ((t - s) • M) := by
  let Y : ℝ → Matrix (Fin n) (Fin n) ℝ := fun r => NormedSpace.exp ((r - s) • M)
  have hYs : Y s = 1 := by simp [Y]
  have hY (r : ℝ) : HasDerivAt Y (M * Y r) r := by
    have hd := (hasDerivAt_exp_smul_const' M (r - s)).scomp r ((hasDerivAt_id r).sub_const s)
    rw [one_smul] at hd
    exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j
  have hy : IsUnit (Y s).det := by simp [hYs]
  rw [transition_eq_of_fundamental (A := fun _ => M) continuous_const hX hY s t hi hy]
  simp [transition, hYs, Y]

end MathlibExt.Analysis.ODE.TimeVaryingVariationOfConstants
