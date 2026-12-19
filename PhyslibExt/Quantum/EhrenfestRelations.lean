/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import PhyslibExt.Quantum.FiniteState
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.RCLike.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Ehrenfest relations for a particle on the line

## i. Overview

For positive mass and Planck constant, a Schwartz-valued, Fréchet-differentiable
solution of the one-dimensional Schrödinger equation with a real potential of
temperate growth has real, differentiable unnormalized norm, position and
momentum integrals. Their derivatives satisfy the Ehrenfest relations.

## ii. Key results

* `WantedExt.Physics.ehrenfest_relations`: norm conservation and the Ehrenfest
  equations for position and momentum, including the position-operator identity.
  The declaration is exported as the alias `PhyslibExt.Physics.ehrenfest_relations`.

## iii. Table of contents

* Continuous operators on Schwartz functions and their embedding into `L²`.
* Time derivatives of inner products and spatial integration by parts.
* The Ehrenfest relations and their exported alias.

## iv. References

* R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on
  Physics*, Vol. III, New Millennium Edition, California Institute of Technology,
  §20-7 with §7-4, https://www.feynmanlectures.caltech.edu/III_20.html#Ch20-S7.
-/

public section

namespace WantedExt.Physics

open MeasureTheory Quantum.FiniteState

/-- **Ehrenfest relations for a particle on the line, as a statement.**
For positive mass `m` and Planck constant `ℏ`, a Schwartz-valued solution of the
Schrödinger equation for a real smooth potential whose every derivative is polynomially bounded
has real, differentiable unnormalized norm, position and momentum integrals. Their derivatives
are respectively zero, momentum divided by mass, and the integral of the force `-V'` against
the squared modulus of the wavefunction.

`Differentiable ℝ ψ` uses the Fréchet topology of `SchwartzMap ℝ ℂ` itself, and
`Function.HasTemperateGrowth V` includes smoothness and polynomial bounds for every derivative.
The position integral agrees with the expectation of `positionOperator`; physical momentum
uses `ℏ` times `momentumOperator`, with its differentiability domain supplied by Schwartz
regularity. The momentum integral has zero imaginary part, so its real part loses no information.
No normalization or nonzero-state hypothesis is imposed.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, New Millennium Edition, California Institute of Technology, §20-7 with §7-4,
https://www.feynmanlectures.caltech.edu/III_20.html#Ch20-S7. -/
public theorem ehrenfest_relations
    (m ℏ : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (V : ℝ → ℝ) (hV : Function.HasTemperateGrowth V)
    (ψ : ℝ → SchwartzMap ℝ ℂ) (hψ : Differentiable ℝ ψ)
    (hSchrodinger : ∀ t x : ℝ,
      Complex.I * (ℏ : ℂ) * (deriv ψ t) x =
        -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) *
          deriv (deriv (fun y : ℝ => ψ t y)) x + (V x : ℂ) * ψ t x) :
    let N : ℝ → ℝ := fun t => ∫ x : ℝ, ‖ψ t x‖ ^ 2
    let X : ℝ → ℝ := fun t => ∫ x : ℝ, x * ‖ψ t x‖ ^ 2
    let P : ℝ → ℂ := fun t => ∫ x : ℝ, star (ψ t x) *
      ((ℏ : ℂ) * momentumOperator.op
        ⟨(ψ t : ℝ → ℂ), (ψ t).differentiable⟩ x)
    Differentiable ℝ N ∧ Differentiable ℝ X ∧ Differentiable ℝ P ∧
      ∀ t : ℝ,
        (P t).im = 0 ∧
        (∫ x : ℝ, star (ψ t x) * positionOperator.op
          ⟨(ψ t : ℝ → ℂ), Set.mem_univ _⟩ x) = (X t : ℂ) ∧
        HasDerivAt N 0 t ∧
        HasDerivAt X ((P t).re / m) t ∧
        HasDerivAt P (-((∫ x : ℝ, deriv V x * ‖ψ t x‖ ^ 2) : ℝ) : ℂ) t
    := by
      have hℏ_ne : (ℏ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hℏ
      have hIℏ_ne : Complex.I * (ℏ : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero hℏ_ne
      have hVℂ : Function.HasTemperateGrowth (fun x : ℝ => ((V x : ℝ) : ℂ)) :=
        Complex.hasTemperateGrowth_ofReal.comp hV
      have hxℂ : Function.HasTemperateGrowth (fun x : ℝ => ((x : ℝ) : ℂ)) :=
        Complex.hasTemperateGrowth_ofReal.comp Function.HasTemperateGrowth.id'
      set D : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
        SchwartzMap.derivCLM ℂ ℂ with hD
      set Vop : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
        SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => ((V x : ℝ) : ℂ)) with hVop
      set Xop : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
        SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => ((x : ℝ) : ℂ)) with hXop
      set cW : ℂ := -Complex.I * (ℏ : ℂ) with hcW
      set Wop : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
        (SchwartzMap.smulLeftCLM ℂ (fun _ : ℝ => cW)).comp D with hWop
      set L2 : SchwartzMap ℝ ℂ →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
        SchwartzMap.toLpCLM ℂ ℂ 2 volume with hL2
      have hD_apply : ∀ (f : SchwartzMap ℝ ℂ) (x : ℝ), D f x = deriv ⇑f x := by
        intro f x
        rw [hD]
        rfl
      have hVop_apply : ∀ (f : SchwartzMap ℝ ℂ) (x : ℝ),
          Vop f x = (V x : ℂ) * f x := by
        intro f x
        rw [hVop, SchwartzMap.smulLeftCLM_apply_apply hVℂ f x, smul_eq_mul]
      have hXop_apply : ∀ (f : SchwartzMap ℝ ℂ) (x : ℝ),
          Xop f x = (x : ℂ) * f x := by
        intro f x
        rw [hXop, SchwartzMap.smulLeftCLM_apply_apply hxℂ f x, smul_eq_mul]
      have hWop_apply : ∀ (f : SchwartzMap ℝ ℂ) (x : ℝ),
          Wop f x = cW * deriv ⇑f x := by
        intro f x
        rw [hWop, ContinuousLinearMap.comp_apply, hD]
        rw [SchwartzMap.smulLeftCLM_apply_apply
          (Function.HasTemperateGrowth.const cW) _ x, smul_eq_mul]
        rfl
      have hchain : ∀ (L' : SchwartzMap ℝ ℂ →L[ℝ] Lp ℂ 2 (volume : Measure ℝ)) (t : ℝ),
          HasDerivAt (fun t => L' (ψ t)) (L' (deriv ψ t)) t := by
        intro L' t
        have hF : HasFDerivAt ψ (fderiv ℝ ψ t) t := (hψ t).hasFDerivAt
        rw [hasFDerivAt_iff_isLittleOTVS] at hF
        have hbig : (L' ∘ fun x' : ℝ => ψ x' - ψ t - (fderiv ℝ ψ t) (x' - t)) =O[ℝ; nhds t]
            (fun x' : ℝ => ψ x' - ψ t - (fderiv ℝ ψ t) (x' - t)) := L'.isBigOTVS_comp
        have hlit := hbig.trans_isLittleOTVS hF
        have hF2 : HasFDerivAt (⇑L' ∘ ψ) (L' ∘L fderiv ℝ ψ t) t := by
          rw [hasFDerivAt_iff_isLittleOTVS]
          refine hlit.congr_left (fun x' => ?_)
          simp only [Function.comp_apply, map_sub, ContinuousLinearMap.comp_apply]
        have hD := hasFDerivAt_iff_hasDerivAt.mp hF2
        have hder : (L' ∘L fderiv ℝ ψ t) 1 = L' (deriv ψ t) := by
          rw [ContinuousLinearMap.comp_apply]
          rfl
        rw [hder] at hD
        exact hD
      have hU : ∀ t : ℝ, HasDerivAt (fun t => L2 (ψ t)) (L2 (deriv ψ t)) t :=
        fun t => hchain (L2.restrictScalars ℝ) t
      have hXc : ∀ t : ℝ, HasDerivAt (fun t => L2 (Xop (ψ t)))
          (L2 (Xop (deriv ψ t))) t :=
        fun t => hchain ((L2.comp Xop).restrictScalars ℝ) t
      have hWc : ∀ t : ℝ, HasDerivAt (fun t => L2 (Wop (ψ t)))
          (L2 (Wop (deriv ψ t))) t :=
        fun t => hchain ((L2.comp Wop).restrictScalars ℝ) t
      have hL2_toLp : ∀ f : SchwartzMap ℝ ℂ, L2 f = f.toLp 2 volume := by
        intro f
        rw [hL2]
        exact SchwartzMap.toLpCLM_apply
      have hinner : ∀ f g : SchwartzMap ℝ ℂ,
          inner ℂ (L2 f) (L2 g) = ∫ x, inner ℂ (f x) (g x) := by
        intro f g
        rw [hL2_toLp, hL2_toLp]
        exact SchwartzMap.inner_toL2_toL2_eq f g volume
      set conjMul : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
        (ContinuousLinearMap.mul ℝ ℂ).comp RCLike.conjCLE.toContinuousLinearMap with hconjMul
      have hconjMul_apply : ∀ a b : ℂ, conjMul a b = (starRingEnd ℂ) a * b := by
        intro a b
        rw [hconjMul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
        congr 1
      have hbyparts : ∀ f g : SchwartzMap ℝ ℂ,
          ∫ x, (starRingEnd ℂ) (f x) * deriv ⇑g x =
            -∫ x, (starRingEnd ℂ) (deriv ⇑f x) * g x := by
        intro f g
        have h := SchwartzMap.integral_bilinear_deriv_right_eq_neg_left f g conjMul
        simpa only [hconjMul_apply] using h
      set c2 : ℂ := -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) with hc2
      set H : ℝ → SchwartzMap ℝ ℂ := fun t => c2 • D (D (ψ t)) + Vop (ψ t) with hH
      have hH_apply : ∀ t x : ℝ,
          H t x = c2 * deriv (deriv ⇑(ψ t)) x + (V x : ℂ) * ψ t x := by
        intro t x
        have hcoe2 : ⇑(D (ψ t)) = deriv ⇑(ψ t) := funext fun y => hD_apply _ y
        simp only [hH, add_apply, smul_apply, hVop_apply, hD_apply, smul_eq_mul]
        rw [hcoe2]
      have hSchrL2 : ∀ t : ℝ, (Complex.I * (ℏ : ℂ)) • L2 (deriv ψ t) = L2 (H t) := by
        intro t
        rw [← map_smul L2, hL2_toLp, hL2_toLp]
        have hS : (Complex.I * (ℏ : ℂ)) • deriv ψ t = H t := by
          apply SchwartzMap.ext
          intro x
          rw [smul_apply, smul_eq_mul, hH_apply, hc2]
          exact hSchrodinger t x
        rw [hS]
      have hre_eq : ∀ z : ℂ, RCLike.re z = z.re := fun z => rfl
      have hNc : ∀ t : ℝ, HasDerivAt (fun t => inner ℂ (L2 (ψ t)) (L2 (ψ t)))
          (inner ℂ (L2 (ψ t)) (L2 (deriv ψ t)) + inner ℂ (L2 (deriv ψ t)) (L2 (ψ t))) t :=
        fun t => HasDerivAt.inner ℂ (hU t) (hU t)
      have hN_eq : ∀ t : ℝ, (∫ x : ℝ, ‖ψ t x‖ ^ 2) =
          (inner ℂ (L2 (ψ t)) (L2 (ψ t))).re := by
        intro t
        rw [hinner]
        have hpt : ∀ x : ℝ, inner ℂ (ψ t x) (ψ t x) = ((‖ψ t x‖ ^ 2 : ℝ) : ℂ) := by
          intro x
          rw [RCLike.inner_apply, Complex.mul_conj']
          norm_cast
        rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_complex_ofReal,
          Complex.ofReal_re]
      have hVreal : ∀ t : ℝ, ∃ r : ℝ,
          inner ℂ (L2 (ψ t)) (L2 (Vop (ψ t))) = ((r : ℝ) : ℂ) := by
        intro t
        refine ⟨∫ x : ℝ, (V x) * ‖ψ t x‖ ^ 2, ?_⟩
        rw [hinner]
        have hpt : ∀ x : ℝ, inner ℂ (ψ t x) (Vop (ψ t) x) =
            ((((V x) * ‖ψ t x‖ ^ 2 : ℝ)) : ℂ) := by
          intro x
          rw [RCLike.inner_apply, hVop_apply, mul_assoc, Complex.mul_conj']
          norm_cast
        rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_complex_ofReal]
      have hD2real : ∀ t : ℝ, ∃ r : ℝ,
          inner ℂ (L2 (ψ t)) (L2 (D (D (ψ t)))) = ((r : ℝ) : ℂ) := by
        intro t
        refine ⟨-(‖L2 (D (ψ t))‖ ^ 2), ?_⟩
        rw [hinner]
        have h1 : (∫ x, inner ℂ (ψ t x) ((D (D (ψ t))) x)) =
            ∫ x, (starRingEnd ℂ) (ψ t x) * deriv ⇑(D (ψ t)) x := by
          apply integral_congr_ae
          refine Filter.Eventually.of_forall (fun x => ?_)
          dsimp only
          rw [RCLike.inner_apply, hD_apply]
          ring
        rw [h1, hbyparts]
        have h2 : (∫ x, (starRingEnd ℂ) (deriv ⇑(ψ t) x) * (D (ψ t)) x) =
            inner ℂ (L2 (D (ψ t))) (L2 (D (ψ t))) := by
          rw [hinner]
          apply integral_congr_ae
          refine Filter.Eventually.of_forall (fun x => ?_)
          dsimp only
          rw [RCLike.inner_apply, ← hD_apply]
          ring
        rw [h2, inner_self_eq_norm_sq_to_K]
        norm_cast
      have hUU' : ∀ t : ℝ, (Complex.I * (ℏ : ℂ)) * inner ℂ (L2 (ψ t)) (L2 (deriv ψ t)) =
          inner ℂ (L2 (ψ t)) (L2 (H t)) := by
        intro t
        have h := congrArg (inner ℂ (L2 (ψ t))) (hSchrL2 t)
        rw [inner_smul_right] at h
        exact h
      have hUHreal : ∀ t : ℝ, ∃ r : ℝ, inner ℂ (L2 (ψ t)) (L2 (H t)) = ((r : ℝ) : ℂ) := by
        intro t
        obtain ⟨rV, hrV⟩ := hVreal t
        obtain ⟨rD, hrD⟩ := hD2real t
        refine ⟨-(ℏ ^ 2 / (2 * m)) * rD + rV, ?_⟩
        have hL2H : L2 (H t) = c2 • L2 (D (D (ψ t))) + L2 (Vop (ψ t)) := by
          simp only [hH, map_add, map_smul]
        rw [hL2H, inner_add_right, inner_smul_right, hrV, hrD, hc2]
        push_cast
        ring
      have hNderiv0 : ∀ t : ℝ, (inner ℂ (L2 (ψ t)) (L2 (deriv ψ t)) +
          inner ℂ (L2 (deriv ψ t)) (L2 (ψ t))).re = 0 := by
        intro t
        obtain ⟨rH, hrH⟩ := hUHreal t
        have h1 := hUU' t
        rw [hrH] at h1
        have hre : (inner ℂ (L2 (ψ t)) (L2 (deriv ψ t))).re = 0 := by
          have him : ((Complex.I * (ℏ : ℂ)) * inner ℂ (L2 (ψ t)) (L2 (deriv ψ t))).im =
              (((rH : ℝ) : ℂ)).im := by rw [h1]
          rw [Complex.mul_im] at him
          have e1 : (Complex.I * (ℏ : ℂ)).re = 0 := by simp [Complex.mul_re]
          have e2 : (Complex.I * (ℏ : ℂ)).im = ℏ := by simp [Complex.mul_im]
          have e3 : (((rH : ℝ) : ℂ)).im = 0 := Complex.ofReal_im rH
          rw [e1, e2, e3, zero_mul, zero_add] at him
          exact (mul_eq_zero.mp him).resolve_left (ne_of_gt hℏ)
        have hsymm := inner_re_symm (𝕜 := ℂ) (L2 (deriv ψ t)) (L2 (ψ t))
        rw [hre_eq, hre_eq] at hsymm
        rw [Complex.add_re, hre, hsymm, hre, zero_add]
      have hreCLM : ∀ z : ℂ, RCLike.reCLM z = z.re := by
        intro z
        rw [RCLike.reCLM_apply]
        exact hre_eq z
      have hNderiv : ∀ t : ℝ, HasDerivAt (fun t => ∫ x : ℝ, ‖ψ t x‖ ^ 2) 0 t := by
        intro t
        have hrc : HasFDerivAt (RCLike.reCLM (K := ℂ) ∘ fun t => inner ℂ (L2 (ψ t)) (L2 (ψ t)))
            (RCLike.reCLM ∘L ContinuousLinearMap.toSpanSingleton ℝ
              (inner ℂ (L2 (ψ t)) (L2 (deriv ψ t)) + inner ℂ (L2 (deriv ψ t)) (L2 (ψ t)))) t :=
          HasFDerivAt.comp t RCLike.reCLM.hasFDerivAt (hNc t).hasFDerivAt
        have hrd := hrc.hasDerivAt
        rw [ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply_one, hreCLM] at hrd
        rw [hNderiv0 t] at hrd
        refine hrd.congr_of_eventuallyEq ?_
        refine Filter.Eventually.of_forall (fun t' => ?_)
        change (∫ x : ℝ, ‖ψ t' x‖ ^ 2) = RCLike.reCLM (inner ℂ (L2 (ψ t')) (L2 (ψ t')))
        rw [hreCLM]
        exact hN_eq t'
      have hN_diff : Differentiable ℝ (fun t => ∫ x : ℝ, ‖ψ t x‖ ^ 2) :=
        fun t => (hNderiv t).differentiableAt
      have hXc_curve : ∀ t : ℝ, HasDerivAt (fun t => inner ℂ (L2 (ψ t)) (L2 (Xop (ψ t))))
          (inner ℂ (L2 (ψ t)) (L2 (Xop (deriv ψ t))) +
            inner ℂ (L2 (deriv ψ t)) (L2 (Xop (ψ t)))) t :=
        fun t => HasDerivAt.inner ℂ (hU t) (hXc t)
      have hX_eq : ∀ t : ℝ, (∫ x : ℝ, x * ‖ψ t x‖ ^ 2) =
          (inner ℂ (L2 (ψ t)) (L2 (Xop (ψ t)))).re := by
        intro t
        rw [hinner]
        have hpt : ∀ x : ℝ, inner ℂ (ψ t x) (Xop (ψ t) x) = (((x * ‖ψ t x‖ ^ 2 : ℝ)) : ℂ) := by
          intro x
          rw [RCLike.inner_apply, hXop_apply, mul_assoc, Complex.mul_conj']
          norm_cast
        rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_complex_ofReal,
          Complex.ofReal_re]
      have hpos : ∀ t : ℝ, (∫ x : ℝ, star (ψ t x) * positionOperator.op
            ⟨(ψ t : ℝ → ℂ), Set.mem_univ _⟩ x) =
          (((∫ x : ℝ, x * ‖ψ t x‖ ^ 2) : ℝ) : ℂ) := by
        intro t
        have hpt : ∀ x : ℝ, star (ψ t x) * positionOperator.op
            ⟨(ψ t : ℝ → ℂ), Set.mem_univ _⟩ x = (((x * ‖ψ t x‖ ^ 2 : ℝ)) : ℂ) := by
          intro x
          change star (ψ t x) * (↑x * ψ t x) = _
          rw [RCLike.star_def]
          have e : (starRingEnd ℂ) (ψ t x) * (↑x * ψ t x) =
              ↑x * ((starRingEnd ℂ) (ψ t x) * ψ t x) := by ring
          rw [e, Complex.conj_mul']
          norm_cast
        rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_complex_ofReal]
      have hP_eq : ∀ t : ℝ, (∫ x : ℝ, star (ψ t x) *
            ((ℏ : ℂ) * momentumOperator.op ⟨(ψ t : ℝ → ℂ), (ψ t).differentiable⟩ x)) =
          inner ℂ (L2 (ψ t)) (L2 (Wop (ψ t))) := by
        intro t
        rw [hinner]
        apply integral_congr_ae
        refine Filter.Eventually.of_forall (fun x => ?_)
        dsimp only
        change star (ψ t x) * (↑ℏ * (-Complex.I * deriv ⇑(ψ t) x)) = inner ℂ (ψ t x) (Wop (ψ t) x)
        rw [RCLike.inner_apply, hWop_apply, RCLike.star_def]
        rw [hcW]
        ring
      have hPc_curve : ∀ t : ℝ, HasDerivAt (fun t => inner ℂ (L2 (ψ t)) (L2 (Wop (ψ t))))
          (inner ℂ (L2 (ψ t)) (L2 (Wop (deriv ψ t))) +
            inner ℂ (L2 (deriv ψ t)) (L2 (Wop (ψ t)))) t :=
        fun t => HasDerivAt.inner ℂ (hU t) (hWc t)
      have hP_diff : Differentiable ℝ (fun t => ∫ x : ℝ, star (ψ t x) *
          ((ℏ : ℂ) * momentumOperator.op ⟨(ψ t : ℝ → ℂ), (ψ t).differentiable⟩ x)) := by
        have hU' : Differentiable ℝ (fun t => L2 (ψ t)) := fun t => (hU t).differentiableAt
        have hW' : Differentiable ℝ (fun t => L2 (Wop (ψ t))) := fun t => (hWc t).differentiableAt
        have h := hU'.inner ℂ hW'
        have hfeq : (fun t => ∫ x : ℝ, star (ψ t x) *
            ((ℏ : ℂ) * momentumOperator.op ⟨(ψ t : ℝ → ℂ), (ψ t).differentiable⟩ x)) =
            (fun t => inner ℂ (L2 (ψ t)) (L2 (Wop (ψ t)))) := funext fun t => hP_eq t
        rw [hfeq]
        exact h
      have hWop_smul : ∀ f : SchwartzMap ℝ ℂ, Wop f = cW • D f := by
        intro f
        apply SchwartzMap.ext
        intro x
        rw [hWop_apply, smul_apply, smul_eq_mul, hD_apply]
      have hPW : ∀ t : ℝ, inner ℂ (L2 (ψ t)) (L2 (Wop (ψ t))) =
          cW * inner ℂ (L2 (ψ t)) (L2 (D (ψ t))) := by
        intro t
        rw [hWop_smul, map_smul, inner_smul_right]
      have hPim : ∀ t : ℝ, (∫ x : ℝ, star (ψ t x) *
          ((ℏ : ℂ) * momentumOperator.op ⟨(ψ t : ℝ → ℂ), (ψ t).differentiable⟩ x)).im = 0 := by
        intro t
        rw [hP_eq t, hPW]
        have hw : inner ℂ (L2 (ψ t)) (L2 (D (ψ t))) +
            (starRingEnd ℂ) (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))) = 0 := by
          have e1 : inner ℂ (L2 (ψ t)) (L2 (D (ψ t))) =
              ∫ x, (starRingEnd ℂ) (ψ t x) * deriv ⇑(ψ t) x := by
            rw [hinner]
            apply integral_congr_ae
            refine Filter.Eventually.of_forall (fun x => ?_)
            dsimp only
            rw [RCLike.inner_apply, hD_apply]
            ring
          have e2 : (starRingEnd ℂ) (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))) =
              ∫ x, (starRingEnd ℂ) (deriv ⇑(ψ t) x) * ψ t x := by
            rw [hinner, ← integral_conj]
            apply integral_congr_ae
            refine Filter.Eventually.of_forall (fun x => ?_)
            dsimp only
            simp only [RCLike.inner_apply, hD_apply, map_mul, starRingEnd_self_apply]
          rw [e2, e1]
          have hbp := hbyparts (ψ t) (ψ t)
          linear_combination hbp
        have hwre : (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))).re = 0 := by
          have h2r : (inner ℂ (L2 (ψ t)) (L2 (D (ψ t))) +
              (starRingEnd ℂ) (inner ℂ (L2 (ψ t)) (L2 (D (ψ t))))).re = ((0 : ℂ)).re := by
            rw [hw]
          rw [Complex.add_re] at h2r
          have hc : ((starRingEnd ℂ) (inner ℂ (L2 (ψ t)) (L2 (D (ψ t))))).re =
              (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))).re := by
            rw [← hre_eq, ← hre_eq]
            exact RCLike.conj_re _
          rw [hc] at h2r
          have h00 : ((0 : ℂ)).re = 0 := rfl
          rw [h00] at h2r
          linarith
        have e1 : (-Complex.I * (ℏ : ℂ)).re = 0 := by simp [Complex.mul_re]
        have e2 : (-Complex.I * (ℏ : ℂ)).im = -ℏ := by simp [Complex.mul_im]
        rw [hcW, Complex.mul_im, e1, e2, hwre, zero_mul, mul_zero, add_zero]
      have hSchrS : ∀ t : ℝ, (Complex.I * (ℏ : ℂ)) • deriv ψ t = H t := by
        intro t
        apply SchwartzMap.ext
        intro x
        rw [smul_apply, smul_eq_mul, hH_apply, hc2]
        exact hSchrodinger t x
      have hXop_deriv : ∀ (f : SchwartzMap ℝ ℂ) (x0 : ℝ),
          deriv ⇑(Xop f) x0 = f x0 + ↑x0 * deriv ⇑f x0 := by
        intro f x0
        have ha : HasDerivAt (fun x : ℝ => ((x : ℝ) : ℂ)) 1 x0 := by
          have h1 : HasDerivAt (fun x : ℝ => x) 1 x0 := hasDerivAt_id x0
          have h := h1.ofReal_comp
          simpa using h
        have hb : HasDerivAt ⇑f (deriv ⇑f x0) x0 := (f.differentiable x0).hasDerivAt
        have hmul := ha.mul hb
        have htr : HasDerivAt ⇑(Xop f) (1 * f x0 + ↑x0 * deriv ⇑f x0) x0 := by
          refine hmul.congr_of_eventuallyEq ?_
          refine Filter.Eventually.of_forall (fun x => ?_)
          exact hXop_apply f x
        have hd := htr.deriv
        rw [hd, one_mul]
      have hDXop : ∀ f : SchwartzMap ℝ ℂ, D (Xop f) = f + Xop (D f) := by
        intro f
        apply SchwartzMap.ext
        intro x
        rw [hD_apply, hXop_deriv, add_apply, hXop_apply, hD_apply]
      have hr1 : ∀ t : ℝ, ∃ r1 : ℝ,
          inner ℂ (L2 (Xop (D (ψ t)))) (L2 (D (ψ t))) = ((r1 : ℝ) : ℂ) := by
        intro t
        refine ⟨∫ x : ℝ, x * ‖(D (ψ t)) x‖ ^ 2, ?_⟩
        rw [hinner]
        have hpt : ∀ x : ℝ, inner ℂ ((Xop (D (ψ t))) x) ((D (ψ t)) x) =
            (((x * ‖(D (ψ t)) x‖ ^ 2 : ℝ)) : ℂ) := by
          intro x
          rw [RCLike.inner_apply, hXop_apply]
          have hc : (starRingEnd ℂ) (↑x * (D (ψ t)) x) =
              ↑x * (starRingEnd ℂ) ((D (ψ t)) x) := by
            rw [map_mul]
            congr 1
            exact RCLike.conj_ofReal x
          rw [hc, mul_left_comm, Complex.mul_conj']
          norm_cast
        rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_complex_ofReal]
      have hXkey : ∀ t : ℝ, (inner ℂ (L2 (ψ t)) (L2 (Xop (D (D (ψ t))))) -
          inner ℂ (L2 (D (D (ψ t)))) (L2 (Xop (ψ t)))) =
          (starRingEnd ℂ) (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))) -
            inner ℂ (L2 (ψ t)) (L2 (D (ψ t))) := by
        intro t
        have eAint : inner ℂ (L2 (ψ t)) (L2 (Xop (D (D (ψ t))))) =
            ∫ x, (starRingEnd ℂ) (ψ t x) * (↑x * deriv (deriv ⇑(ψ t)) x) := by
          rw [hinner]
          apply integral_congr_ae
          refine Filter.Eventually.of_forall (fun x => ?_)
          dsimp only
          have hcoe2 : ⇑(D (ψ t)) = deriv ⇑(ψ t) := funext fun y => hD_apply _ y
          simp only [RCLike.inner_apply, hXop_apply, hD_apply, hcoe2]
          ring
        have eBint : inner ℂ (L2 (D (D (ψ t)))) (L2 (Xop (ψ t))) =
            ∫ x, (starRingEnd ℂ) (deriv (deriv ⇑(ψ t)) x) * (↑x * ψ t x) := by
          rw [hinner]
          apply integral_congr_ae
          refine Filter.Eventually.of_forall (fun x => ?_)
          dsimp only
          have hcoe2 : ⇑(D (ψ t)) = deriv ⇑(ψ t) := funext fun y => hD_apply _ y
          simp only [RCLike.inner_apply, hXop_apply, hD_apply, hcoe2]
          ring
        have eBp1 : (∫ x, (starRingEnd ℂ) (ψ t x) * (↑x * deriv (deriv ⇑(ψ t)) x)) =
            -inner ℂ (L2 (D (Xop (ψ t)))) (L2 (D (ψ t))) := by
          have hbp := hbyparts (Xop (ψ t)) (D (ψ t))
          have eL : (∫ x, (starRingEnd ℂ) (ψ t x) * (↑x * deriv (deriv ⇑(ψ t)) x)) =
              ∫ x, (starRingEnd ℂ) ((Xop (ψ t)) x) * deriv ⇑(D (ψ t)) x := by
            apply integral_congr_ae
            refine Filter.Eventually.of_forall (fun x => ?_)
            dsimp only
            have hcoe2 : ⇑(D (ψ t)) = deriv ⇑(ψ t) := funext fun y => hD_apply _ y
            have hcx : (starRingEnd ℂ) ((Xop (ψ t)) x) = ↑x * (starRingEnd ℂ) (ψ t x) := by
              rw [hXop_apply, map_mul]
              congr 1
              exact RCLike.conj_ofReal x
            simp only [hcx, hcoe2]
            ring
          have eR : (∫ x, inner ℂ ((D (Xop (ψ t))) x) ((D (ψ t)) x)) =
              ∫ x, (starRingEnd ℂ) (deriv ⇑(Xop (ψ t)) x) * (D (ψ t)) x := by
            apply integral_congr_ae
            refine Filter.Eventually.of_forall (fun x => ?_)
            dsimp only
            simp only [RCLike.inner_apply, hD_apply]
            ring
          rw [eL, hinner, eR]
          exact hbp
        have eBp2 : (∫ x, (starRingEnd ℂ) (deriv (deriv ⇑(ψ t)) x) * (↑x * ψ t x)) =
            -inner ℂ (L2 (D (ψ t))) (L2 (D (Xop (ψ t)))) := by
          have hbp := hbyparts (D (ψ t)) (Xop (ψ t))
          have eL : (∫ x, (starRingEnd ℂ) (deriv ⇑(D (ψ t)) x) * (Xop (ψ t)) x) =
              ∫ x, (starRingEnd ℂ) (deriv (deriv ⇑(ψ t)) x) * (↑x * ψ t x) := by
            apply integral_congr_ae
            refine Filter.Eventually.of_forall (fun x => ?_)
            dsimp only
            have hcoe2 : ⇑(D (ψ t)) = deriv ⇑(ψ t) := funext fun y => hD_apply _ y
            simp only [hXop_apply, hcoe2]
          have eR : (∫ x, inner ℂ ((D (ψ t)) x) ((D (Xop (ψ t))) x)) =
              ∫ x, (starRingEnd ℂ) ((D (ψ t)) x) * deriv ⇑(Xop (ψ t)) x := by
            apply integral_congr_ae
            refine Filter.Eventually.of_forall (fun x => ?_)
            dsimp only
            simp only [RCLike.inner_apply, hD_apply]
            ring
          rw [hinner, eR, hbp, eL, neg_neg]
        have eSplit1 : inner ℂ (L2 (D (Xop (ψ t)))) (L2 (D (ψ t))) =
            inner ℂ (L2 (ψ t)) (L2 (D (ψ t))) +
              inner ℂ (L2 (Xop (D (ψ t)))) (L2 (D (ψ t))) := by
          have hS := hDXop (ψ t)
          rw [hS, map_add, inner_add_left]
        have eSplit2 : inner ℂ (L2 (D (ψ t))) (L2 (D (Xop (ψ t)))) =
            (starRingEnd ℂ) (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))) +
              inner ℂ (L2 (Xop (D (ψ t)))) (L2 (D (ψ t))) := by
          have hS := hDXop (ψ t)
          obtain ⟨r1, hr1⟩ := hr1 t
          rw [hS, map_add, inner_add_right]
          have g1 : inner ℂ (L2 (D (ψ t))) (L2 (ψ t)) =
              (starRingEnd ℂ) (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))) :=
            (inner_conj_symm (𝕜 := ℂ) _ _).symm
          have g2 : inner ℂ (L2 (D (ψ t))) (L2 (Xop (D (ψ t)))) =
              inner ℂ (L2 (Xop (D (ψ t)))) (L2 (D (ψ t))) := by
            have g := (inner_conj_symm (𝕜 := ℂ) (L2 (D (ψ t))) (L2 (Xop (D (ψ t))))).symm
            rw [g]
            have hc1 : (starRingEnd ℂ) (inner ℂ (L2 (Xop (D (ψ t)))) (L2 (D (ψ t)))) =
                inner ℂ (L2 (Xop (D (ψ t)))) (L2 (D (ψ t))) := by
              rw [hr1]
              exact RCLike.conj_ofReal r1
            rw [hc1]
          rw [g1, g2]
        rw [eAint, eBint, eBp1, eBp2, eSplit1, eSplit2]
        ring
      have him_eq : ∀ z : ℂ, RCLike.im z = z.im := fun z => rfl
      have hXV : ∀ t : ℝ, ∃ r : ℝ, inner ℂ (L2 (ψ t)) (L2 (Xop (Vop (ψ t)))) = ((r : ℝ) : ℂ) ∧
          inner ℂ (L2 (Vop (ψ t))) (L2 (Xop (ψ t))) = ((r : ℝ) : ℂ) := by
        intro t
        refine ⟨∫ x : ℝ, x * ((V x) * ‖ψ t x‖ ^ 2), ?_, ?_⟩
        · rw [hinner]
          have hpt : ∀ x : ℝ, inner ℂ (ψ t x) ((Xop (Vop (ψ t))) x) =
              (((x * ((V x) * ‖ψ t x‖ ^ 2) : ℝ)) : ℂ) := by
            intro x
            rw [RCLike.inner_apply, hXop_apply, hVop_apply]
            have e : (↑x * (↑(V x) * ψ t x)) * (starRingEnd ℂ) (ψ t x) =
                ↑x * (↑(V x) * ((ψ t x) * (starRingEnd ℂ) (ψ t x))) := by ring
            rw [e, Complex.mul_conj']
            norm_cast
          rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_complex_ofReal]
        · rw [hinner]
          have hpt : ∀ x : ℝ, inner ℂ ((Vop (ψ t)) x) ((Xop (ψ t)) x) =
              (((x * ((V x) * ‖ψ t x‖ ^ 2) : ℝ)) : ℂ) := by
            intro x
            rw [RCLike.inner_apply, hXop_apply, hVop_apply]
            have hc : (starRingEnd ℂ) (↑(V x) * ψ t x) =
                ↑(V x) * (starRingEnd ℂ) (ψ t x) := by
              rw [map_mul]
              congr 1
              exact RCLike.conj_ofReal (V x)
            rw [hc]
            have e : (↑x * ψ t x) * (↑(V x) * (starRingEnd ℂ) (ψ t x)) =
                ↑x * (↑(V x) * ((ψ t x) * (starRingEnd ℂ) (ψ t x))) := by ring
            rw [e, Complex.mul_conj']
            norm_cast
          rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_complex_ofReal]
      have hPrev : ∀ t : ℝ, (inner ℂ (L2 (ψ t)) (L2 (Wop (ψ t)))).re =
          ℏ * (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))).im := by
        intro t
        rw [hPW, hcW]
        have e1 : (-Complex.I * (ℏ : ℂ)).re = 0 := by simp [Complex.mul_re]
        have e2 : (-Complex.I * (ℏ : ℂ)).im = -ℏ := by simp [Complex.mul_im]
        rw [Complex.mul_re, e1, e2]
        ring
      have hXderiv : ∀ t : ℝ, HasDerivAt (fun t => ∫ x : ℝ, x * ‖ψ t x‖ ^ 2)
          ((inner ℂ (L2 (ψ t)) (L2 (Wop (ψ t)))).re / m) t := by
        intro t
        have eXU' : (Complex.I * (ℏ : ℂ)) • L2 (Xop (deriv ψ t)) = L2 (Xop (H t)) := by
          have hS := hSchrS t
          have e : (Complex.I * (ℏ : ℂ)) • Xop (deriv ψ t) = Xop (H t) := by
            rw [← map_smul Xop, hS]
          rw [← map_smul L2, e]
        have eXopH : Xop (H t) = c2 • Xop (D (D (ψ t))) + Xop (Vop (ψ t)) := by
          simp only [hH, map_add, map_smul]
        have eTerm1 : inner ℂ (L2 (ψ t)) (L2 (Xop (H t))) =
            c2 * inner ℂ (L2 (ψ t)) (L2 (Xop (D (D (ψ t))))) +
              inner ℂ (L2 (ψ t)) (L2 (Xop (Vop (ψ t)))) := by
          rw [eXopH, map_add, map_smul, inner_add_right, inner_smul_right]
        have eTerm2 : inner ℂ (L2 (H t)) (L2 (Xop (ψ t))) =
            c2 * inner ℂ (L2 (D (D (ψ t)))) (L2 (Xop (ψ t))) +
              inner ℂ (L2 (Vop (ψ t))) (L2 (Xop (ψ t))) := by
          have hL2H : L2 (H t) = c2 • L2 (D (D (ψ t))) + L2 (Vop (ψ t)) := by
            simp only [hH, map_add, map_smul]
          rw [hL2H, inner_add_left]
          have hc2 : (starRingEnd ℂ) c2 = c2 := by
            rw [hc2, map_neg]
            congr 1
            exact RCLike.conj_ofReal _
          rw [inner_smul_left, hc2]
        have eT2 : (Complex.I * (ℏ : ℂ)) * inner ℂ (L2 (deriv ψ t)) (L2 (Xop (ψ t))) =
            -inner ℂ (L2 (H t)) (L2 (Xop (ψ t))) := by
          have h := congrArg (fun z => inner ℂ z (L2 (Xop (ψ t)))) (hSchrL2 t)
          rw [inner_smul_left] at h
          have hcI : (starRingEnd ℂ) (Complex.I * (ℏ : ℂ)) = -(Complex.I * (ℏ : ℂ)) := by
            rw [map_mul]
            have eI : (starRingEnd ℂ) Complex.I = -Complex.I := RCLike.conj_I
            have eh : (starRingEnd ℂ) (ℏ : ℂ) = (ℏ : ℂ) := RCLike.conj_ofReal ℏ
            rw [eI, eh]
            ring
          rw [hcI] at h
          linear_combination -h
        have eXc' : (Complex.I * (ℏ : ℂ)) *
            (inner ℂ (L2 (ψ t)) (L2 (Xop (deriv ψ t))) +
              inner ℂ (L2 (deriv ψ t)) (L2 (Xop (ψ t)))) =
            c2 * ((starRingEnd ℂ) (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))) -
              inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))) := by
          have t1 : (Complex.I * (ℏ : ℂ)) * inner ℂ (L2 (ψ t)) (L2 (Xop (deriv ψ t))) =
              c2 * inner ℂ (L2 (ψ t)) (L2 (Xop (D (D (ψ t))))) +
                inner ℂ (L2 (ψ t)) (L2 (Xop (Vop (ψ t)))) := by
            rw [← inner_smul_right, eXU', eTerm1]
          obtain ⟨rXV, hrXV1, hrXV2⟩ := hXV t
          rw [mul_add, t1, eT2, eTerm2, hrXV1, hrXV2]
          linear_combination c2 * (hXkey t)
        have hIre : (Complex.I * (ℏ : ℂ)).re = 0 := by simp [Complex.mul_re]
        have hIim : (Complex.I * (ℏ : ℂ)).im = ℏ := by simp [Complex.mul_im]
        have hc2re : c2.re = -(ℏ ^ 2 / (2 * m)) := by
          rw [hc2, Complex.neg_re, Complex.ofReal_re]
        have hc2im : c2.im = 0 := by
          rw [hc2, Complex.neg_im, Complex.ofReal_im, neg_zero]
        have hcwre : ((starRingEnd ℂ) (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))) -
            inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))).re = 0 := by
          rw [Complex.sub_re]
          have hc : ((starRingEnd ℂ) (inner ℂ (L2 (ψ t)) (L2 (D (ψ t))))).re =
              (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))).re := by
            rw [← hre_eq, ← hre_eq]
            exact RCLike.conj_re _
          rw [hc, sub_self]
        have hcwim : ((starRingEnd ℂ) (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))) -
            inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))).im =
            -2 * (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))).im := by
          rw [Complex.sub_im]
          have hc : ((starRingEnd ℂ) (inner ℂ (L2 (ψ t)) (L2 (D (ψ t))))).im =
              -(inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))).im := by
            rw [← him_eq, ← him_eq]
            exact RCLike.conj_im _
          rw [hc]
          ring
        have hmain : ℏ * (inner ℂ (L2 (ψ t)) (L2 (Xop (deriv ψ t))) +
            inner ℂ (L2 (deriv ψ t)) (L2 (Xop (ψ t)))).re =
            2 * (ℏ^2/(2*m)) * (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))).im := by
          have h1 : ((Complex.I * (ℏ : ℂ)) *
              (inner ℂ (L2 (ψ t)) (L2 (Xop (deriv ψ t))) +
                inner ℂ (L2 (deriv ψ t)) (L2 (Xop (ψ t))))).im =
              ℏ * (inner ℂ (L2 (ψ t)) (L2 (Xop (deriv ψ t))) +
                inner ℂ (L2 (deriv ψ t)) (L2 (Xop (ψ t)))).re := by
            rw [Complex.mul_im, hIre, hIim, zero_mul, zero_add]
          have h2 : (c2 * ((starRingEnd ℂ) (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))) -
              inner ℂ (L2 (ψ t)) (L2 (D (ψ t))))).im =
              2 * (ℏ^2/(2*m)) * (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))).im := by
            rw [Complex.mul_im, hc2re, hc2im, hcwre, hcwim]
            ring
          rw [eXc'] at h1
          rw [h2] at h1
          exact h1.symm
        have hval : (inner ℂ (L2 (ψ t)) (L2 (Xop (deriv ψ t))) +
            inner ℂ (L2 (deriv ψ t)) (L2 (Xop (ψ t)))).re =
            (inner ℂ (L2 (ψ t)) (L2 (Wop (ψ t)))).re / m := by
          have hm0 : m ≠ 0 := ne_of_gt hm
          have hℏ0 : ℏ ≠ 0 := ne_of_gt hℏ
          rw [hPrev t]
          have key : (inner ℂ (L2 (ψ t)) (L2 (Xop (deriv ψ t))) +
              inner ℂ (L2 (deriv ψ t)) (L2 (Xop (ψ t)))).re * m =
              ℏ * (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))).im := by
            have hfrac : m * (2 * (ℏ^2/(2*m))) = ℏ^2 := by
              have hm2 : (2 : ℝ) * m ≠ 0 := mul_ne_zero two_ne_zero hm0
              field_simp
            have h' : ℏ * ((inner ℂ (L2 (ψ t)) (L2 (Xop (deriv ψ t))) +
                inner ℂ (L2 (deriv ψ t)) (L2 (Xop (ψ t)))).re * m) =
                ℏ * (ℏ * (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))).im) := by
              calc ℏ * ((inner ℂ (L2 (ψ t)) (L2 (Xop (deriv ψ t))) +
                  inner ℂ (L2 (deriv ψ t)) (L2 (Xop (ψ t)))).re * m)
                  = m * (ℏ * (inner ℂ (L2 (ψ t)) (L2 (Xop (deriv ψ t))) +
                    inner ℂ (L2 (deriv ψ t)) (L2 (Xop (ψ t)))).re) := by ring
              _ = m * (2 * (ℏ^2/(2*m)) * (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))).im) := by
                    rw [hmain]
              _ = (m * (2 * (ℏ^2/(2*m)))) *
                    (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))).im := by ring
              _ = ℏ^2 * (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))).im := by rw [hfrac]
              _ = ℏ * (ℏ * (inner ℂ (L2 (ψ t)) (L2 (D (ψ t)))).im) := by ring
            exact mul_left_cancel₀ hℏ0 h'
          rw [eq_div_iff_mul_eq hm0]
          exact key
        have hrc : HasFDerivAt (RCLike.reCLM (K := ℂ) ∘
            fun t => inner ℂ (L2 (ψ t)) (L2 (Xop (ψ t))))
            (RCLike.reCLM ∘L ContinuousLinearMap.toSpanSingleton ℝ
              (inner ℂ (L2 (ψ t)) (L2 (Xop (deriv ψ t))) +
                inner ℂ (L2 (deriv ψ t)) (L2 (Xop (ψ t))))) t :=
          HasFDerivAt.comp t RCLike.reCLM.hasFDerivAt (hXc_curve t).hasFDerivAt
        have hrd := hrc.hasDerivAt
        rw [ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply_one, hreCLM] at hrd
        rw [hval] at hrd
        refine hrd.congr_of_eventuallyEq ?_
        refine Filter.Eventually.of_forall (fun t' => ?_)
        change (∫ x : ℝ, x * ‖ψ t' x‖ ^ 2) =
          RCLike.reCLM (inner ℂ (L2 (ψ t')) (L2 (Xop (ψ t'))))
        rw [hreCLM]
        exact hX_eq t'
      have hX_diff : Differentiable ℝ (fun t => ∫ x : ℝ, x * ‖ψ t x‖ ^ 2) :=
        fun t => (hXderiv t).differentiableAt
      have hVop_deriv : ∀ (f : SchwartzMap ℝ ℂ) (x0 : ℝ),
          deriv ⇑(Vop f) x0 = ↑(deriv V x0) * f x0 + (V x0 : ℂ) * deriv ⇑f x0 := by
        intro f x0
        have hVdiff : DifferentiableAt ℝ V x0 := hV.1.differentiable (by simp) x0
        have ha : HasDerivAt (fun x : ℝ => ((V x : ℝ) : ℂ)) ((deriv V x0 : ℝ) : ℂ) x0 :=
          hVdiff.hasDerivAt.ofReal_comp
        have hb : HasDerivAt ⇑f (deriv ⇑f x0) x0 := (f.differentiable x0).hasDerivAt
        have hmul := ha.mul hb
        have htr : HasDerivAt ⇑(Vop f)
            (↑(deriv V x0) * f x0 + (V x0 : ℂ) * deriv ⇑f x0) x0 := by
          refine hmul.congr_of_eventuallyEq ?_
          refine Filter.Eventually.of_forall (fun x => ?_)
          exact hVop_apply f x
        exact htr.deriv
      set S1 : ℝ → SchwartzMap ℝ ℂ := fun t => D (Vop (ψ t)) - Vop (D (ψ t)) with hS1
      have hS1pt : ∀ t x : ℝ, S1 t x = ↑(deriv V x) * ψ t x := by
        intro t x
        simp only [hS1, sub_apply, hD_apply, hVop_deriv, hVop_apply]
        ring
      have hB : ∀ t : ℝ, inner ℂ (L2 (ψ t)) (L2 (S1 t)) =
          (((∫ x : ℝ, deriv V x * ‖ψ t x‖ ^ 2 : ℝ)) : ℂ) := by
        intro t
        rw [hinner]
        have hpt : ∀ x : ℝ, inner ℂ (ψ t x) (S1 t x) =
            (((deriv V x * ‖ψ t x‖ ^ 2 : ℝ)) : ℂ) := by
          intro x
          rw [RCLike.inner_apply, hS1pt]
          have e : (↑(deriv V x) * ψ t x) * (starRingEnd ℂ) (ψ t x) =
              ↑(deriv V x) * ((ψ t x) * (starRingEnd ℂ) (ψ t x)) := by ring
          rw [e, Complex.mul_conj']
          norm_cast
        rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_complex_ofReal]
      have hAD0 : ∀ t : ℝ, inner ℂ (L2 (ψ t)) (L2 (D (D (D (ψ t))))) -
          inner ℂ (L2 (D (D (ψ t)))) (L2 (D (ψ t))) = 0 := by
        intro t
        have eAD : inner ℂ (L2 (ψ t)) (L2 (D (D (D (ψ t))))) =
            -((starRingEnd ℂ) (inner ℂ (L2 (D (D (ψ t)))) (L2 (D (ψ t))))) := by
          have eAint : inner ℂ (L2 (ψ t)) (L2 (D (D (D (ψ t))))) =
              ∫ x, (starRingEnd ℂ) (ψ t x) * deriv (deriv (deriv ⇑(ψ t))) x := by
            rw [hinner]
            apply integral_congr_ae
            refine Filter.Eventually.of_forall (fun x => ?_)
            dsimp only
            have hcoe2 : ⇑(D (ψ t)) = deriv ⇑(ψ t) := funext fun y => hD_apply _ y
            have hcoe3 : ⇑(D (D (ψ t))) = deriv ⇑(D (ψ t)) := funext fun y => hD_apply _ y
            simp only [RCLike.inner_apply, hD_apply, hcoe2, hcoe3]
            ring
          have eDint : inner ℂ (L2 (D (D (ψ t)))) (L2 (D (ψ t))) =
              ∫ x, (starRingEnd ℂ) (deriv (deriv ⇑(ψ t)) x) * deriv ⇑(ψ t) x := by
            rw [hinner]
            apply integral_congr_ae
            refine Filter.Eventually.of_forall (fun x => ?_)
            dsimp only
            have hcoe2 : ⇑(D (ψ t)) = deriv ⇑(ψ t) := funext fun y => hD_apply _ y
            simp only [RCLike.inner_apply, hD_apply, hcoe2]
            ring
          have eConj : (starRingEnd ℂ) (inner ℂ (L2 (D (D (ψ t)))) (L2 (D (ψ t)))) =
              ∫ x, (starRingEnd ℂ) (deriv ⇑(ψ t) x) * deriv (deriv ⇑(ψ t)) x := by
            rw [eDint, ← integral_conj]
            apply integral_congr_ae
            refine Filter.Eventually.of_forall (fun x => ?_)
            dsimp only
            rw [map_mul]
            have hc : (starRingEnd ℂ) ((starRingEnd ℂ) (deriv (deriv ⇑(ψ t)) x)) =
                deriv (deriv ⇑(ψ t)) x := starRingEnd_self_apply _
            rw [hc]
            ring
          have hbp := hbyparts (ψ t) (D (D (ψ t)))
          have hbpL : (∫ x, (starRingEnd ℂ) ((ψ t) x) * deriv ⇑(D (D (ψ t))) x) =
              ∫ x, (starRingEnd ℂ) (ψ t x) * deriv (deriv (deriv ⇑(ψ t))) x := by
            apply integral_congr_ae
            refine Filter.Eventually.of_forall (fun x => ?_)
            dsimp only
            have hcoe3 : ⇑(D (D (ψ t))) = deriv ⇑(D (ψ t)) := funext fun y => hD_apply _ y
            have hcoe2 : ⇑(D (ψ t)) = deriv ⇑(ψ t) := funext fun y => hD_apply _ y
            simp only [hcoe3, hcoe2]
          have hbpR : (∫ x, (starRingEnd ℂ) (deriv ⇑(ψ t) x) * (D (D (ψ t))) x) =
              ∫ x, (starRingEnd ℂ) (deriv ⇑(ψ t) x) * deriv (deriv ⇑(ψ t)) x := by
            apply integral_congr_ae
            refine Filter.Eventually.of_forall (fun x => ?_)
            dsimp only
            have hcoe2 : ⇑(D (ψ t)) = deriv ⇑(ψ t) := funext fun y => hD_apply _ y
            simp only [hD_apply, hcoe2]
          rw [eAint, eConj, ← hbpL, ← hbpR]
          exact hbp
        have eD0 : inner ℂ (L2 (D (D (ψ t)))) (L2 (D (ψ t))) +
            (starRingEnd ℂ) (inner ℂ (L2 (D (D (ψ t)))) (L2 (D (ψ t)))) = 0 := by
          have e1 : inner ℂ (L2 (D (D (ψ t)))) (L2 (D (ψ t))) =
              ∫ x, (starRingEnd ℂ) (deriv (deriv ⇑(ψ t)) x) * deriv ⇑(ψ t) x := by
            rw [hinner]
            apply integral_congr_ae
            refine Filter.Eventually.of_forall (fun x => ?_)
            dsimp only
            have hcoe2 : ⇑(D (ψ t)) = deriv ⇑(ψ t) := funext fun y => hD_apply _ y
            simp only [RCLike.inner_apply, hD_apply, hcoe2]
            ring
          have e2 : (starRingEnd ℂ) (inner ℂ (L2 (D (D (ψ t)))) (L2 (D (ψ t)))) =
              ∫ x, (starRingEnd ℂ) (deriv ⇑(ψ t) x) * deriv (deriv ⇑(ψ t)) x := by
            rw [e1, ← integral_conj]
            apply integral_congr_ae
            refine Filter.Eventually.of_forall (fun x => ?_)
            dsimp only
            rw [map_mul]
            have hc : (starRingEnd ℂ) ((starRingEnd ℂ) (deriv (deriv ⇑(ψ t)) x)) =
                deriv (deriv ⇑(ψ t)) x := starRingEnd_self_apply _
            rw [hc]
            ring
          have f1 : (∫ x, (starRingEnd ℂ) (deriv (deriv ⇑(ψ t)) x) * deriv ⇑(ψ t) x) =
              ∫ x, (starRingEnd ℂ) (deriv ⇑(D (ψ t)) x) * (D (ψ t)) x := by
            apply integral_congr_ae
            refine Filter.Eventually.of_forall (fun x => ?_)
            dsimp only
            have hcoe2 : ⇑(D (ψ t)) = deriv ⇑(ψ t) := funext fun y => hD_apply _ y
            simp only [← hD_apply, ← hcoe2]
          have f2 : (∫ x, (starRingEnd ℂ) (deriv ⇑(ψ t) x) * deriv (deriv ⇑(ψ t)) x) =
              ∫ x, (starRingEnd ℂ) ((D (ψ t)) x) * deriv ⇑(D (ψ t)) x := by
            apply integral_congr_ae
            refine Filter.Eventually.of_forall (fun x => ?_)
            dsimp only
            have hcoe2 : ⇑(D (ψ t)) = deriv ⇑(ψ t) := funext fun y => hD_apply _ y
            simp only [← hD_apply, ← hcoe2]
          rw [e2, e1, f1, f2]
          have hbp := hbyparts (D (ψ t)) (D (ψ t))
          linear_combination hbp
        linear_combination eAD - eD0
      have hCE : ∀ t : ℝ, inner ℂ (L2 (ψ t)) (L2 (Vop (D (ψ t)))) =
          inner ℂ (L2 (Vop (ψ t))) (L2 (D (ψ t))) := by
        intro t
        rw [hinner, hinner]
        apply integral_congr_ae
        refine Filter.Eventually.of_forall (fun x => ?_)
        dsimp only
        rw [RCLike.inner_apply, RCLike.inner_apply, hVop_apply, hVop_apply]
        have hc : (starRingEnd ℂ) (↑(V x) * ψ t x) =
            ↑(V x) * (starRingEnd ℂ) (ψ t x) := by
          rw [map_mul]
          congr 1
          exact RCLike.conj_ofReal (V x)
        rw [hc]
        ring
      have hPderiv : ∀ t : ℝ, HasDerivAt (fun t => ∫ x : ℝ, star (ψ t x) *
          ((ℏ : ℂ) * momentumOperator.op ⟨(ψ t : ℝ → ℂ), (ψ t).differentiable⟩ x))
          (-((∫ x : ℝ, deriv V x * ‖ψ t x‖ ^ 2 : ℝ) : ℂ)) t := by
        intro t
        have hHt : H t = c2 • D (D (ψ t)) + Vop (ψ t) := by simp only [hH]
        have hDV : D (Vop (ψ t)) = S1 t + Vop (D (ψ t)) := by simp only [hS1, sub_add_cancel]
        have eWopH : Wop (H t) = cW • (c2 • D (D (D (ψ t))) + (S1 t + Vop (D (ψ t)))) := by
          rw [hWop_smul, hHt, map_add, map_smul, hDV]
        have eW'H : (Complex.I * (ℏ : ℂ)) • L2 (Wop (deriv ψ t)) = L2 (Wop (H t)) := by
          have hS := hSchrS t
          have e : (Complex.I * (ℏ : ℂ)) • Wop (deriv ψ t) = Wop (H t) := by
            rw [← map_smul Wop, hS]
          rw [← map_smul L2, e]
        have eT1 : inner ℂ (L2 (ψ t)) ((Complex.I * (ℏ : ℂ)) • L2 (Wop (deriv ψ t))) =
            cW * (c2 * inner ℂ (L2 (ψ t)) (L2 (D (D (D (ψ t))))) +
              (inner ℂ (L2 (ψ t)) (L2 (S1 t)) +
                inner ℂ (L2 (ψ t)) (L2 (Vop (D (ψ t)))))) := by
          rw [eW'H, eWopH]
          simp only [map_smul, map_add, inner_smul_right, inner_add_right]
        have eT2a : (Complex.I * (ℏ : ℂ)) * inner ℂ (L2 (deriv ψ t)) (L2 (Wop (ψ t))) =
            -inner ℂ (L2 (H t)) (L2 (Wop (ψ t))) := by
          have h := congrArg (fun z => inner ℂ z (L2 (Wop (ψ t)))) (hSchrL2 t)
          rw [inner_smul_left] at h
          have hcI : (starRingEnd ℂ) (Complex.I * (ℏ : ℂ)) = -(Complex.I * (ℏ : ℂ)) := by
            rw [map_mul]
            have eI : (starRingEnd ℂ) Complex.I = -Complex.I := RCLike.conj_I
            have eh : (starRingEnd ℂ) (ℏ : ℂ) = (ℏ : ℂ) := RCLike.conj_ofReal ℏ
            rw [eI, eh]
            ring
          rw [hcI] at h
          linear_combination -h
        have eWopψ : L2 (Wop (ψ t)) = cW • L2 (D (ψ t)) := by
          rw [hWop_smul, map_smul]
        have eSplitHW : inner ℂ (L2 (H t)) (L2 (Wop (ψ t))) =
            c2 * cW * inner ℂ (L2 (D (D (ψ t)))) (L2 (D (ψ t))) +
              cW * inner ℂ (L2 (Vop (ψ t))) (L2 (D (ψ t))) := by
          have hL2H : L2 (H t) = c2 • L2 (D (D (ψ t))) + L2 (Vop (ψ t)) := by
            simp only [hH, map_add, map_smul]
          rw [hL2H, eWopψ]
          simp only [inner_add_left, inner_smul_left, inner_smul_right]
          have hc2 : (starRingEnd ℂ) c2 = c2 := by
            rw [hc2, map_neg]
            congr 1
            exact RCLike.conj_ofReal _
          rw [hc2]
          ring
        have eP'mul : (Complex.I * (ℏ : ℂ)) *
            (inner ℂ (L2 (ψ t)) (L2 (Wop (deriv ψ t))) +
              inner ℂ (L2 (deriv ψ t)) (L2 (Wop (ψ t)))) =
            cW * (((∫ x : ℝ, deriv V x * ‖ψ t x‖ ^ 2 : ℝ)) : ℂ) := by
          have hB' := hB t
          have hAD0' := hAD0 t
          have hCE0 : inner ℂ (L2 (ψ t)) (L2 (Vop (D (ψ t)))) -
              inner ℂ (L2 (Vop (ψ t))) (L2 (D (ψ t))) = 0 := sub_eq_zero.mpr (hCE t)
          have t1 : (Complex.I * (ℏ : ℂ)) * inner ℂ (L2 (ψ t)) (L2 (Wop (deriv ψ t))) =
              cW * (c2 * inner ℂ (L2 (ψ t)) (L2 (D (D (D (ψ t))))) +
                (inner ℂ (L2 (ψ t)) (L2 (S1 t)) +
                  inner ℂ (L2 (ψ t)) (L2 (Vop (D (ψ t)))))) := by
            rw [← inner_smul_right]
            exact eT1
          rw [mul_add, t1, eT2a, eSplitHW, hB']
          linear_combination (cW * c2) * hAD0' + cW * hCE0
        have hP'val : inner ℂ (L2 (ψ t)) (L2 (Wop (deriv ψ t))) +
            inner ℂ (L2 (deriv ψ t)) (L2 (Wop (ψ t))) =
            -(((∫ x : ℝ, deriv V x * ‖ψ t x‖ ^ 2 : ℝ)) : ℂ) := by
          have h0 : (Complex.I * (ℏ : ℂ)) *
              ((inner ℂ (L2 (ψ t)) (L2 (Wop (deriv ψ t))) +
                inner ℂ (L2 (deriv ψ t)) (L2 (Wop (ψ t)))) +
                (((∫ x : ℝ, deriv V x * ‖ψ t x‖ ^ 2 : ℝ)) : ℂ)) = 0 := by
            rw [mul_add, eP'mul, hcW]
            ring
          have hz := (mul_eq_zero.mp h0).resolve_left hIℏ_ne
          exact eq_neg_iff_add_eq_zero.mpr hz
        have hPc := hPc_curve t
        rw [hP'val] at hPc
        refine hPc.congr_of_eventuallyEq ?_
        refine Filter.Eventually.of_forall (fun t' => ?_)
        exact hP_eq t'
      refine ⟨hN_diff, hX_diff, hP_diff, fun t => ?_⟩
      refine ⟨hPim t, hpos t, hNderiv t, ?_, ?_⟩
      · have h := hXderiv t
        rw [← hP_eq t] at h
        exact h
      · exact hPderiv t

end WantedExt.Physics

namespace PhyslibExt.Physics

export WantedExt.Physics (ehrenfest_relations)

end PhyslibExt.Physics
