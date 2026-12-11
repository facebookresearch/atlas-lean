/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhyslibExt.ClassicalMechanics.ScalarField.EnergyCurrent
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


/-!
# Energy balance for a real scalar field on a finite interval

## i. Overview

The canonical time-translation current of a jointly `C²` real scalar field satisfying
`φ_tt - c² φ_xx + ω₀² φ = 0` on an open neighborhood of `I × [a, b]` has the quadratic
energy density and flux. Its divergence vanishes, and the derivative of the interval energy
is the incoming flux at the left endpoint minus the outgoing flux at the right endpoint.
The general result assumes `a < b` and that `I` is open, with arbitrary real `c` and `ω₀`.
The frozen theorem retains the source's order-connectedness of `I` and positivity of `c`
and follows from the general result.

## ii. Key results

- `PhyslibExt.ClassicalMechanics.ScalarFieldEnergyBalance.scalar_field_energy_balance_of_isOpen`:
  current formulas, local conservation, and finite-interval energy balance on an open time set.
- `PhyslibExt.Physics.scalar_field_energy_balance`: the frozen statement, which keeps the
  source's order-connectedness of `I` and `c > 0`; it is derived from
  `PhyslibExt.ClassicalMechanics.ScalarFieldEnergyBalance.scalar_field_energy_balance_of_isOpen`.

## iii. Table of contents

The private helpers in `PhyslibExt.ClassicalMechanics.ScalarFieldEnergyBalance` are
`PhyslibExt.ClassicalMechanics.ScalarFieldEnergyBalance.lagrangian_partials` and
`PhyslibExt.ClassicalMechanics.ScalarFieldEnergyBalance.current_formulas` for the current,
`PhyslibExt.ClassicalMechanics.ScalarFieldEnergyBalance.mixed_partials` and
`PhyslibExt.ClassicalMechanics.ScalarFieldEnergyBalance.polynomial_divergence`
for local conservation,
and `PhyslibExt.ClassicalMechanics.ScalarFieldEnergyBalance.slice_time`,
`PhyslibExt.ClassicalMechanics.ScalarFieldEnergyBalance.slice_space`, and
`PhyslibExt.ClassicalMechanics.ScalarFieldEnergyBalance.integrated_balance` for the interval law.

## iv. References

Source: David Tong, *Classical Field Theory*, §1.1.1, Eqs. (1.10)–(1.15);
§1.3.2, Eqs. (1.43)–(1.47); §1.3.1, Eqs. (1.34)–(1.35),
https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html.
The finite-interval balance is the one-dimensional specialization of the finite-volume flux law
(1.35) for this energy current.
-/

public section

open Set
open PhyslibExt.ClassicalMechanics.ScalarField

namespace PhyslibExt.ClassicalMechanics.ScalarFieldEnergyBalance

private lemma lagrangian_partials (c ω : ℝ) (z : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ × ℝ =>
      (z.2.1 ^ 2 - c ^ 2 * z.2.2 ^ 2 - ω ^ 2 * z.1 ^ 2) / 2) z (0, 1, 0) = z.2.1 ∧
    fderiv ℝ (fun z : ℝ × ℝ × ℝ =>
      (z.2.1 ^ 2 - c ^ 2 * z.2.2 ^ 2 - ω ^ 2 * z.1 ^ 2) / 2) z (0, 0, 1) = -(c ^ 2) * z.2.2 := by
  have h := (((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).fst.pow 2).sub
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).snd.pow 2).const_mul (c ^ 2))).sub
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).pow 2 |>.const_mul (ω ^ 2))
  simp only [div_eq_mul_inv]
  have hL := h.mul_const ((2 : ℝ)⁻¹)
  simp only [Pi.sub_apply] at hL
  rw [hL.fderiv]
  simp; ring


private lemma current_formulas (c ω : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (timeTranslationCurrent φ (fun z =>
      (z.2.1 ^ 2 - c ^ 2 * z.2.2 ^ 2 - ω ^ 2 * z.1 ^ 2) / 2) p).1 =
        (fderiv ℝ φ p (1, 0) ^ 2 + c ^ 2 * fderiv ℝ φ p (0, 1) ^ 2 + ω ^ 2 * φ p ^ 2) / 2 ∧
    (timeTranslationCurrent φ (fun z =>
      (z.2.1 ^ 2 - c ^ 2 * z.2.2 ^ 2 - ω ^ 2 * z.1 ^ 2) / 2) p).2 =
        -(c ^ 2) * fderiv ℝ φ p (1, 0) * fderiv ℝ φ p (0, 1) := by
  dsimp only [timeTranslationCurrent]
  rw [(lagrangian_partials c ω (φ p, fderiv ℝ φ p (1, 0), fderiv ℝ φ p (0, 1))).1,
    (lagrangian_partials c ω (φ p, fderiv ℝ φ p (1, 0), fderiv ℝ φ p (0, 1))).2]
  constructor <;> ring

private lemma mixed_partials (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hφ : ContDiffAt ℝ 2 φ p) :
    fderiv ℝ (fun q => fderiv ℝ φ q (0, 1)) p (1, 0) =
      fderiv ℝ (fun q => fderiv ℝ φ q (1, 0)) p (0, 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using (hφ.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)

private lemma polynomial_divergence (c ω : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hφ : ContDiffAt ℝ 2 φ p)
    (hEL : fderiv ℝ (fun q => fderiv ℝ φ q (1, 0)) p (1, 0) -
      c ^ 2 * fderiv ℝ (fun q => fderiv ℝ φ q (0, 1)) p (0, 1) + ω ^ 2 * φ p = 0) :
    fderiv ℝ (fun q => (fderiv ℝ φ q (1, 0) ^ 2 +
      c ^ 2 * fderiv ℝ φ q (0, 1) ^ 2 + ω ^ 2 * φ q ^ 2) / 2) p (1, 0) +
    fderiv ℝ (fun q => -(c ^ 2) * fderiv ℝ φ q (1, 0) *
      fderiv ℝ φ q (0, 1)) p (0, 1) = 0 := by
  let v : ℝ × ℝ → ℝ := fun q => fderiv ℝ φ q (1, 0)
  let w : ℝ × ℝ → ℝ := fun q => fderiv ℝ φ q (0, 1)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ φ) p := hφ.fderiv_right (by norm_num)
  have hv : DifferentiableAt ℝ v p :=
    (hd.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hw : DifferentiableAt ℝ w p :=
    (hd.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hf := hφ.differentiableAt two_ne_zero
  have he := ((hv.hasFDerivAt.pow 2).add ((hw.hasFDerivAt.pow 2).const_mul (c ^ 2))).add
    ((hf.hasFDerivAt.pow 2).const_mul (ω ^ 2))
  have he' := he.mul_const ((2 : ℝ)⁻¹)
  have hj := (hv.hasFDerivAt.const_mul (-(c ^ 2))).mul hw.hasFDerivAt
  simp only [Pi.add_apply] at he'
  change HasFDerivAt (fun q => -(c ^ 2) * v q * w q) _ p at hj
  simp only [div_eq_mul_inv]
  change fderiv ℝ (fun q => (v q ^ 2 + c ^ 2 * w q ^ 2 + ω ^ 2 * φ q ^ 2) * 2⁻¹) p (1, 0) +
    fderiv ℝ (fun q => -(c ^ 2) * v q * w q) p (0, 1) = 0
  rw [he'.fderiv, hj.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    pow_one, Nat.reduceSub, Nat.cast_ofNat, nsmul_eq_mul]
  have hm : fderiv ℝ w p (1, 0) = fderiv ℝ v p (0, 1) := mixed_partials φ p hφ
  rw [hm]
  change fderiv ℝ v p (1, 0) - c ^ 2 * fderiv ℝ w p (0, 1) + ω ^ 2 * φ p = 0 at hEL
  calc
    _ = v p * (fderiv ℝ v p (1, 0) - c ^ 2 * fderiv ℝ w p (0, 1) + ω ^ 2 * φ p) := by ring
    _ = 0 := by rw [hEL, mul_zero]

private lemma slice_time (f : ℝ × ℝ → ℝ) (t x : ℝ)
    (hf : DifferentiableAt ℝ f (t, x)) :
    HasDerivAt (fun s => f (s, x)) (fderiv ℝ f (t, x) (1, 0)) t := by
  convert hf.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)) using 1
  rfl

private lemma slice_space (f : ℝ × ℝ → ℝ) (t x : ℝ)
    (hf : DifferentiableAt ℝ f (t, x)) :
    HasDerivAt (fun y => f (t, y)) (fderiv ℝ f (t, x) (0, 1)) x := by
  convert hf.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x)) using 1
  rfl

private lemma integrated_balance (a b : ℝ) (hab : a < b) (I : Set ℝ) (hI : IsOpen I)
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hRegion : I ×ˢ Icc a b ⊆ U)
    (e j : ℝ × ℝ → ℝ) (he : ContDiffOn ℝ 1 e U) (hj : ContDiffOn ℝ 1 j U)
    (hdiv : ∀ p ∈ U, fderiv ℝ e p (1, 0) + fderiv ℝ j p (0, 1) = 0)
    (t : ℝ) (ht : t ∈ I) :
    HasDerivAt (fun s => ∫ x in a..b, e (s, x)) (j (t, a) - j (t, b)) t := by
  have hsub : I ×ˢ uIcc a b ⊆ U := by
    simpa only [uIcc_of_le hab.le] using hRegion
  have heI : ContDiffOn ℝ 1 (Function.uncurry (fun s x => e (s, x)))
      (I ×ˢ uIcc a b) := he.mono hsub
  have htime : ContinuousOn
      (fun p : ℝ × ℝ => fderiv ℝ (fun s => e (s, p.2)) p.1) (I ×ˢ uIcc a b) :=
    (heI.fderiv_left (n := 0) hI).continuousOn
  have htime_int : IntervalIntegrable
      (fun x => fderiv ℝ (fun s => e (s, x)) t) MeasureTheory.volume a b :=
    (htime.comp (f := fun x : ℝ => (t, x)) (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨ht, hx⟩)).intervalIntegrable
  have hderiv := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := MeasureTheory.volume) (hI.mem_nhds ht) heI).hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply htime_int 1] at hderiv
  have heq : (∫ x in a..b, fderiv ℝ (fun s => e (s, x)) t 1) =
      ∫ x in a..b, -fderiv ℝ j (t, x) (0, 1) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hp : (t, x) ∈ U := hsub ⟨ht, hx⟩
    have hd := slice_time e t x ((he.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero)
    have hval : fderiv ℝ (fun s => e (s, x)) t 1 = fderiv ℝ e (t, x) (1, 0) := by
      simpa only [deriv] using hd.deriv
    change fderiv ℝ (fun s => e (s, x)) t 1 = -fderiv ℝ j (t, x) (0, 1)
    rw [hval]
    linarith [hdiv (t, x) hp]
  have hjD : ContinuousOn (fun x => fderiv ℝ j (t, x) (0, 1)) (uIcc a b) :=
    ((hj.fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn.comp (f := fun x : ℝ => (t, x))
      (continuousOn_const.prodMk continuousOn_id) (fun x hx => hsub ⟨ht, hx⟩)).clm_apply
        continuousOn_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => slice_space j t x
      ((hj.contDiffAt (hU.mem_nhds (hsub ⟨ht, hx⟩))).differentiableAt one_ne_zero))
    hjD.intervalIntegrable
  rw [heq, intervalIntegral.integral_neg, hFTC, neg_sub] at hderiv
  exact hderiv

/-- **Energy balance on an open time set.** Let `a < b`, let `I` be an open set of times, and
let `c ω₀ : ℝ`. Suppose `φ` is jointly `C²` on an open set `U` containing `I × [a, b]` and
satisfies the field equation `φ_tt - c² φ_xx + ω₀² φ = 0` on `U`. Coordinate partials are the
Fréchet derivative applied to `(1, 0)` and `(0, 1)`, respectively, with second partials obtained
by repeating this operation. For the Lagrangian `L(u, v, w) = (v² - c² w² - ω₀² u²) / 2`, let
`(e, j)` be the canonical `timeTranslationCurrent φ L`. Then, on `U`,
`e = (φ_t² + c² φ_x² + ω₀² φ²) / 2`, `j = -c² φ_t φ_x`, and `∂ₜe + ∂ₓj = 0`. The energy
`E(t) = ∫ x in a..b, e(t, x)` is differentiable at every `t ∈ I`, with
`E'(t) = j(t, a) - j(t, b)`. No boundary condition is assumed.

Derived here, beyond the source: `c` may be any real number, and `I` any open set, not
necessarily order-connected. The source works in three space dimensions in units with `c = 1`,
with the mass `m` in place of `ω₀`: the Lagrangian is (1.10), the field equation (1.14), the
energy-momentum tensor (1.43) and (1.46), the energy (1.47), and the finite-volume flux law
(1.34)–(1.35); the finite-interval balance is the one-dimensional form of (1.35) for this
energy current.

Source: David Tong, *Classical Field Theory*, §1.1.1, Eqs. (1.10)–(1.15);
§1.3.2, Eqs. (1.43)–(1.47); §1.3.1, Eqs. (1.34)–(1.35),
https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html. -/
private theorem scalar_field_energy_balance_of_isOpen
    (a b : ℝ) (hab : a < b) (I : Set ℝ) (hI : IsOpen I)
    (c ω₀ : ℝ)
    (φ : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hRegion : I ×ˢ Icc a b ⊆ U) (hφ : ContDiffOn ℝ 2 φ U)
    (hEL : ∀ p ∈ U,
      fderiv ℝ (fun q => fderiv ℝ φ q (1, 0)) p (1, 0) -
        c ^ 2 * fderiv ℝ (fun q => fderiv ℝ φ q (0, 1)) p (0, 1) +
        ω₀ ^ 2 * φ p = 0) :
    let φt : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ p (1, 0)
    let φx : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ p (0, 1)
    let L : ℝ × ℝ × ℝ → ℝ :=
      fun z => (z.2.1 ^ 2 - c ^ 2 * z.2.2 ^ 2 - ω₀ ^ 2 * z.1 ^ 2) / 2
    let e : ℝ × ℝ → ℝ := fun p => (timeTranslationCurrent φ L p).1
    let j : ℝ × ℝ → ℝ := fun p => (timeTranslationCurrent φ L p).2
    let E : ℝ → ℝ := fun t => ∫ x in a..b, e (t, x)
    (∀ p ∈ U,
      e p = (φt p ^ 2 + c ^ 2 * φx p ^ 2 + ω₀ ^ 2 * φ p ^ 2) / 2 ∧
      j p = -(c ^ 2) * φt p * φx p ∧
      fderiv ℝ e p (1, 0) + fderiv ℝ j p (0, 1) = 0) ∧
    ∀ t ∈ I, HasDerivAt E (j (t, a) - j (t, b)) t := by
  let v : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ p (1, 0)
  let w : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ p (0, 1)
  let L : ℝ × ℝ × ℝ → ℝ :=
    fun z => (z.2.1 ^ 2 - c ^ 2 * z.2.2 ^ 2 - ω₀ ^ 2 * z.1 ^ 2) / 2
  let e : ℝ × ℝ → ℝ := fun p => (timeTranslationCurrent φ L p).1
  let j : ℝ × ℝ → ℝ := fun p => (timeTranslationCurrent φ L p).2
  change (∀ p ∈ U, e p = (v p ^ 2 + c ^ 2 * w p ^ 2 + ω₀ ^ 2 * φ p ^ 2) / 2 ∧
    j p = -(c ^ 2) * v p * w p ∧
    fderiv ℝ e p (1, 0) + fderiv ℝ j p (0, 1) = 0) ∧
    ∀ t ∈ I, HasDerivAt (fun s => ∫ x in a..b, e (s, x)) (j (t, a) - j (t, b)) t
  have hcurrent (p : ℝ × ℝ) :
      e p = (v p ^ 2 + c ^ 2 * w p ^ 2 + ω₀ ^ 2 * φ p ^ 2) / 2 ∧
      j p = -(c ^ 2) * v p * w p := current_formulas c ω₀ φ p
  have heq : e = fun p => (v p ^ 2 + c ^ 2 * w p ^ 2 + ω₀ ^ 2 * φ p ^ 2) / 2 :=
    funext fun p => (hcurrent p).1
  have hjq : j = fun p => -(c ^ 2) * v p * w p := funext fun p => (hcurrent p).2
  have hd : ContDiffOn ℝ 1 (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by norm_num)
  have hv : ContDiffOn ℝ 1 v U := hd.clm_apply contDiffOn_const
  have hw : ContDiffOn ℝ 1 w U := hd.clm_apply contDiffOn_const
  have hf : ContDiffOn ℝ 1 φ U := hφ.of_le (by norm_num)
  have he : ContDiffOn ℝ 1 e U := by rw [heq]; fun_prop
  have hj : ContDiffOn ℝ 1 j U := by rw [hjq]; fun_prop
  have hdiv (p : ℝ × ℝ) (hp : p ∈ U) :
      fderiv ℝ e p (1, 0) + fderiv ℝ j p (0, 1) = 0 := by
    rw [heq, hjq]
    exact polynomial_divergence c ω₀ φ p (hφ.contDiffAt (hU.mem_nhds hp)) (hEL p hp)
  exact ⟨fun p hp => ⟨(hcurrent p).1, (hcurrent p).2, hdiv p hp⟩,
    fun t ht => integrated_balance a b hab I hI U hU hRegion e j he hj hdiv t ht⟩

end PhyslibExt.ClassicalMechanics.ScalarFieldEnergyBalance

namespace PhyslibExt.Physics

open PhyslibExt.ClassicalMechanics.ScalarFieldEnergyBalance

/-- **Energy balance for a real scalar field on a finite interval.** Let `a < b`, let `I` be
an open, order-connected time interval, and let `c > 0` and `ω₀ : ℝ`. Suppose `φ` is jointly
`C²` on an open set `U` containing `I × [a, b]` and satisfies
`φ_tt - c² φ_xx + ω₀² φ = 0` on `U`. Coordinate partials are the Fréchet derivative applied
to `(1, 0)` and `(0, 1)`, respectively, with second partials obtained by repeating this operation.
For `L(u, v, w) = (v² - c² w² - ω₀² u²) / 2`, let `(e, j)` be the existing canonical
`timeTranslationCurrent φ L`. On `U`, its components satisfy
`e = (φ_t² + c² φ_x² + ω₀² φ²) / 2`, `j = -c² φ_t φ_x`, and `∂ₜe + ∂ₓj = 0`.
The energy `E(t) = ∫ x in a..b, e(t, x)` is differentiable at every `t ∈ I`, with
`E'(t) = j(t, a) - j(t, b)`. No boundary condition is assumed. Positive `j` points to the
right, so the outward flux at the left endpoint is `-j(t, a)`.

The order-connectedness of `I` and `c > 0` are kept from the source; the proof uses neither, and
`PhyslibExt.ClassicalMechanics.ScalarFieldEnergyBalance.scalar_field_energy_balance_of_isOpen`
states the result for any open `I` and real `c`.

Source: David Tong, *Classical Field Theory*, §1.1.1, Eqs. (1.10)–(1.15);
§1.3.2, Eqs. (1.43)–(1.47); §1.3.1, Eqs. (1.34)–(1.35),
https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html.
The finite-interval balance is the one-dimensional specialization of the finite-volume flux law
(1.35) for this energy current. -/
public theorem scalar_field_energy_balance
    (a b : ℝ) (hab : a < b) (I : Set ℝ) (hI : IsOpen I)
    (hInterval : I.OrdConnected) (c ω₀ : ℝ) (hc : 0 < c)
    (φ : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hRegion : I ×ˢ Icc a b ⊆ U) (hφ : ContDiffOn ℝ 2 φ U)
    (hEL : ∀ p ∈ U,
      fderiv ℝ (fun q => fderiv ℝ φ q (1, 0)) p (1, 0) -
        c ^ 2 * fderiv ℝ (fun q => fderiv ℝ φ q (0, 1)) p (0, 1) +
        ω₀ ^ 2 * φ p = 0) :
    let φt : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ p (1, 0)
    let φx : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ p (0, 1)
    let L : ℝ × ℝ × ℝ → ℝ :=
      fun z => (z.2.1 ^ 2 - c ^ 2 * z.2.2 ^ 2 - ω₀ ^ 2 * z.1 ^ 2) / 2
    let e : ℝ × ℝ → ℝ := fun p => (timeTranslationCurrent φ L p).1
    let j : ℝ × ℝ → ℝ := fun p => (timeTranslationCurrent φ L p).2
    let E : ℝ → ℝ := fun t => ∫ x in a..b, e (t, x)
    (∀ p ∈ U,
      e p = (φt p ^ 2 + c ^ 2 * φx p ^ 2 + ω₀ ^ 2 * φ p ^ 2) / 2 ∧
      j p = -(c ^ 2) * φt p * φx p ∧
      fderiv ℝ e p (1, 0) + fderiv ℝ j p (0, 1) = 0) ∧
    ∀ t ∈ I, HasDerivAt E (j (t, a) - j (t, b)) t := by
  exact (fun (_ : I.OrdConnected) (_ : 0 < c) =>
    scalar_field_energy_balance_of_isOpen a b hab I hI c ω₀ φ U hU hRegion hφ hEL) hInterval hc

end PhyslibExt.Physics
