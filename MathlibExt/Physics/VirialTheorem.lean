/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


public section

/-!
# The virial theorem for a star in hydrostatic equilibrium

## Main results

* `MathlibExt.Physics.virial_theorem` proves the virial identity, strict negativity of
  gravitational energy, and the internal and total energy relations under the gas equation of
  state. The proof integrates the derivative of radius cubed times pressure and compares the
  gravitational integral with the derivative of squared enclosed mass.

Sources: O. R. Pols, [*Stellar Structure and Evolution*][pols], lecture notes, Utrecht
University (September 2011), Section 2.3, Eqs. (2.23)–(2.24), (2.30)–(2.34), and (2.25)–(2.27);
Queen's University Belfast, PHY412 *Stellar Structure and Evolution*, [Lecture 3][qub],
the virial theorem.

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf
[qub]: https://star.pst.qub.ac.uk/~sjs/teaching/stellarevol/index.html
-/

open MeasureTheory Set

namespace MathlibExt.Physics

open Real

/-- **Virial relations and total energy of a star in hydrostatic equilibrium, as a statement.**
Let `R > 0` and `G > 0`. Let the density `ρ` be continuous and nonnegative on `[0, R]`,
with enclosed mass `m r = ∫ s in 0..r, 4 * π * s ^ 2 * ρ s` and positive total mass `m R`.
Let the pressure `P` be continuously differentiable on `[0, R]` (one-sided at the ends),
with `P R = 0` and hydrostatic equilibrium `dP/dr = -G * m r * ρ r / r ^ 2` for `0 < r ≤ R`.

Define `Egr = -∫ r in 0..R, (G * m r / r) * (4 * π * r ^ 2 * ρ r)` and
`IP = ∫ r in 0..R, 4 * π * r ^ 2 * P r`. Then `3 * IP = -Egr` and `Egr < 0`.

For constant `γ > 1`, set `u r = P r / ((γ - 1) * ρ r)` and
`Eint = ∫ r in 0..R, 4 * π * r ^ 2 * ρ r * u r`. Assume the gas equation of state
`P r = (γ - 1) * ρ r * u r` on `(0, R)`. This explicitly requires zero pressure at vacuum
points, where the quotient alone would not imply the equation of state; endpoint values do
not affect the integrals. Then `Eint = -Egr / (3 * (γ - 1))` and
`Eint + Egr = (3 * γ - 4) / (3 * (γ - 1)) * Egr`. The total energy is negative exactly when
`4 / 3 < γ`, and is zero when `γ = 4 / 3`. For a monatomic ideal gas, `γ = 5 / 3`,
`Eint = -Egr / 2` and `Eint + Egr = Egr / 2`.

Sources: O. R. Pols, [*Stellar Structure and Evolution*][pols], lecture notes, Utrecht
University (September 2011), Section 2.3, Eqs. (2.23)–(2.24), (2.30)–(2.34), and (2.25)–(2.27);
Queen's University Belfast, PHY412 *Stellar Structure and Evolution*, [Lecture 3][qub],
the virial theorem.

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf
[qub]: https://star.pst.qub.ac.uk/~sjs/teaching/stellarevol/index.html -/
public theorem virial_theorem {R G : ℝ} (hR : 0 < R) (hG : 0 < G)
    (ρ P : ℝ → ℝ) (hρ : ContinuousOn ρ (Icc 0 R)) (hρ₀ : ∀ r ∈ Icc 0 R, 0 ≤ ρ r)
    (hM : 0 < ∫ s in (0 : ℝ)..R, 4 * π * s ^ 2 * ρ s)
    (hP : ContDiffOn ℝ 1 P (Icc 0 R)) (hPR : P R = 0)
    (hHydro : ∀ r ∈ Ioc 0 R, derivWithin P (Icc 0 R) r =
      -G * (∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * ρ s) * ρ r / r ^ 2) :
    let m : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * ρ s
    let Egr : ℝ := -∫ r in (0 : ℝ)..R, (G * m r / r) * (4 * π * r ^ 2 * ρ r)
    let IP : ℝ := ∫ r in (0 : ℝ)..R, 4 * π * r ^ 2 * P r
    3 * IP = -Egr ∧ Egr < 0 ∧
    ∀ (γ : ℝ) (hγ : 1 < γ),
      let u : ℝ → ℝ := fun r => P r / ((γ - 1) * ρ r)
      ∀ (hEOS : ∀ r ∈ Ioo 0 R, P r = (γ - 1) * ρ r * u r),
        let Eint : ℝ := ∫ r in (0 : ℝ)..R, 4 * π * r ^ 2 * ρ r * u r
        Eint = -Egr / (3 * (γ - 1)) ∧
        Eint + Egr = (3 * γ - 4) / (3 * (γ - 1)) * Egr ∧
        (Eint + Egr < 0 ↔ (4 : ℝ) / 3 < γ) ∧
        (γ = (4 : ℝ) / 3 → Eint + Egr = 0) ∧
        (γ = (5 : ℝ) / 3 → Eint = -Egr / 2 ∧ Eint + Egr = Egr / 2)
    := by
  let m : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * ρ s
  let q : ℝ → ℝ := fun r => 4 * π * G * r * m r * ρ r
  let p : ℝ → ℝ := fun r => 4 * π * r ^ 2 * P r
  let w : ℝ → ℝ := fun r => 2 * m r * (4 * π * r ^ 2 * ρ r)
  have hf : ContinuousOn (fun r => 4 * π * r ^ 2 * ρ r) (Icc 0 R) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).mul hρ
  have hm : ContinuousOn m (Icc 0 R) := by
    simpa only [uIcc_of_le hR.le] using
      intervalIntegral.continuousOn_primitive_interval'
        (hf.intervalIntegrable_of_Icc hR.le) left_mem_uIcc
  have hm₀ : m 0 = 0 := by simp [m]
  have hmn : ∀ r ∈ Icc 0 R, 0 ≤ m r := by
    intro r hr
    apply intervalIntegral.integral_nonneg hr.1
    intro s hs
    exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg s))
      (hρ₀ s ⟨hs.1, hs.2.trans hr.2⟩)
  have hmd : ∀ r ∈ Ioo 0 R, HasDerivAt m (4 * π * r ^ 2 * ρ r) r := by
    intro r hr
    exact intervalIntegral.integral_hasDerivAt_right
      ((hf.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hf.continuousAt (Icc_mem_nhds hr.1 hr.2))
  have hq : ContinuousOn q (Icc 0 R) :=
    ((continuousOn_const.mul continuousOn_id).mul hm).mul hρ
  have hp : ContinuousOn p (Icc 0 R) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).mul hP.continuousOn
  have hw : ContinuousOn w (Icc 0 R) :=
    (continuousOn_const.mul hm).mul hf
  have hqi : IntervalIntegrable q volume 0 R := hq.intervalIntegrable_of_Icc hR.le
  have hpi : IntervalIntegrable p volume 0 R := hp.intervalIntegrable_of_Icc hR.le
  have hwi : IntervalIntegrable w volume 0 R := hw.intervalIntegrable_of_Icc hR.le
  have hsq : ∫ r in (0 : ℝ)..R, w r = m R ^ 2 := by
    have hd : ∀ r ∈ Ioo 0 R, HasDerivAt (fun r => m r ^ 2) (w r) r := by
      intro r hr
      simpa [w] using (hmd r hr).fun_pow 2
    simpa [hm₀] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le (hm.pow 2) hd hwi
  have hbound : G * m R ^ 2 ≤ 2 * R * ∫ r in (0 : ℝ)..R, q r := by
    have hi := intervalIntegral.integral_mono_on hR.le (hwi.const_mul G)
      (hqi.const_mul (2 * R)) (fun r hr => by
        have hn : 0 ≤ 8 * π * G * r * m r * ρ r :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hG.le) hr.1)
            (hmn r hr)) (hρ₀ r hr)
        calc
          G * w r = (8 * π * G * r * m r * ρ r) * r := by dsimp [w]; ring
          _ ≤ (8 * π * G * r * m r * ρ r) * R :=
            mul_le_mul_of_nonneg_left hr.2 hn
          _ = 2 * R * q r := by dsimp [q]; ring)
    simpa only [intervalIntegral.integral_const_mul, hsq] using hi
  have hqpos : 0 < ∫ r in (0 : ℝ)..R, q r := by
    have hmass : 0 < m R := hM
    have hpositive := mul_pos hG (sq_pos_of_pos hmass)
    nlinarith
  have hvir : 3 * (∫ r in (0 : ℝ)..R, p r) = ∫ r in (0 : ℝ)..R, q r := by
    have hd : ∀ r ∈ Ioo 0 R,
        HasDerivAt (fun r => 4 * π * r ^ 3 * P r) (3 * p r - q r) r := by
      intro r hr
      have hPd : HasDerivAt P (-G * m r * ρ r / r ^ 2) r := by
        rw [← hHydro r ⟨hr.1, hr.2.le⟩]
        exact (hP.differentiableOn_one r (Ioo_subset_Icc_self hr)).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hr.1 hr.2)
      convert (((hasDerivAt_id r).fun_pow 3).const_mul (4 * π)).fun_mul hPd using 1 <;>
        dsimp [p, q]; field_simp [hr.1.ne']; ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
      ((continuousOn_const.mul (continuousOn_id.pow 3)).mul hP.continuousOn)
      hd ((hpi.const_mul 3).sub hqi)
    change (∫ r in (0 : ℝ)..R, 3 * p r - q r) =
      4 * π * R ^ 3 * P R - 4 * π * 0 ^ 3 * P 0 at hi
    rw [intervalIntegral.integral_sub (hpi.const_mul 3) hqi,
      intervalIntegral.integral_const_mul, hPR] at hi
    norm_num at hi
    exact sub_eq_zero.mp hi
  have hgrav : (∫ r in (0 : ℝ)..R, (G * m r / r) * (4 * π * r ^ 2 * ρ r)) =
      ∫ r in (0 : ℝ)..R, q r := by
    apply intervalIntegral.integral_congr_Ioo_of_le hR.le
    intro r hr
    dsimp [q]
    field_simp [hr.1.ne']
  change 3 * (∫ r in (0 : ℝ)..R, p r) =
      -(-(∫ r in (0 : ℝ)..R, (G * m r / r) * (4 * π * r ^ 2 * ρ r))) ∧ _
  rw [hgrav]
  refine ⟨by simpa only [neg_neg] using hvir, neg_neg_of_pos hqpos, ?_⟩
  intro γ hγ
  dsimp only
  intro hEOS
  have hγ₀ : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hEint : (∫ r in (0 : ℝ)..R,
      4 * π * r ^ 2 * ρ r * (P r / ((γ - 1) * ρ r))) =
      (∫ r in (0 : ℝ)..R, p r) / (γ - 1) := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr_Ioo_of_le hR.le
    intro r hr
    dsimp [p]
    apply (eq_div_iff hγ₀).mpr
    calc
      (4 * π * r ^ 2 * ρ r * (P r / ((γ - 1) * ρ r))) * (γ - 1) =
          4 * π * r ^ 2 * ((γ - 1) * ρ r * (P r / ((γ - 1) * ρ r))) := by ring
      _ = 4 * π * r ^ 2 * P r := by rw [← hEOS r hr]
  change _ = _ ∧ _ = _ ∧ (_ ↔ _) ∧ _ ∧ _
  rw [hEint]
  have hfirst : (∫ r in (0 : ℝ)..R, p r) / (γ - 1) =
      (∫ r in (0 : ℝ)..R, q r) / (3 * (γ - 1)) := by
    apply (div_eq_div_iff hγ₀ (mul_ne_zero (by norm_num) hγ₀)).mpr
    nlinarith [hvir]
  have htotal : (∫ r in (0 : ℝ)..R, p r) / (γ - 1) -
      (∫ r in (0 : ℝ)..R, q r) =
      (3 * γ - 4) / (3 * (γ - 1)) * (-(∫ r in (0 : ℝ)..R, q r)) := by
    rw [hfirst]
    field_simp [hγ₀]
    ring
  simp only [neg_neg, ← sub_eq_add_neg]
  refine ⟨hfirst, htotal, ?_, ?_, ?_⟩
  · rw [htotal]
    have hden : 0 < 3 * (γ - 1) := mul_pos (by norm_num) (sub_pos.mpr hγ)
    constructor
    · intro h
      have hc : 0 < (3 * γ - 4) / (3 * (γ - 1)) := by
        rcases mul_neg_iff.mp h with h | h
        · exact h.1
        · exact False.elim ((neg_neg_of_pos hqpos).not_gt h.2)
      have hn := (div_pos_iff_of_pos_right hden).mp hc
      linarith
    · intro h
      exact mul_neg_of_pos_of_neg (div_pos (by linarith) hden) (neg_neg_of_pos hqpos)
  · intro h
    rw [htotal, h]
    norm_num
  · intro h
    rw [h] at hfirst htotal ⊢
    norm_num at hfirst htotal ⊢
    exact ⟨hfirst, by linarith [htotal]⟩

end MathlibExt.Physics
