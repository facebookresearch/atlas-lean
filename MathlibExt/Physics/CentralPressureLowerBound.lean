/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A lower bound on the central pressure of a star

A star with positive radius and gravitational constant, continuous nonnegative density on
the radial interval, and positive total mass has a strict central pressure lower bound when
its pressure is continuously differentiable on that interval (one-sided at the endpoints),
vanishes at the surface, and satisfies hydrostatic equilibrium at positive radii. The proof
shows that pressure plus a multiple of squared mass is antitone, then uses the mean value
theorem on squared mass to prove strictness.

Source: O. R. Pols, [*Stellar Structure and Evolution*][pols], lecture notes, Utrecht University
(2011), Section 2.2, Eqs. (2.15)–(2.16).

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf
-/

open MeasureTheory Set

namespace MathlibExt.Physics

open Real

/-- Let `R > 0` and let `ρ`, the density, be continuous and nonnegative on `[0, R]`, with mass
function `m r = ∫ s in 0..r, 4 * π * s ^ 2 * ρ s` and total mass `M = m R > 0`. Let the pressure
`P` be continuously differentiable on `[0, R]` (one-sided at the ends), with `P R = 0` and
hydrostatic equilibrium `dP/dr = -G * m r * ρ r / r ^ 2` for `0 < r ≤ R`, where `G > 0` is the
gravitational constant. Then the central pressure satisfies `P 0 > G * M ^ 2 / (8 * π * R ^ 4)`.

The bound uses no equation of state and no monotonicity of `ρ`.

Source: O. R. Pols, [*Stellar Structure and Evolution*][pols], lecture notes, Utrecht University
(2011), Section 2.2, Eqs. (2.15)–(2.16).

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf -/
public theorem central_pressure_lower_bound {R G : ℝ} (hR : 0 < R) (hG : 0 < G)
    (ρ P : ℝ → ℝ) (hρ : ContinuousOn ρ (Icc 0 R)) (hρ₀ : ∀ r ∈ Icc 0 R, 0 ≤ ρ r)
    (hM : 0 < ∫ s in (0 : ℝ)..R, 4 * π * s ^ 2 * ρ s)
    (hP : ContDiffOn ℝ 1 P (Icc 0 R)) (hPR : P R = 0)
    (hHydro : ∀ r ∈ Ioc 0 R, derivWithin P (Icc 0 R) r =
      -G * (∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * ρ s) * ρ r / r ^ 2) :
    G * (∫ s in (0 : ℝ)..R, 4 * π * s ^ 2 * ρ s) ^ 2 / (8 * π * R ^ 4) < P 0 := by
  let m : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * ρ s
  let F : ℝ → ℝ := fun r => P r + G * m r ^ 2 / (8 * π * R ^ 4)
  let d : ℝ → ℝ := fun r => G * m r * ρ r * (r ^ 4 - R ^ 4) / (R ^ 4 * r ^ 2)
  have hπ : π ≠ 0 := pi_pos.ne'
  have hR₀ : R ≠ 0 := hR.ne'
  have hf : ContinuousOn (fun s => 4 * π * s ^ 2 * ρ s) (Icc 0 R) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).mul hρ
  have hm : ContinuousOn m (Icc 0 R) := by
    have hi : IntervalIntegrable (fun s => 4 * π * s ^ 2 * ρ s) volume 0 R :=
      (hf.mono (by rw [uIcc_of_le hR.le])).intervalIntegrable
    simpa only [uIcc_of_le hR.le] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hm₀ : m 0 = 0 := by simp [m]
  have hmn : ∀ r ∈ Icc 0 R, 0 ≤ m r := by
    intro r hr
    apply intervalIntegral.integral_nonneg hr.1
    intro s hs
    exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg s))
      (hρ₀ s ⟨hs.1, hs.2.trans hr.2⟩)
  have hmd : ∀ r ∈ Ioo 0 R, HasDerivAt m (4 * π * r ^ 2 * ρ r) r := by
    intro r hr
    have hsub : Icc 0 r ⊆ Icc 0 R := Icc_subset_Icc_right hr.2.le
    have hi : IntervalIntegrable (fun s => 4 * π * s ^ 2 * ρ s) volume 0 r :=
      (hf.mono (by rwa [uIcc_of_le hr.1.le])).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hi
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hf.continuousAt (Icc_mem_nhds hr.1 hr.2))
  have hFd : ∀ r ∈ Ioo 0 R, HasDerivAt F (d r) r := by
    intro r hr
    have hPd : HasDerivAt P (-G * m r * ρ r / r ^ 2) r := by
      rw [← hHydro r ⟨hr.1, hr.2.le⟩]
      exact (hP.differentiableOn_one r (Ioo_subset_Icc_self hr)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)
    convert hPd.add (((hmd r hr).pow 2).const_mul G |>.div_const (8 * π * R ^ 4)) using 1
    dsimp [d]
    field_simp [hπ, hR₀, hr.1.ne']
    ring
  have hF : ContinuousOn F (Icc 0 R) :=
    hP.continuousOn.add ((continuousOn_const.mul (hm.pow 2)).div_const _)
  have hdn : ∀ r ∈ Ioo 0 R, d r ≤ 0 := by
    intro r hr
    have hp : r ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ hr.1.le hr.2.le 4
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg hG.le (hmn r (Ioo_subset_Icc_self hr)))
          (hρ₀ r (Ioo_subset_Icc_self hr))) (sub_nonpos.mpr hp)) (by positivity)
  have hanti : AntitoneOn F (Icc 0 R) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 R) hF
      (f' := d)
    · simpa only [interior_Icc] using fun r hr => (hFd r hr).hasDerivWithinAt
    · simpa only [interior_Icc] using hdn
  have hsq : ∀ r ∈ Ioo 0 R,
      HasDerivAt (fun r => m r ^ 2) (2 * m r * (4 * π * r ^ 2 * ρ r)) r := by
    intro r hr
    simpa using (hmd r hr).fun_pow 2
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (fun r => m r ^ 2)
    (fun r => 2 * m r * (4 * π * r ^ 2 * ρ r)) hR (hm.pow 2) hsq
  have hprod : 0 < m c * ρ c := by
    have hpos : 0 < 2 * m c * (4 * π * c ^ 2 * ρ c) := by
      rw [hcs, hm₀, zero_pow (by decide), sub_zero, sub_zero]
      exact div_pos (sq_pos_of_pos hM) hR
    have heq : 2 * m c * (4 * π * c ^ 2 * ρ c) =
        (8 * π * c ^ 2) * (m c * ρ c) := by ring
    rw [heq] at hpos
    have hc₀ : 0 < c := hc.1
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hpos
  have hdc : d c < 0 := by
    have hc₀ : 0 < c := hc.1
    have hp : c ^ 4 < R ^ 4 := pow_lt_pow_left₀ hc.2 hc.1.le (by decide)
    have hn : G * m c * ρ c > 0 := by
      simpa only [mul_assoc] using mul_pos hG hprod
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hn (sub_neg.mpr hp))
      (by positivity)
  have hz : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR.le⟩
  have hRmem : R ∈ Icc 0 R := ⟨hR.le, le_rfl⟩
  have hlt : F R < F 0 := by
    by_contra hn
    have heq : F R = F 0 := le_antisymm (hanti hz hRmem hR.le) (not_lt.mp hn)
    have hconst : ∀ r ∈ Icc 0 R, F r = F 0 := by
      intro r hr
      exact le_antisymm (hanti hz hr hr.1) (heq ▸ hanti hr hRmem hr.2)
    have hlocal : F =ᶠ[nhds c] fun _ => F 0 := by
      filter_upwards [Icc_mem_nhds hc.1 hc.2] with r hr
      exact hconst r hr
    have hzero : HasDerivAt F 0 c :=
      (hasDerivAt_const c (F 0)).congr_of_eventuallyEq hlocal
    exact hdc.ne (hFd c hc |>.unique hzero)
  simpa [F, m, hPR] using hlt

end MathlibExt.Physics
