/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Astrophysics.ChandrasekharMass
public import PhyslibExt.Astrophysics.LaneEmden.Index3.Volterra
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# From hydrostatic equilibrium to the Lane–Emden Volterra equation

Every Newtonian hydrostatic `P = K ρ^(4/3)` star has a normalized density that solves the
index-three Lane–Emden Volterra equation, and is determined by its central density.

## i. Overview

A Newtonian hydrostatic sphere of radius `R` with the ultra-relativistic degenerate
equation of state `P = K ρ^(4/3)` (`PhyslibExt.Astrophysics.WhiteDwarf.IsHydrostaticStar`)
has normalized density `θ(x) = (ρ(a x)/ρc)^(1/3)` solving
`θ(x) = 1 - ∫₀ˣ s (1 - s/x) θ(s)³ ds` on `[0, R/a]`, with
`a = PhyslibExt.Astrophysics.WhiteDwarf.lengthScale K G ρc = √(K/(π G)) ρc^(-1/3)`.
This is the converse of the mass formula: it excludes hydrostatic stars other than the
Lane–Emden profile.

The specific enthalpy `h = 4 K ρ^(1/3)` satisfies `dP = ρ dh`, so the hydrostatic
equation becomes `h' = -G m / r²`. No differentiability of `ρ` is assumed; it is derived
from that of `P` where `ρ > 0`. The mass term is integrated in closed form without Fubini:
`F(r) = ∫₀ʳ t ρ (1 - t/r) dt` satisfies `F' = m / (4π r²)`. Uniqueness is
`LaneEmden3.sol_unique`.

## ii. Key results

- `PhyslibExt.Astrophysics.WhiteDwarf.IsHydrostaticStar` : the hydrostatic sphere.
- `PhyslibExt.Astrophysics.WhiteDwarf.integrated_hydrostatic` : integrated hydrostatic
  equilibrium in the physical radius.
- `PhyslibExt.Astrophysics.WhiteDwarf.IsHydrostaticStar.volterra` and
  `PhyslibExt.Astrophysics.WhiteDwarf.IsHydrostaticStar.isSol` : the normalized density
  solves the Volterra equation.
- `PhyslibExt.Astrophysics.WhiteDwarf.IsHydrostaticStar.unique` : two such stars with the
  same constants and central density have the same radius, density and pressure.

## iii. Table of contents

- A. Hydrostatic stars
- B. Reduction to an integral equation
- C. Basic properties of a hydrostatic star
- D. The normalized Volterra equation
- E. Uniqueness through the first zero

## iv. References

- O. R. Pols, *Stellar Structure and Evolution* (2011), §4.1 and equation (3.37).
- S. Chandrasekhar, *An Introduction to the Study of Stellar Structure* (1939), Chapter IV.
-/

@[expose] public section

open Set Real intervalIntegral MeasureTheory Filter Topology

namespace PhyslibExt.Astrophysics.WhiteDwarf

/-! ## A. Hydrostatic stars -/

/-- A Newtonian hydrostatic sphere of radius `R` with the ultra-relativistic degenerate
equation of state `P = K ρ^(4/3)`. The density is continuous on `[0, R]`, positive on
`[0, R)` (center and interior) and zero at the surface; the pressure is differentiable on
the open interior `(0, R)` with `P' = -G m ρ / r²` there, where `m` is
`PhyslibExt.Astrophysics.WhiteDwarf.mass`. No regularity of `P` at the center or at the
surface is required; `IsHydrostaticStar.of_contDiffOn` accepts the `C¹` form. -/
structure IsHydrostaticStar (K G R : ℝ) (ρ P : ℝ → ℝ) : Prop where
  /-- The pressure coefficient is positive. -/
  K_pos : 0 < K
  /-- Newton's constant is positive. -/
  G_pos : 0 < G
  /-- The radius is positive. -/
  R_pos : 0 < R
  /-- The density is continuous on `[0, R]`. -/
  ρ_cont : ContinuousOn ρ (Icc 0 R)
  /-- The density is positive at the center and in the interior. -/
  ρ_pos : ∀ r ∈ Ico 0 R, 0 < ρ r
  /-- The density vanishes at the surface. -/
  ρ_surface : ρ R = 0
  /-- The equation of state `P = K ρ^(4/3)`. -/
  eos : ∀ r ∈ Icc 0 R, P r = K * ρ r ^ ((4 : ℝ) / 3)
  /-- The pressure is differentiable in the open interior. -/
  P_diff : DifferentiableOn ℝ P (Ioo 0 R)
  /-- Hydrostatic equilibrium `P' = -G m ρ / r²` in the open interior. -/
  hydro : ∀ r ∈ Ioo 0 R, deriv P r = -G * mass ρ r * ρ r / r ^ 2

/-- Normalized density `θ(x) = (ρ(a x)/ρc)^(1/3)` of a density `ρ`, with length scale `a`
and central density `ρc`. The physical domain is `0 < a`, `0 < ρc` and `0 ≤ ρ` on the
star; elsewhere the value is Mathlib's totalized real power. -/
noncomputable def theta (ρ : ℝ → ℝ) (a ρc : ℝ) (x : ℝ) : ℝ := (ρ (a * x) / ρc) ^ ((1 : ℝ) / 3)

/-! ## B. Reduction to an integral equation -/

section Reduction

variable {K G R : ℝ} {ρ P : ℝ → ℝ}

/-- Enthalpy form of hydrostatic equilibrium at an interior point. Assume `0 < K`, the
equation of state `P = K ρ^(4/3)` on `[0, R]`, `0 ≤ ρ` on `[0, R]`, `0 < ρ(r)` at the
interior point `r ∈ (0, R)`, and the hydrostatic derivative `P'(r) = -G m(r) ρ(r) / r²`.
Then `u = ρ^(1/3)` (the specific enthalpy is `h = 4 K u`) has derivative
`u'(r) = -G m(r) / (4 K r²)`. No differentiability of `ρ` is assumed: near `r`,
`ρ^(1/3) = (P/K)^(1/4)`. -/
lemma cbrt_density_hasDerivAt (hK : 0 < K)
    (heos : ∀ r ∈ Icc 0 R, P r = K * ρ r ^ ((4 : ℝ) / 3))
    (hnn : ∀ r ∈ Icc 0 R, 0 ≤ ρ r)
    {r : ℝ} (hr : r ∈ Ioo 0 R) (hρr : 0 < ρ r)
    (hP : HasDerivAt P (-G * mass ρ r * ρ r / r ^ 2) r) :
    HasDerivAt (fun y => ρ y ^ ((1 : ℝ) / 3)) (-G * mass ρ r / (4 * K * r ^ 2)) r := by
  have hr0 : r ≠ 0 := hr.1.ne'
  have hPK : HasDerivAt (fun y => P y / K) (-G * mass ρ r * ρ r / r ^ 2 / K) r :=
    hP.div_const K
  have hPr : P r / K = ρ r ^ ((4 : ℝ) / 3) := by
    rw [heos r (Ioo_subset_Icc_self hr)]; field_simp
  have hpos : P r / K ≠ 0 := by rw [hPr]; exact (rpow_pos_of_pos hρr _).ne'
  have h1 := hPK.rpow_const (p := (1 : ℝ) / 4) (Or.inl hpos)
  have heq : (fun y => ρ y ^ ((1 : ℝ) / 3)) =ᶠ[𝓝 r] fun y => (P y / K) ^ ((1 : ℝ) / 4) := by
    filter_upwards [Icc_mem_nhds hr.1 hr.2] with y hy
    rw [heos y hy, mul_div_cancel_left₀ _ hK.ne', ← rpow_mul (hnn y hy)]
    norm_num
  refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [hPr, ← rpow_mul hρr.le]
  norm_num
  rw [rpow_neg_one]
  field_simp

/-- Closed-form flux integral. Let `ρ` be continuous on `[0, R]`, and set
`A(y) = ∫₀^y t ρ(t) dt`, `B(y) = ∫₀^y t² ρ(t) dt` and `F(y) = A(y) - B(y)/y`, which is
`∫₀^y t ρ(t) (1 - t/y) dt`. At every interior radius `r ∈ (0, R)`, `F` has derivative
`B(r)/r²`, and `B = m / (4π)`. -/
lemma flux_hasDerivAt (hρc : ContinuousOn ρ (Icc 0 R)) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun y => (∫ t in (0 : ℝ)..y, t * ρ t) - (∫ t in (0 : ℝ)..y, t ^ 2 * ρ t) / y)
      ((∫ t in (0 : ℝ)..r, t ^ 2 * ρ t) / r ^ 2) r := by
  have hr0 : r ≠ 0 := hr.1.ne'
  have hsub : uIcc 0 r ⊆ Icc 0 R := by
    rw [uIcc_of_le hr.1.le]; exact Icc_subset_Icc le_rfl hr.2.le
  have hc1 : ContinuousOn (fun t => t * ρ t) (Icc 0 R) := continuousOn_id.mul hρc
  have hc2 : ContinuousOn (fun t => t ^ 2 * ρ t) (Icc 0 R) := (continuousOn_id.pow 2).mul hρc
  have hnhds : Icc 0 R ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
  have hA := integral_hasDerivAt_right ((hc1.mono hsub).intervalIntegrable)
    ((hc1.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
    (hc1.continuousAt hnhds)
  have hB := integral_hasDerivAt_right ((hc2.mono hsub).intervalIntegrable)
    ((hc2.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
    (hc2.continuousAt hnhds)
  have hBr := hB.div (hasDerivAt_id' r) hr0
  refine (hA.sub hBr).congr_deriv ?_
  field_simp
  ring

/-- Continuity of the flux integral. For `0 ≤ R` and `ρ` continuous and nonnegative on
`[0, R]`, `F(y) = A(y) - B(y)/y` is continuous on `[0, R]`. At the center, where
`B(0)/0 = 0` in Lean, this follows from `0 ≤ B(y)/y ≤ A(y)`. -/
lemma flux_continuousOn (hρc : ContinuousOn ρ (Icc 0 R))
    (hnn : ∀ r ∈ Icc 0 R, 0 ≤ ρ r) (hR : 0 ≤ R) :
    ContinuousOn
      (fun y => (∫ t in (0 : ℝ)..y, t * ρ t) - (∫ t in (0 : ℝ)..y, t ^ 2 * ρ t) / y)
      (Icc 0 R) := by
  have hc1 : ContinuousOn (fun t => t * ρ t) (Icc 0 R) := continuousOn_id.mul hρc
  have hc2 : ContinuousOn (fun t => t ^ 2 * ρ t) (Icc 0 R) := (continuousOn_id.pow 2).mul hρc
  have hU : uIcc 0 R = Icc 0 R := uIcc_of_le hR
  have hA : ContinuousOn (fun y => ∫ t in (0 : ℝ)..y, t * ρ t) (Icc 0 R) := by
    have := continuousOn_primitive_interval (μ := volume) (a := 0) (b := R)
      (f := fun t => t * ρ t) (by rw [hU]; exact hc1.integrableOn_Icc)
    rwa [hU] at this
  have hB : ContinuousOn (fun y => ∫ t in (0 : ℝ)..y, t ^ 2 * ρ t) (Icc 0 R) := by
    have := continuousOn_primitive_interval (μ := volume) (a := 0) (b := R)
      (f := fun t => t ^ 2 * ρ t) (by rw [hU]; exact hc2.integrableOn_Icc)
    rwa [hU] at this
  refine hA.sub ?_
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h0 | hpos
  · -- center: squeeze
    subst h0
    change Tendsto _ _ _
    simp only [intervalIntegral.integral_same, div_zero]
    have hA0 : Tendsto (fun y => ∫ t in (0 : ℝ)..y, t * ρ t) (𝓝[Icc 0 R] 0) (𝓝 0) := by
      have h := (hA 0 hx).tendsto
      rwa [intervalIntegral.integral_same] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA0 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      apply div_nonneg _ hy.1
      apply intervalIntegral.integral_nonneg hy.1
      intro t ht
      exact mul_nonneg (sq_nonneg t) (hnn t ⟨ht.1, ht.2.trans hy.2⟩)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hsub : uIcc 0 y ⊆ Icc 0 R := by
        rw [uIcc_of_le hy.1]; exact Icc_subset_Icc le_rfl hy.2
      apply div_le_of_le_mul₀ hy.1
      · apply intervalIntegral.integral_nonneg hy.1
        intro t ht
        exact mul_nonneg ht.1 (hnn t ⟨ht.1, ht.2.trans hy.2⟩)
      · rw [mul_comm, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on hy.1 ((hc2.mono hsub).intervalIntegrable)
          (((continuousOn_const.mul hc1).mono hsub).intervalIntegrable)
        intro t ht
        have h := hnn t ⟨ht.1, ht.2.trans hy.2⟩
        have : t ^ 2 * ρ t = t * (t * ρ t) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right ht.2 (mul_nonneg ht.1 h)
  · exact (hB x hx).div continuousWithinAt_id hpos.ne'

/-- Integrated hydrostatic equilibrium in the physical radius:
`ρ(r)^(1/3) = ρ(0)^(1/3) - (π G / K) ∫₀ʳ t ρ(t) (1 - t/r) dt` for every `r ∈ [0, R]`.
The hypotheses are `0 < K`; `ρ` continuous and nonnegative on `[0, R]`; `ρ > 0` on
`(0, R)`; the equation of state on `[0, R]`; and the hydrostatic derivative of `P` at
every point of `(0, R)`. No endpoint derivative of `ρ` or `P` is required. -/
lemma integrated_hydrostatic (hK : 0 < K)
    (hρc : ContinuousOn ρ (Icc 0 R)) (hnn : ∀ r ∈ Icc 0 R, 0 ≤ ρ r)
    (hpos : ∀ r ∈ Ioo 0 R, 0 < ρ r)
    (heos : ∀ r ∈ Icc 0 R, P r = K * ρ r ^ ((4 : ℝ) / 3))
    (hP : ∀ r ∈ Ioo 0 R, HasDerivAt P (-G * mass ρ r * ρ r / r ^ 2) r) :
    ∀ r ∈ Icc 0 R, ρ r ^ ((1 : ℝ) / 3) =
      ρ 0 ^ ((1 : ℝ) / 3) - π * G / K * ∫ t in (0 : ℝ)..r, t * ρ t * (1 - t / r) := by
  intro r hr
  set F : ℝ → ℝ :=
    fun y => (∫ t in (0 : ℝ)..y, t * ρ t) - (∫ t in (0 : ℝ)..y, t ^ 2 * ρ t) / y with hFdef
  set g : ℝ → ℝ := fun y => ρ y ^ ((1 : ℝ) / 3) + π * G / K * F y with hgdef
  have hR : 0 ≤ R := hr.1.trans hr.2
  -- the integrand identity
  have hsplit : (∫ t in (0 : ℝ)..r, t * ρ t * (1 - t / r)) = F r := by
    have hsub : uIcc 0 r ⊆ Icc 0 R := by
      rw [uIcc_of_le hr.1]; exact Icc_subset_Icc le_rfl hr.2
    have hc1 : ContinuousOn (fun t => t * ρ t) (Icc 0 R) := continuousOn_id.mul hρc
    have hc2 : ContinuousOn (fun t => t ^ 2 * ρ t / r) (Icc 0 R) :=
      ((continuousOn_id.pow 2).mul hρc).div_const r
    have : (fun t => t * ρ t * (1 - t / r)) = fun t => t * ρ t - t ^ 2 * ρ t / r := by
      funext t; ring
    rw [this, intervalIntegral.integral_sub ((hc1.mono hsub).intervalIntegrable)
      ((hc2.mono hsub).intervalIntegrable), intervalIntegral.integral_div]
  rw [hsplit]
  -- g is constant
  have hgc : ContinuousOn g (Icc 0 R) :=
    (hρc.rpow_const (fun _ _ => Or.inr (by norm_num))).add
      (continuousOn_const.mul (flux_continuousOn hρc hnn hR))
  have hg' : ∀ y ∈ Ioo 0 R, HasDerivAt g 0 y := by
    intro y hy
    have hu := cbrt_density_hasDerivAt hK heos hnn hy (hpos y hy) (hP y hy)
    have hF := flux_hasDerivAt hρc hy
    refine (hu.add (hF.const_mul (π * G / K))).congr_deriv ?_
    rw [mass_eq]
    have := hy.1.ne'
    field_simp
    ring
  have hF0 : F 0 = 0 := by simp [hFdef]
  have hconst : g r = g 0 := by
    rcases eq_or_lt_of_le hr.1 with h0 | hrpos
    · rw [← h0]
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => (0 : ℝ)) hrpos
        (hgc.mono (Icc_subset_Icc le_rfl hr.2))
        (fun y hy => hg' y ⟨hy.1, hy.2.trans_le hr.2⟩)
      have h := hc.symm
      rw [div_eq_zero_iff] at h
      rcases h with h | h <;> linarith
  simp only [hgdef, hF0, mul_zero, add_zero] at hconst
  linarith

end Reduction

/-! ## C. Basic properties of a hydrostatic star -/

namespace IsHydrostaticStar

variable {K G R : ℝ} {ρ P : ℝ → ℝ}

/-- The density of a hydrostatic star is nonnegative on `[0, R]`. -/
lemma nonneg (h : IsHydrostaticStar K G R ρ P) : ∀ r ∈ Icc 0 R, 0 ≤ ρ r := by
  intro r hr
  rcases eq_or_lt_of_le hr.2 with e | lt
  · rw [e, h.ρ_surface]
  · exact (h.ρ_pos r ⟨hr.1, lt⟩).le

/-- The central density of a hydrostatic star is positive. -/
lemma center_pos (h : IsHydrostaticStar K G R ρ P) : 0 < ρ 0 :=
  h.ρ_pos 0 ⟨le_rfl, h.R_pos⟩

/-- Interior differentiability plus the hydrostatic formula for `deriv P` gives the
pointwise derivative. -/
lemma hasDerivAt_P (h : IsHydrostaticStar K G R ρ P) :
    ∀ r ∈ Ioo 0 R, HasDerivAt P (-G * mass ρ r * ρ r / r ^ 2) r := by
  intro r hr
  have hd : DifferentiableAt ℝ P r := h.P_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)
  rw [← h.hydro r hr]
  exact hd.hasDerivAt

/-- The hypotheses with `P` of class `C¹` on the closed interval `[0, R]` imply the
structure. -/
lemma of_contDiffOn (hK : 0 < K) (hG : 0 < G) (hR : 0 < R)
    (hρc : ContinuousOn ρ (Icc 0 R)) (hpos : ∀ r ∈ Ico 0 R, 0 < ρ r) (hsurf : ρ R = 0)
    (heos : ∀ r ∈ Icc 0 R, P r = K * ρ r ^ ((4 : ℝ) / 3))
    (hC1 : ContDiffOn ℝ 1 P (Icc 0 R))
    (hydro : ∀ r ∈ Ioo 0 R, deriv P r = -G * mass ρ r * ρ r / r ^ 2) :
    IsHydrostaticStar K G R ρ P :=
  ⟨hK, hG, hR, hρc, hpos, hsurf, heos,
    (hC1.differentiableOn one_ne_zero).mono Ioo_subset_Icc_self, hydro⟩

/-- Integrated hydrostatic equilibrium (`integrated_hydrostatic`) for a hydrostatic star. -/
lemma integrated (h : IsHydrostaticStar K G R ρ P) :
    ∀ r ∈ Icc 0 R, ρ r ^ ((1 : ℝ) / 3) =
      ρ 0 ^ ((1 : ℝ) / 3) - π * G / K * ∫ t in (0 : ℝ)..r, t * ρ t * (1 - t / r) :=
  integrated_hydrostatic h.K_pos h.ρ_cont h.nonneg (fun r hr => h.ρ_pos r ⟨hr.1.le, hr.2⟩)
    h.eos h.hasDerivAt_P

end IsHydrostaticStar

/-! ## D. The normalized Volterra equation -/

/-- **Hydrostatic stars are index-three Lane–Emden profiles** (Chandrasekhar 1939,
Chapter IV). Every Newtonian hydrostatic `P = K ρ^(4/3)` sphere of radius `R` and central
density `ρc` has normalized density `θ(x) = (ρ(a x)/ρc)^(1/3)`, with
`a = √(K/(π G)) ρc^(-1/3)`, solving the normalized Lane–Emden Volterra equation
`θ(x) = 1 - ∫₀ˣ s (1 - s/x) θ(s)³ ds` on `[0, R/a]`. -/
theorem IsHydrostaticStar.volterra {K G R : ℝ} {ρ P : ℝ → ℝ}
    (h : IsHydrostaticStar K G R ρ P) :
    ∀ x ∈ Icc 0 (R / lengthScale K G (ρ 0)),
      theta ρ (lengthScale K G (ρ 0)) (ρ 0) x =
        1 - ∫ s in (0 : ℝ)..x, s * (1 - s / x) * theta ρ (lengthScale K G (ρ 0)) (ρ 0) s ^ 3 := by
  intro x hx
  have hc : 0 < ρ 0 := h.center_pos
  have hapos : 0 < lengthScale K G (ρ 0) := lengthScale_pos h.K_pos h.G_pos hc
  generalize ha : lengthScale K G (ρ 0) = a at hx hapos ⊢
  have hI := h.integrated
  generalize hρc : ρ 0 = ρc at hc ha hI ⊢
  have hwpos : 0 < ρc ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hc _
  generalize hw : ρc ^ ((1 : ℝ) / 3) = w at hwpos hI ⊢
  have hw3 : w ^ 3 = ρc := by
    rw [← hw, ← rpow_natCast, ← rpow_mul hc.le]; norm_num
  have ha2 : a ^ 2 * (π * G / K) = (w ^ 2)⁻¹ := by
    have hKG : 0 ≤ K / (π * G) := div_nonneg h.K_pos.le (mul_pos pi_pos h.G_pos).le
    rw [← ha, lengthScale, mul_pow, sq_sqrt hKG, rpow_neg hc.le, hw]
    have := h.K_pos.ne'; have := h.G_pos.ne'; have := pi_pos.ne'
    field_simp
  have hax : a * x ∈ Icc 0 R := by
    refine ⟨mul_nonneg hapos.le hx.1, ?_⟩
    have := hx.2
    rwa [le_div_iff₀ hapos, mul_comm] at this
  have hsub : ∀ s ∈ uIcc 0 x, a * s ∈ Icc 0 R := by
    intro s hs
    rw [uIcc_of_le hx.1] at hs
    exact ⟨mul_nonneg hapos.le hs.1, (mul_le_mul_of_nonneg_left hs.2 hapos.le).trans hax.2⟩
  have hθ3 : ∀ s ∈ uIcc 0 x, theta ρ a ρc s ^ 3 = ρ (a * s) / ρc := by
    intro s hs
    rw [theta, ← rpow_natCast, ← rpow_mul (div_nonneg (h.nonneg _ (hsub s hs)) hc.le)]
    norm_num
  have hcv : (∫ t in (0 : ℝ)..(a * x), t * ρ t * (1 - t / (a * x))) =
      a ^ 2 * ρc * ∫ s in (0 : ℝ)..x, s * (1 - s / x) * theta ρ a ρc s ^ 3 := by
    have e := intervalIntegral.integral_comp_mul_left
      (fun t => t * ρ t * (1 - t / (a * x))) (a := 0) (b := x) hapos.ne'
    simp only [mul_zero, smul_eq_mul] at e
    have e2 : (∫ t in (0 : ℝ)..(a * x), t * ρ t * (1 - t / (a * x))) =
        a * ∫ s in (0 : ℝ)..x, a * s * ρ (a * s) * (1 - a * s / (a * x)) := by
      rw [e, ← mul_assoc, mul_inv_cancel₀ hapos.ne', one_mul]
    rw [e2]
    have e3 : (∫ s in (0 : ℝ)..x, a * s * ρ (a * s) * (1 - a * s / (a * x))) =
        ∫ s in (0 : ℝ)..x, (a * ρc) * (s * (1 - s / x) * theta ρ a ρc s ^ 3) := by
      apply intervalIntegral.integral_congr
      intro s hs
      simp only
      rw [hθ3 s hs, mul_div_mul_left s x hapos.ne']
      field_simp
    rw [e3, intervalIntegral.integral_const_mul]
    ring
  have htheta : theta ρ a ρc x = ρ (a * x) ^ ((1 : ℝ) / 3) / w := by
    rw [theta, div_rpow (h.nonneg _ hax) hc.le, hw]
  rw [htheta, hI (a * x) hax, hcv]
  have key : π * G / K * (a ^ 2 * ρc * ∫ s in (0 : ℝ)..x, s * (1 - s / x) * theta ρ a ρc s ^ 3)
      = w * ∫ s in (0 : ℝ)..x, s * (1 - s / x) * theta ρ a ρc s ^ 3 := by
    rw [show π * G / K * (a ^ 2 * ρc * ∫ s in (0 : ℝ)..x, s * (1 - s / x) * theta ρ a ρc s ^ 3)
        = (a ^ 2 * (π * G / K)) * ρc * ∫ s in (0 : ℝ)..x, s * (1 - s / x) * theta ρ a ρc s ^ 3
        by ring, ha2, ← hw3]
    field_simp
  rw [key]
  field_simp

namespace IsHydrostaticStar

variable {K G R : ℝ} {ρ P : ℝ → ℝ}

/-- The normalized density of a hydrostatic star is continuous on `[0, R/a]`. -/
lemma theta_continuousOn (h : IsHydrostaticStar K G R ρ P) :
    ContinuousOn (theta ρ (lengthScale K G (ρ 0)) (ρ 0)) (Icc 0 (R / lengthScale K G (ρ 0))) := by
  have hapos := lengthScale_pos h.K_pos h.G_pos h.center_pos
  generalize lengthScale K G (ρ 0) = a at hapos ⊢
  have hmaps : MapsTo (fun x => a * x) (Icc 0 (R / a)) (Icc 0 R) := by
    intro x hx
    refine ⟨mul_nonneg hapos.le hx.1, ?_⟩
    have := hx.2
    rwa [le_div_iff₀ hapos, mul_comm] at this
  have hc : ContinuousOn (fun x => ρ (a * x)) (Icc 0 (R / a)) :=
    h.ρ_cont.comp (continuousOn_const.mul continuousOn_id) hmaps
  exact (hc.div_const _).rpow_const (fun _ _ => Or.inr (by norm_num))

/-- The normalized density of a hydrostatic star is a regular-centre solution of the
index-three Lane–Emden Volterra equation through its surface. -/
lemma isSol (h : IsHydrostaticStar K G R ρ P) :
    LaneEmden3.IsSol (R / lengthScale K G (ρ 0)) (theta ρ (lengthScale K G (ρ 0)) (ρ 0)) :=
  ⟨h.theta_continuousOn, fun x hx => h.volterra x hx⟩

end IsHydrostaticStar

/-! ## E. Uniqueness through the first zero -/

namespace IsHydrostaticStar

variable {K G R : ℝ} {ρ P : ℝ → ℝ}

/-- Uniqueness: two hydrostatic stars with the same `K` and `G` and the same central density
`ρ₁(0) = ρ₂(0)`, the first not larger (`R₁ ≤ R₂`), have equal radii and equal densities on
`[0, R₁]`. -/
lemma unique_of_le {R₁ R₂ : ℝ} {ρ₁ ρ₂ P₁ P₂ : ℝ → ℝ}
    (h₁ : IsHydrostaticStar K G R₁ ρ₁ P₁) (h₂ : IsHydrostaticStar K G R₂ ρ₂ P₂)
    (hc : ρ₁ 0 = ρ₂ 0) (hle : R₁ ≤ R₂) :
    R₁ = R₂ ∧ EqOn ρ₁ ρ₂ (Icc 0 R₁) := by
  have hapos := lengthScale_pos h₁.K_pos h₁.G_pos h₁.center_pos
  have S1 := h₁.isSol
  have S2 := h₂.isSol
  rw [← hc] at S2
  have hρc := h₁.center_pos
  generalize lengthScale K G (ρ₁ 0) = a at hapos S1 S2
  generalize ρ₁ 0 = ρc at hρc S1 S2
  have hm : ∀ y, a * (y / a) = y := fun y => by field_simp
  have hX : Icc 0 (R₁ / a) ⊆ Icc 0 (R₂ / a) :=
    Icc_subset_Icc le_rfl (div_le_div_of_nonneg_right hle hapos.le)
  have heq : EqOn (theta ρ₁ a ρc) (theta ρ₂ a ρc) (Icc 0 (R₁ / a)) := fun x hx =>
    LaneEmden3.sol_unique S1 ⟨S2.1.mono hX, fun y hy => S2.2 y (hX hy)⟩ x hx
  have hXmem : R₁ / a ∈ Icc 0 (R₁ / a) :=
    right_mem_Icc.mpr (div_nonneg h₁.R_pos.le hapos.le)
  have e := heq hXmem
  simp only [theta] at e
  rw [hm, h₁.ρ_surface, zero_div, zero_rpow (by norm_num)] at e
  have hρ2R : ρ₂ R₁ = 0 := by
    have hnn : 0 ≤ ρ₂ R₁ / ρc := div_nonneg (h₂.nonneg R₁ ⟨h₁.R_pos.le, hle⟩) hρc.le
    have := (rpow_eq_zero hnn (by norm_num)).mp e.symm
    rcases div_eq_zero_iff.mp this with h | h
    · exact h
    · exact absurd h hρc.ne'
  have hR : R₁ = R₂ := by
    by_contra hne
    have := h₂.ρ_pos R₁ ⟨h₁.R_pos.le, lt_of_le_of_ne hle hne⟩
    linarith
  refine ⟨hR, fun r hr => ?_⟩
  have hx : r / a ∈ Icc 0 (R₁ / a) :=
    ⟨div_nonneg hr.1 hapos.le, div_le_div_of_nonneg_right hr.2 hapos.le⟩
  have e := heq hx
  simp only [theta] at e
  rw [hm] at e
  have hc1 : 0 ≤ ρ₁ r / ρc := div_nonneg (h₁.nonneg r hr) hρc.le
  have hc2 : 0 ≤ ρ₂ r / ρc := div_nonneg (h₂.nonneg r ⟨hr.1, hr.2.trans hle⟩) hρc.le
  have e3 := congrArg (fun t : ℝ => t ^ (3 : ℝ)) e
  simp only [← rpow_mul hc1, ← rpow_mul hc2] at e3
  norm_num at e3
  exact (div_left_inj₀ hρc.ne').mp e3

/-- **Uniqueness of the hydrostatic star with given central density.** Two hydrostatic
`P = K ρ^(4/3)` stars with the same `K` (the same composition), the same `G` and the same
central density have the same radius (the first zero of the density) and the same density
and pressure on `[0, R]`. -/
theorem unique {R₁ R₂ : ℝ} {ρ₁ ρ₂ P₁ P₂ : ℝ → ℝ}
    (h₁ : IsHydrostaticStar K G R₁ ρ₁ P₁) (h₂ : IsHydrostaticStar K G R₂ ρ₂ P₂)
    (hc : ρ₁ 0 = ρ₂ 0) :
    R₁ = R₂ ∧ EqOn ρ₁ ρ₂ (Icc 0 R₁) ∧ EqOn P₁ P₂ (Icc 0 R₁) := by
  have key : R₁ = R₂ ∧ EqOn ρ₁ ρ₂ (Icc 0 R₁) := by
    rcases le_total R₁ R₂ with hle | hle
    · exact h₁.unique_of_le h₂ hc hle
    · obtain ⟨hR, hEq⟩ := h₂.unique_of_le h₁ hc.symm hle
      exact ⟨hR.symm, by rw [← hR]; exact hEq.symm⟩
  obtain ⟨hR, hρ⟩ := key
  refine ⟨hR, hρ, fun r hr => ?_⟩
  rw [h₁.eos r hr, h₂.eos r (hR ▸ hr), hρ hr]

end IsHydrostaticStar

end PhyslibExt.Astrophysics.WhiteDwarf

end
