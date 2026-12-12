/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Moments of a binary growth–fragmentation balance on a finite interval

The birth term is integrated first in parent mass. Testing against a weight reverses
these integrations and exposes the kernel's daughter moment for each parent. Integration by
parts retains both boundary fluxes; neither mass conservation nor normalization is assumed.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace GrowthFragmentation

/-- On the mass interval `[a,b]` the binary balance rate at mass `x` is minus the derivative
of the transport flux `F`, plus twice the integral of the daughter kernel `p x y` against the
division-event density `B y`, minus `B x` and the mortality `d * u x`. Here `u` is the cell
density at the observation time. Integrals are oriented and the derivative is Lean's total
`deriv`; the moment theorem requires a differentiable flux in the interior.
Sources: Schenk & Schulz, arXiv:2104.06777v1, §2.1, (2.1). -/
noncomputable def balanceRate (a b d : ℝ) (F B u : ℝ → ℝ) (p : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  -(deriv F x) + 2 * (∫ y in a..b, p x y * B y) - B x - d * u x

/-- Regularity for a weighted moment at `t`: the flux is continuous on the closed mass interval,
its derivative, the weighted division and population densities are interval integrable, the
weighted birth integrand is product integrable, and the weighted density is measurable near `t`
and locally Lipschitz in time with an integrable mass-dependent bound. No balance law is assumed.
Sources: analytic hypotheses for the moment calculation derived from Schenk & Schulz,
arXiv:2104.06777v1, §2.1, (2.1). -/
structure MomentRegularAt (a b t : ℝ) (w F B : ℝ → ℝ) (p W : ℝ → ℝ → ℝ) : Prop where
  /-- The mass flux is continuous on the closed interval between `a` and `b`.
Sources: regularity for integration by parts in (2.1), arXiv:2104.06777v1. -/
  flux_cont : ContinuousOn F (uIcc a b)
  /-- The spatial derivative of the flux is interval integrable.
Sources: regularity for integration by parts in (2.1), arXiv:2104.06777v1. -/
  flux_deriv_int : IntervalIntegrable (deriv F) volume a b
  /-- The weight times the density of division events is interval integrable.
Sources: regularity for the division loss in (2.1), arXiv:2104.06777v1. -/
  division_int : IntervalIntegrable (fun x ↦ w x * B x) volume a b
  /-- The weighted population density is interval integrable at the observation time.
Sources: regularity for the mortality term in (2.1), arXiv:2104.06777v1. -/
  density_int : IntervalIntegrable (fun x ↦ w x * W t x) volume a b
  /-- The weighted daughter-parent birth density is integrable on the product mass interval.
Sources: Fubini hypothesis for the birth integral in (2.1), arXiv:2104.06777v1. -/
  birth_int : Integrable (fun z : ℝ × ℝ ↦ w z.1 * (p z.1 z.2 * B z.2))
    ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b)))
  /-- For times near `t` the weighted density is a.e. strongly measurable on the mass interval.
Sources: differentiation under the integral for (2.1), arXiv:2104.06777v1. -/
  density_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x ↦ w x * W s x)
    (volume.restrict (uIoc a b))
  /-- On a common neighborhood of `t`, almost every weighted density trajectory is Lipschitz
with constant `|L(x)|` for an interval-integrable mass envelope `L`.
Sources: differentiation under the integral for (2.1), arXiv:2104.06777v1. -/
  time_lip : ∃ U ∈ 𝓝 t, ∃ L : ℝ → ℝ, IntervalIntegrable L volume a b ∧
    ∀ᵐ x ∂volume, x ∈ uIoc a b → LipschitzOnWith (Real.nnabs (L x)) (fun s ↦ w x * W s x) U

/-- For `a ≤ b`, suppose the density has the binary balance rate as its time derivative at `t`
at each interior mass, the flux is differentiable there, and `MomentRegularAt` holds (continuous
flux, integrable flux derivative and weighted densities, product-integrable weighted births,
local measurability and an integrable local time-Lipschitz envelope). For a continuous test
weight with interior derivative `w'` integrable on the interval, the weighted moment has derivative
`w(a)F(a)-w(b)F(b) + ∫ w'F + 2∫ (∫ w(x)p(x,y) dx)B(y) dy - ∫ wB - d∫ wW`.
Sources: derived here from the binary balance in Schenk & Schulz, arXiv:2104.06777v1, (2.1),
by differentiation under the integral, integration by parts, and Fubini's theorem. -/
theorem hasDerivAt_moment {a b d t : ℝ} {F B w w' : ℝ → ℝ} {p W : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (h : MomentRegularAt a b t w F B p W)
    (hF : ∀ x ∈ Ioo a b, DifferentiableAt ℝ F x)
    (hw : ContinuousOn w (uIcc a b)) (hw' : ∀ x ∈ Ioo a b, HasDerivAt w (w' x) x)
    (hwi : IntervalIntegrable w' volume a b)
    (hpbe : ∀ x ∈ Ioo a b, HasDerivAt (fun s ↦ W s x) (balanceRate a b d F B (W t) p x) t) :
    HasDerivAt (fun s ↦ ∫ x in a..b, w x * W s x)
      (w a * F a - w b * F b + (∫ x in a..b, w' x * F x) +
        2 * (∫ y in a..b, (∫ x in a..b, w x * p x y) * B y) -
        (∫ x in a..b, w x * B x) - d * (∫ x in a..b, w x * W t x)) t := by
  let J (x y : ℝ) := w x * (p x y * B y)
  let G (x : ℝ) := ∫ y in a..b, J x y
  have hG : IntervalIntegrable G volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    simpa only [G, J, IntegrableOn, intervalIntegral.integral_of_le hab] using
      h.birth_int.integral_prod_left
  have swap : (∫ x in a..b, G x) = ∫ y in a..b, (∫ x in a..b, w x * p x y) * B y := by
    calc
      _ = ∫ y in a..b, ∫ x in a..b, J x y := by
        simp only [G, intervalIntegral.integral_of_le hab]
        exact integral_integral_swap (f := J) h.birth_int
      _ = _ := by simp only [J, ← mul_assoc, intervalIntegral.integral_mul_const]
  let v (x : ℝ) := -(w x * deriv F x) + 2 * G x - w x * B x - d * (w x * W t x)
  have heq (x : ℝ) : w x * balanceRate a b d F B (W t) p x = v x := by
    simp only [v, G, J, intervalIntegral.integral_const_mul, balanceRate]
    ring
  have hA := h.flux_deriv_int.continuousOn_mul hw
  have hneg : IntervalIntegrable (fun x ↦ -(w x * deriv F x)) volume a b := hA.neg
  have hAB := hneg.add (hG.const_mul 2)
  have hv : IntervalIntegrable v volume a b :=
    (hAB.sub h.division_int).sub (h.density_int.const_mul d)
  obtain ⟨U, hU, L, hL, hlip⟩ := h.time_lip
  have hdiff : ∀ᵐ x ∂volume, x ∈ uIoc a b →
      HasDerivAt (fun s ↦ w x * W s x) (v x) t := by
    filter_upwards [volume.ae_ne b] with x hxb hx
    rw [uIoc_of_le hab] at hx
    exact ((hpbe x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩).const_mul (w x)).congr_deriv (heq x)
  have ht := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun s x ↦ w x * W s x) hU h.density_meas h.density_int
    hv.aestronglyMeasurable_restrict_uIoc hlip hL hdiff).2
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hw h.flux_cont
    (by simpa only [min_eq_left hab, max_eq_right hab] using hw')
    (by simpa only [min_eq_left hab, max_eq_right hab] using fun x hx ↦ (hF x hx).hasDerivAt)
    hwi h.flux_deriv_int
  apply ht.congr_deriv
  dsimp only [v]
  rw [intervalIntegral.integral_sub (hAB.sub h.division_int) (h.density_int.const_mul d),
    intervalIntegral.integral_sub hAB h.division_int,
    intervalIntegral.integral_add hneg (hG.const_mul 2), intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, parts, swap]
  ring

end GrowthFragmentation
