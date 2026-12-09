/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The Schwarzschild criterion for convective stability

The theorem gives the density and buoyancy linearizations, the strict stability criterion,
the harmonic solution of the constant-coefficient parcel equation, the radiative criterion,
and the monatomic entropy implication under its additional entropy hypothesis.

Sources: O. R. Pols, *Stellar Structure and Evolution*, Utrecht University lecture notes
(September 2011), Sections 5.5.1–5.5.2, Eqs. (5.40)–(5.50), Fig. 5.3, Eq. (5.54) and the
buoyancy acceleration following it;
https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter5-6.pdf.
Queen's University Belfast, PHY412 *Stellar Structure and Evolution*, Lecture 4, convection;
https://star.pst.qub.ac.uk/~sjs/teaching/stellarevol/index.html.
-/

open Filter Topology

namespace MathlibExt.Physics

private theorem temperature_hasDerivAt (f : ℝ → ℝ) (r d : ℝ)
    (hpos : 0 < f r) (hcont : ContinuousAt f r)
    (hlog : HasDerivAt (fun t => Real.log (f t)) d r) :
    HasDerivAt f (f r * d) r := by
  have heq : f =ᶠ[𝓝 r] (fun t => Real.exp (Real.log (f t))) := by
    filter_upwards [hcont.eventually (eventually_gt_nhds hpos)] with t ht
    exact (Real.exp_log ht).symm
  simpa only [Real.exp_log hpos] using hlog.exp.congr_of_eventuallyEq heq

private theorem harmonic_solution (N : ℝ) (hN : 0 < N) (x : ℝ → ℝ)
    (hx : ContDiff ℝ 2 x) (hode : ∀ t, deriv (deriv x) t = -(N ^ 2) * x t) :
    ∀ t, x t = x 0 * Real.cos (N * t) + deriv x 0 / N * Real.sin (N * t) := by
  let C : ℝ → ℝ := fun t => N * x t * Real.cos (N * t) - deriv x t * Real.sin (N * t)
  let S : ℝ → ℝ := fun t => N * x t * Real.sin (N * t) + deriv x t * Real.cos (N * t)
  have hd (t : ℝ) : HasDerivAt x (deriv x t) t :=
    (hx.differentiable (by norm_num) t).hasDerivAt
  have hv (t : ℝ) : HasDerivAt (deriv x) (-(N ^ 2) * x t) t := by
    simpa only [hode t] using (hx.differentiable_deriv_two t).hasDerivAt
  have hc (t : ℝ) : HasDerivAt (fun t : ℝ => Real.cos (N * t))
      (-Real.sin (N * t) * N) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul N).cos
  have hs (t : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (N * t))
      (Real.cos (N * t) * N) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul N).sin
  have hC (t : ℝ) : HasDerivAt C 0 t := by
    convert (((hd t).const_mul N).mul (hc t)).sub ((hv t).mul (hs t)) using 1
    ring
  have hS (t : ℝ) : HasDerivAt S 0 t := by
    convert (((hd t).const_mul N).mul (hs t)).add ((hv t).mul (hc t)) using 1
    ring
  have hCval (t : ℝ) : C t = N * x 0 := by
    have he := is_const_of_deriv_eq_zero (fun t => (hC t).differentiableAt)
      (fun t => (hC t).deriv) t 0
    simpa [C] using he
  have hSval (t : ℝ) : S t = deriv x 0 := by
    have he := is_const_of_deriv_eq_zero (fun t => (hS t).differentiableAt)
      (fun t => (hS t).deriv) t 0
    simpa [S] using he
  intro t
  have hr : N * x t = C t * Real.cos (N * t) + S t * Real.sin (N * t) := by
    calc
      N * x t = N * x t * (Real.cos (N * t) ^ 2 + Real.sin (N * t) ^ 2) := by
        rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = C t * Real.cos (N * t) + S t * Real.sin (N * t) := by dsimp [C, S]; ring
  rw [hCval, hSval] at hr
  apply (mul_left_cancel₀ hN.ne')
  calc
    N * x t = N * x 0 * Real.cos (N * t) + deriv x 0 * Real.sin (N * t) := hr
    _ = N * (x 0 * Real.cos (N * t) + deriv x 0 / N * Real.sin (N * t)) := by
      field_simp

/-- The first-order Schwarzschild criterion for a chemically homogeneous ideal-gas layer.
The surroundings and parcel have densities `ρ` and `ρb`, temperatures `T` and `Tb`, the same
pressure `P`, and the same positive constant molecular weight `μ` (no ionization change).
At `r₀` they are in equilibrium. Hydrostatic balance is `P' = -ρ g`, and
`(log P)' = -1 / Hₚ`, where `g > 0` and `Hₚ > 0`. The logarithmic temperature derivatives
specify `nabla = d log T / d log P` and `nablaAd = (d log Tb / d log P)ₛ` along the parcel's
reversible constant-entropy path `s`. Positive pressure and temperature and continuity at
equilibrium are explicit local regularity assumptions.

The relative density excess `ε` has derivative `(nablaAd - nabla) / Hₚ` at equilibrium. Thus its
linearization `δρ` is `(nablaAd - nabla) δr / Hₚ`. The pressure-force buoyancy model is
`b r = g (ρ r / ρb r - 1)`; its first-order linearization `a` satisfies
`a δr = -g δρ δr`. Strict stability means that this acceleration opposes every
nonzero displacement; it holds exactly when `nabla < nablaAd`.

With these coefficients constant, no drag and stationary surroundings, every twice
continuously differentiable solution of `x'' = a x` in the stable case is harmonic with
positive angular frequency `N`, where `N² = (g / Hₚ) (nablaAd - nabla)`. Release from rest gives
`x t = x 0 cos (N t)`, including the initial equilibrium at zero displacement.

For radiative diffusion, write the outward radiative flux as `Frad = K nabla`, with the positive
local diffusion factor `K`, and define `nablaRad = F / K` from the total flux `F`. If radiation
carries all the flux, `Frad = F`, then `nabla = nablaRad`; upward displacements are accelerated
outward exactly when `nablaRad > nablaAd`. For a monatomic ideal gas without radiation entropy,
the per-particle entropy along the parcel is
`s = kB ((5 / 2) log Tb - log P) + s₀`; its constancy gives `nablaAd = 2 / 5`.

From the constant-coefficient parcel equation we derive the harmonic solution here, including its
release-from-rest case. The value `nablaAd = 2 / 5` is derived here assuming the displayed monatomic
entropy law on a neighbourhood of `r₀`; the law itself is not proved here.

Sources for the convection criterion and its physical setup: O. R. Pols, *Stellar Structure and
Evolution*, Utrecht University lecture notes (September 2011), Sections 5.5.1–5.5.2, Eqs.
(5.40)–(5.50), Fig. 5.3, Eq. (5.54) and the buoyancy acceleration following it;
https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter5-6.pdf. Queen's University
Belfast, PHY412 *Stellar Structure and Evolution*, Lecture 4, convection;
https://star.pst.qub.ac.uk/~sjs/teaching/stellarevol/index.html. -/
public theorem schwarzschild_criterion
    (P T Tb ρ ρb s : ℝ → ℝ) (r₀ g Hₚ μ mᵤ kB nabla nablaAd : ℝ)
    (hg : 0 < g) (hH : 0 < Hₚ) (hμ : 0 < μ) (hm : 0 < mᵤ) (hk : 0 < kB)
    (hPpos : 0 < P r₀) (hTpos : 0 < T r₀) (hEq : Tb r₀ = T r₀)
    (hTcont : ContinuousAt T r₀) (hTbcont : ContinuousAt Tb r₀)
    (hGas : ∀ r, ρ r = μ * mᵤ * P r / (kB * T r))
    (hBlobGas : ∀ r, ρb r = μ * mᵤ * P r / (kB * Tb r))
    (hHydrostatic : HasDerivAt P (-ρ r₀ * g) r₀)
    (hScale : HasDerivAt (fun r => Real.log (P r)) (-1 / Hₚ) r₀)
    (hGradient : HasDerivAt (fun r => Real.log (T r)) (-nabla / Hₚ) r₀)
    (hBlobGradient : HasDerivAt (fun r => Real.log (Tb r)) (-nablaAd / Hₚ) r₀)
    (hAdiabatic : ∀ᶠ r in 𝓝 r₀, s r = s r₀) :
    let ε : ℝ → ℝ := fun r => (ρb r - ρ r) / ρ r
    let b : ℝ → ℝ := fun r => g * (ρ r / ρb r - 1)
    let δρ : ℝ → ℝ := fun δr => deriv ε r₀ * δr
    let a : ℝ → ℝ := fun δr => deriv b r₀ * δr
    ε r₀ = 0 ∧
    HasDerivAt ε ((nablaAd - nabla) / Hₚ) r₀ ∧
    HasDerivAt b (-g * ((nablaAd - nabla) / Hₚ)) r₀ ∧
    (∀ δr, δρ δr = (nablaAd - nabla) * δr / Hₚ ∧ a δr = -g * δρ δr) ∧
    ((∀ δr, δr ≠ 0 → δr * a δr < 0) ↔ nabla < nablaAd) ∧
    (nabla < nablaAd → ∃ N : ℝ, 0 < N ∧ N ^ 2 = (g / Hₚ) * (nablaAd - nabla) ∧
      ∀ x : ℝ → ℝ, ContDiff ℝ 2 x → (∀ t, deriv (deriv x) t = a (x t)) →
        (∀ t, x t = x 0 * Real.cos (N * t) + deriv x 0 / N * Real.sin (N * t)) ∧
        (deriv x 0 = 0 → ∀ t, x t = x 0 * Real.cos (N * t))) ∧
    (∀ K Frad F : ℝ, 0 < K → Frad = K * nabla → Frad = F →
      let nablaRad : ℝ := F / K
      nabla = nablaRad ∧ ((∀ δr, 0 < δr → 0 < a δr) ↔ nablaAd < nablaRad)) ∧
    ((∃ s₀ : ℝ, ∀ᶠ r in 𝓝 r₀,
      s r = kB * ((5 / 2 : ℝ) * Real.log (Tb r) - Real.log (P r)) + s₀) →
      nablaAd = (2 / 5 : ℝ))
    := by
  let ε : ℝ → ℝ := fun r => (ρb r - ρ r) / ρ r
  let b : ℝ → ℝ := fun r => g * (ρ r / ρb r - 1)
  have hTbpos : 0 < Tb r₀ := hEq.symm ▸ hTpos
  have hTd := temperature_hasDerivAt T r₀ (-nabla / Hₚ) hTpos hTcont hGradient
  have hBd := temperature_hasDerivAt Tb r₀ (-nablaAd / Hₚ) hTbpos hTbcont hBlobGradient
  have hPlocal := hHydrostatic.continuousAt.eventually (eventually_gt_nhds hPpos)
  have hTlocal := hTcont.eventually (eventually_gt_nhds hTpos)
  have hBlocal := hTbcont.eventually (eventually_gt_nhds hTbpos)
  have heqε : ε =ᶠ[𝓝 r₀] (fun r => T r / Tb r - 1) := by
    filter_upwards [hPlocal, hTlocal, hBlocal] with r hp ht hb
    dsimp [ε]
    rw [hGas r, hBlobGas r]
    field_simp [hμ.ne', hm.ne', hk.ne', hp.ne', ht.ne', hb.ne']
  have heqb : b =ᶠ[𝓝 r₀] (fun r => g * (Tb r / T r - 1)) := by
    filter_upwards [hPlocal, hTlocal, hBlocal] with r hp ht hb
    dsimp [b]
    rw [hGas r, hBlobGas r]
    field_simp [hμ.ne', hm.ne', hk.ne', hp.ne', ht.ne', hb.ne']
  have hε : HasDerivAt ε ((nablaAd - nabla) / Hₚ) r₀ := by
    convert ((hTd.div hBd hTbpos.ne').sub_const 1).congr_of_eventuallyEq heqε using 1
    rw [hEq]
    field_simp
    ring
  have hb : HasDerivAt b (-g * ((nablaAd - nabla) / Hₚ)) r₀ := by
    convert (((hBd.div hTd hTpos.ne').sub_const 1).const_mul g).congr_of_eventuallyEq
      heqb using 1
    rw [hEq]
    field_simp
    ring
  have ha (d : ℝ) : deriv b r₀ * d = -g * ((nablaAd - nabla) / Hₚ) * d := by
    rw [hb.deriv]
  dsimp only
  refine ⟨?_, hε, hb, ?_, ?_, ?_, ?_, ?_⟩
  · change ε r₀ = 0
    rw [heqε.eq_of_nhds, hEq, div_self hTpos.ne', sub_self]
  · intro d
    rw [hε.deriv, hb.deriv]
    constructor <;> ring
  · constructor
    · intro h
      have hh := h 1 one_ne_zero
      rw [ha] at hh
      simp only [one_mul, mul_one] at hh
      have hd : 0 < (nablaAd - nabla) / Hₚ := by nlinarith
      have := (div_pos_iff_of_pos_right hH).mp hd
      linarith
    · intro h d hd
      rw [ha]
      have hc : 0 < g * ((nablaAd - nabla) / Hₚ) :=
        mul_pos hg (div_pos (sub_pos.mpr h) hH)
      have hs : 0 < d ^ 2 := sq_pos_of_ne_zero hd
      nlinarith [mul_pos hc hs]
  · intro hstable
    have hq : 0 < (g / Hₚ) * (nablaAd - nabla) :=
      mul_pos (div_pos hg hH) (sub_pos.mpr hstable)
    let N := Real.sqrt ((g / Hₚ) * (nablaAd - nabla))
    have hN : 0 < N := Real.sqrt_pos.mpr hq
    have hNsq : N ^ 2 = (g / Hₚ) * (nablaAd - nabla) := Real.sq_sqrt hq.le
    refine ⟨N, hN, hNsq, ?_⟩
    intro x hx hode
    have hode' (t : ℝ) : deriv (deriv x) t = -(N ^ 2) * x t := by
      rw [hode, ha, hNsq]
      ring
    have hsol := harmonic_solution N hN x hx hode'
    refine ⟨hsol, ?_⟩
    intro hrest t
    simpa only [hrest, zero_div, zero_mul, add_zero] using hsol t
  · intro K Frad F hK hrad hflux
    have hn : nabla = F / K := by rw [← hflux, hrad]; field_simp
    refine ⟨hn, ?_⟩
    rw [← hn]
    constructor
    · intro h
      have hh := h 1 zero_lt_one
      rw [ha] at hh
      simp only [mul_one] at hh
      have hd : (nablaAd - nabla) / Hₚ < 0 := by nlinarith
      have := (div_lt_iff₀ hH).mp hd
      linarith
    · intro h d hd
      rw [ha]
      have hc : 0 < g * ((nabla - nablaAd) / Hₚ) :=
        mul_pos hg (div_pos (sub_pos.mpr h) hH)
      have he : -g * ((nablaAd - nabla) / Hₚ) * d =
          (g * ((nabla - nablaAd) / Hₚ)) * d := by ring
      rw [he]
      exact mul_pos hc hd
  · rintro ⟨s₀, hs⟩
    have hsderiv : HasDerivAt s
        (kB * ((5 / 2 : ℝ) * (-nablaAd / Hₚ) - (-1 / Hₚ))) r₀ :=
      (((hBlobGradient.const_mul (5 / 2 : ℝ)).sub hScale).const_mul kB).add_const s₀
        |>.congr_of_eventuallyEq hs
    have hsconst : HasDerivAt s 0 r₀ :=
      (hasDerivAt_const r₀ (s r₀)).congr_of_eventuallyEq hAdiabatic
    have he := hsderiv.unique hsconst
    have hz : (5 / 2 : ℝ) * (-nablaAd / Hₚ) - (-1 / Hₚ) = 0 :=
      (mul_eq_zero.mp he).resolve_left hk.ne'
    have hnum : -(5 / 2 : ℝ) * nablaAd + 1 = 0 := by
      have heq : (5 / 2 : ℝ) * (-nablaAd / Hₚ) - (-1 / Hₚ) =
          (-(5 / 2 : ℝ) * nablaAd + 1) / Hₚ := by ring
      rw [heq] at hz
      exact (div_eq_zero_iff.mp hz).resolve_right hH.ne'
    linarith

end MathlibExt.Physics
