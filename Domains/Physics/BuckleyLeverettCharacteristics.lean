/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp


/-!
# Buckley–Leverett characteristics before shocks

For a jointly continuously differentiable saturation field on an open space-time domain,
a continuously differentiable fractional flow on an open saturation domain containing the
field's values, positive constant porosity and constant total flux, the saturation equation
gives zero derivative of saturation along a continuously differentiable characteristic on an
open time domain, with the characteristic staying in the space-time domain. When the time domain
is also preconnected and contains the reference time, saturation equals its reference value and
the characteristic is affine. Zero total flux is allowed. The proof uses the chain rule and
constancy of functions with zero derivative. Shocks, entropy solutions and the Welge construction
are outside this result.

## Main results

- `WantedExt.Physics.buckley_leverett_characteristics_before_shocks`: zero derivative and
  constancy of saturation along a characteristic, and its straight-line formula.

## References

- PERM Inc., *Fundamentals of Fluid Flow in Porous Media*, Chapter 4,
  “Buckley-Leverett Theory”, fractional flow, model assumptions and the frontal advance equation.
  <https://perminc.com/resources/fundamentals-of-fluid-flow-in-porous-media/chapter-4-immiscible-displacement/buckley-leverett-theory/>
-/

public section

open Set

namespace WantedExt.Physics

/-- **Buckley–Leverett characteristics before shocks.** Let `S t x` be a jointly `C¹`
saturation field on an open shock-free space-time domain `Ω`, with values in an open saturation
domain `J` on which the fractional flow `f` is `C¹`. For constant porosity `φ > 0` and constant
total flux `q` (possibly zero), assume `φ S_t + (q f(S))_x = 0`, the saturation equation supplied
by `Engineering.Resource.ImmiscibleDisplacement.immiscible_displacement_and_fractional_flow`.
Let `x` be a `C¹` curve on an open connected time interval `T`, remaining in `Ω` and satisfying
`x'(t) = q f'(S(t, x(t))) / φ`.

Then `S(t, x(t))` has derivative zero and equals its value at any reference time `t₀ ∈ T`.
The curve is the straight line
`x(t) = x(t₀) + (t - t₀) * q * f'(S(t₀, x(t₀))) / φ`, the frontal advance equation.
Connectedness of the time interval is explicit so that constancy holds along the whole curve.
Shocks, entropy solutions and the Welge construction are outside this statement.

Source: PERM Inc., *Fundamentals of Fluid Flow in Porous Media*, Chapter 4,
“Buckley-Leverett Theory”, fractional flow, model assumptions and the frontal advance equation.
<https://perminc.com/resources/fundamentals-of-fluid-flow-in-porous-media/chapter-4-immiscible-displacement/buckley-leverett-theory/> -/
public theorem buckley_leverett_characteristics_before_shocks
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {J T : Set ℝ} (hJ : IsOpen J)
    (hT : IsOpen T) (hTconnected : IsPreconnected T) {t₀ φ q : ℝ}
    (ht₀ : t₀ ∈ T) (hφ : 0 < φ) (S : ℝ → ℝ → ℝ) (f x : ℝ → ℝ)
    (hS : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => S p.1 p.2) Ω)
    (hSrange : ∀ p ∈ Ω, S p.1 p.2 ∈ J) (hf : ContDiffOn ℝ 1 f J)
    (hPDE : ∀ p ∈ Ω,
      φ * deriv (fun τ => S τ p.2) p.1 + deriv (fun y => q * f (S p.1 y)) p.2 = 0)
    (hx : ContDiffOn ℝ 1 x T) (hcurve : ∀ t ∈ T, (t, x t) ∈ Ω)
    (hcharacteristic : ∀ t ∈ T, deriv x t = q * deriv f (S t (x t)) / φ) :
    ∀ t ∈ T, HasDerivAt (fun τ => S τ (x τ)) 0 t ∧
      S t (x t) = S t₀ (x t₀) ∧
      x t = x t₀ + (t - t₀) * q * deriv f (S t₀ (x t₀)) / φ
    := by
  have hxAt (t : ℝ) (ht : t ∈ T) : DifferentiableAt ℝ x t :=
    (hx.differentiableOn_one t ht).differentiableAt (hT.mem_nhds ht)
  have hzero (t : ℝ) (ht : t ∈ T) : HasDerivAt (fun τ => S τ (x τ)) 0 t := by
    have hp := hcurve t ht
    have hfield := ((hS.differentiableOn_one _ hp).differentiableAt
      (hΩ.mem_nhds hp)).hasFDerivAt
    let L := fderiv ℝ (fun p : ℝ × ℝ => S p.1 p.2) (t, x t)
    have htime : HasDerivAt (fun τ => S τ (x t)) (L (1, 0)) t :=
      hfield.comp_hasDerivAt (f := fun τ : ℝ => (τ, x t)) t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (x t)))
    have hspace : HasDerivAt (fun y => S t y) (L (0, 1)) (x t) :=
      hfield.comp_hasDerivAt (f := fun y : ℝ => (t, y)) (x t)
        ((hasDerivAt_const (x t) t).prodMk (hasDerivAt_id (x t)))
    have hfAt := ((hf.differentiableOn_one _ (hSrange _ hp)).differentiableAt
      (hJ.mem_nhds (hSrange _ hp))).hasDerivAt
    have hflux : HasDerivAt (fun y => q * f (S t y))
        (q * (deriv f (S t (x t)) * L (0, 1))) (x t) :=
      (hfAt.comp (x t) hspace).const_mul q
    have hpde : φ * L (1, 0) + q * (deriv f (S t (x t)) * L (0, 1)) = 0 := by
      simpa only [htime.deriv, hflux.deriv] using hPDE (t, x t) hp
    have hvelocity : (1, deriv x t) = (1, 0) + deriv x t • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    have hsum : L (1, deriv x t) = L (1, 0) + deriv x t * L (0, 1) := by
      rw [hvelocity, map_add, map_smul]
      simp only [smul_eq_mul]
    have hz : L (1, deriv x t) = 0 := by
      rw [hsum, hcharacteristic t ht]
      apply mul_left_cancel₀ hφ.ne'
      calc
        φ * (L (1, 0) + q * deriv f (S t (x t)) / φ * L (0, 1)) =
            φ * L (1, 0) + q * (deriv f (S t (x t)) * L (0, 1)) := by
          field_simp [hφ.ne']
        _ = φ * 0 := by simpa only [mul_zero] using hpde
    have hchain : HasDerivAt (fun τ => S τ (x τ)) (L (1, deriv x t)) t :=
      hfield.comp_hasDerivAt (f := fun τ : ℝ => (τ, x τ)) t
        ((hasDerivAt_id t).prodMk (hxAt t ht).hasDerivAt)
    simpa only [hz] using hchain
  have hconstant (t : ℝ) (ht : t ∈ T) : S t (x t) = S t₀ (x t₀) :=
    hT.is_const_of_deriv_eq_zero hTconnected
      (fun τ hτ => (hzero τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (hzero τ hτ).deriv) ht ht₀
  let v := q * deriv f (S t₀ (x t₀)) / φ
  have hline (t : ℝ) : HasDerivAt (fun τ => x t₀ + (τ - t₀) * v) v t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).sub_const t₀).mul_const v).const_add (x t₀)
  have heq : EqOn x (fun τ => x t₀ + (τ - t₀) * v) T :=
    hT.eqOn_of_deriv_eq hTconnected hx.differentiableOn_one
      (fun τ _ => (hline τ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => by rw [hcharacteristic τ hτ, hconstant τ hτ, (hline τ).deriv])
      ht₀ (by simp)
  intro t ht
  refine ⟨hzero t ht, hconstant t ht, ?_⟩
  simpa only [v, mul_div_assoc, mul_assoc] using heq ht

end WantedExt.Physics
