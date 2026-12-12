/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.MeasureTheory.Integral.OrbitConvolution
public import MathlibExt.Analysis.Complex.DiscHelgasonTransform
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Convolution in the disc neural field

The normalization of the orbit measure and simultaneous invariance of the interaction kernel
fix the order in which the firing rate and the origin profile enter the convolution. In the
horocyclic reduction the remaining convolution is on the additive real line; its multiplier
uses angular rather than cyclic frequency.
-/

@[expose] public section

open MeasureTheory Complex

namespace PoincareDiscNeuralField

noncomputable local instance : MeasurableSpace UnitDisc := borel UnitDisc

/-- Suppose a measurable group acts on the open disc, its measure projects under `g ↦ g • 0`
to disc area `m`, and the interaction kernel is invariant under simultaneous group action.
If the integrand at `z` for the firing rate `S ∘ v` is a.e. strongly measurable for `m`, the
neural integral is the orbit convolution of `S ∘ v` with the origin profile **on the right**.
`m` may be any measure with this normalization. Integrals use the Bochner convention.
Sources: P. Chossat (2020), Eq. (22), Definition 2 and the change of variables in Proposition 2,
doi:10.1186/s13408-020-0079-y; the factor order here is derived directly from Definition 2. -/
theorem coupling_eq_rate_convolve_profile {G : Type*} [Group G] [MeasurableSpace G]
    [MulAction G UnitDisc] (μ : Measure G) (m : Measure UnitDisc)
    (hμ : MeasurePreserving (fun g : G ↦ g • (0 : UnitDisc)) μ m)
    (w : UnitDisc → UnitDisc → ℝ)
    (hw : ∀ (g : G) (x y : UnitDisc), w (g • x) (g • y) = w x y)
    (S : ℝ → ℝ) (v : UnitDisc → ℝ) (z : UnitDisc)
    (hm : AEStronglyMeasurable (fun y ↦ w z y * S (v y)) m) :
    (∫ y, w z y * S (v y) ∂m) = orbitConvolution μ 0 (S ∘ v) (w · 0) z := by
  rw [← hμ.map_eq] at hm ⊢
  rw [integral_map hμ.measurable.aemeasurable hm]
  exact integral_invariantKernel_eq_orbitConvolution μ 0 w hw (S ∘ v) z

/-- For the horocyclic field with any real gain `μ`, effective kernel `χ : ℝ → ℂ` and real
angular frequency `α`, the mode `exp(iατ)` has linearized multiplier
`−1 + μ ∫ χ(s) exp(−iαs) ds`. The identity holds with the totalized Bochner integral and in
particular for every integrable kernel.
Sources: P. Chossat (2020), §5.2.1, Eq. (27) and the ensuing eigenvalue equation,
doi:10.1186/s13408-020-0079-y. -/
theorem horocyclic_linearized_mode (μ α : ℝ) (χ : ℝ → ℂ) (τ : ℝ) :
    -exp (I * α * τ) + μ * (∫ s : ℝ, χ s * exp (I * α * (τ - s))) =
      (-1 + (μ : ℂ) * ∫ s : ℝ, χ s * exp (-(I * α) * s)) * exp (I * α * τ) := by
  have h (s : ℝ) : χ s * exp (I * α * (τ - s)) =
      (χ s * exp (-(I * α) * s)) * exp (I * α * τ) := by
    rw [show I * α * (τ - s) = -(I * α) * s + I * α * τ by ring, exp_add]
    exact (mul_assoc _ _ _).symm
  simp_rw [h]
  rw [integral_mul_const]
  ring

/-- For a radial distance profile `k`, unit boundary point `b`, complex spectral parameter `ρ`,
and open disc point `x`, the unit-decay neural-field linearization with real gain `μ` multiplies
its plane wave by `−1 + μ * k̃(−ρ,b)`, where `k̃` is the transform of the origin profile.
The identity uses totalized Bochner integrals and in particular holds when they are integrable.
Sources: derived from P. Chossat (2020), Eq. (22), Definition 3 and Proposition 4,
doi:10.1186/s13408-020-0079-y. -/
theorem linearized_radial_mode (k : ℝ → ℂ) (μ : ℝ) (ρ : ℂ) (b : Circle) (x : UnitDisc) :
    -UnitDisc.horocyclicWave ρ b x + (μ : ℂ) *
        UnitDisc.radialConvolution k (fun y ↦ UnitDisc.horocyclicWave ρ b y) x =
      (-1 + (μ : ℂ) * UnitDisc.helgasonTransform (fun y ↦ k (UnitDisc.poincareDistance 0 y))
        (-ρ) b) * UnitDisc.horocyclicWave ρ b x := by
  rw [UnitDisc.radialConvolution_horocyclicWave]
  ring

end PoincareDiscNeuralField
