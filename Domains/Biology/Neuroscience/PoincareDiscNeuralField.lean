/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.MeasureTheory.Integral.OrbitConvolution
public import MathlibExt.Analysis.Complex.HelgasonRadialConvolution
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

/-- In the half-plane chart at the unit boundary point `b`, a radial kernel with complex
profile `k` acts on the disc wave of complex parameter `ρ` by its coefficient at `−ρ`.
Thus the neural field with decay one and real linearized gain `μ` has multiplier
`−1 + μ * k̃(−ρ,b)`. Hyperbolic area and the origin `i` are those of this chart. The displayed
identity also respects the zero value of the Bochner integral for nonintegrable functions.
Sources: derived from P. Chossat (2020), Eq. (22), Definition 3 and Proposition 4,
doi:10.1186/s13408-020-0079-y. -/
theorem linearized_radial_mode (k : ℝ → ℂ) (μ : ℝ) (ρ : ℂ) (b : Circle) (p : UpperHalfPlane) :
    -UnitDisc.horocyclicWave ρ b (UnitDisc.boundaryChart b p) + (μ : ℂ) *
        (∫ u : UpperHalfPlane, k (dist p u) * UnitDisc.horocyclicWave ρ b
          (UnitDisc.boundaryChart b u)) =
      (-1 + (μ : ℂ) * UnitDisc.helgasonCoefficient (-ρ) b (fun u ↦ k (dist UpperHalfPlane.I u))) *
        UnitDisc.horocyclicWave ρ b (UnitDisc.boundaryChart b p) := by
  rw [UnitDisc.radialIntegral_horocyclicWave]
  simp only [UnitDisc.helgasonCoefficient, neg_neg]
  ring

end PoincareDiscNeuralField
