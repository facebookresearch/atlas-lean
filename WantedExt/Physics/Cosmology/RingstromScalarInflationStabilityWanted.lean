/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.Cosmology.Common
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # Ringström's future stability of Einstein–nonlinear-scalar-field inflation -/

open Set Filter Real
open scoped Topology ContDiff

namespace WantedExt.Physics.Cosmology

/-- **Ringström's future stability theorem.** Units `c = 8πG = 1`. Let `V` be smooth with
`V(0) = V₀ > 0`, `V'(0) = 0`, `V''(0) > 0`, and `H = √(V₀/3)`. The reference solution of the
Einstein–nonlinear scalar field system `Ric = dφ ⊗ dφ + V(φ) g` (the trace-reversed form of
`G = ∇φ⊗∇φ - (½|∇φ|² + V(φ))g`), `□_g φ = V'(φ)` on `ℝ × T³` is
`g_ref = -dt² + e^{2Ht} |dx|²`, `φ_ref = 0`; it induces on `{t = t₀}` the data
`h = e^{2Ht₀} δ`, `k = H e^{2Ht₀} δ`, `φ₀ = 0`, `φ₁ = 0` (sign convention `k = ∇n`). Fields
on `T³ = ℝ³/ℤ³` are `ℤ³`-periodic smooth fields on `ℝ³` (`cosmoTorusPeriodic`), spacetime
fields are periodic in the spatial coordinates.

There are `k ∈ ℕ` and `ε > 0` such that every smooth periodic solution `(h, k, φ₀, φ₁)` of the
constraint equations (`cosmoHamiltonianConstraint`, `cosmoMomentumConstraint`), with `h`
symmetric positive definite and `k` symmetric, that is `ε`-close in `Cᵏ` to the reference data,
has a development `(g, φ)` on `[t₀, ∞) × T³` (smooth on a neighbourhood of it): a Lorentzian
metric for which `t` is a time function (`g^{tt} < 0`) with spacelike slices, solving the
equations, inducing the data on `{t = t₀}` (where the lapse is `1` and the shift `0`, so that
`k = ½ ∂_t g_{ij}` and `φ₁ = ∂_t φ`), which is future causally geodesically complete; and as
`t → ∞`, uniformly in `x`, `e^{-2Ht} g_{ij}` converges to a smooth Riemannian metric on `T³`,
the lapse tends to `1`, the shift tends to `0`, and `φ`, `∂_t φ` decay exponentially. Closeness
in `Cᵏ` on the compact torus controls the Sobolev norm of the source, so this is a corollary of
the source's statement.

Sources: H. Ringström, "Future stability of the Einstein-non-linear scalar field system",
Inventiones Mathematicae 173 (2008), 123–208, https://doi.org/10.1007/s00222-008-0117-y, main
theorem; H. Friedrich, Comm. Math. Phys. 107 (1986), 587–609,
https://doi.org/10.1007/BF01205488 (the vacuum `Λ > 0` precursor). -/
public theorem_wanted ringstrom_future_stability_scalar_inflation
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) (hV₀ : 0 < V 0) (hV₁ : deriv V 0 = 0)
    (hV₂ : 0 < deriv (deriv V) 0) (t₀ : ℝ) :
    let H := Real.sqrt (V 0 / 3)
    ∃ kₛ : ℕ, ∃ ε > 0, ∀ (h k : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
      (φ₀ φ₁ : (Fin 3 → ℝ) → ℝ),
      (∀ i j, ContDiff ℝ ∞ (fun x => h x i j) ∧ ContDiff ℝ ∞ (fun x => k x i j)) →
      ContDiff ℝ ∞ φ₀ → ContDiff ℝ ∞ φ₁ →
      cosmoTorusPeriodic h → cosmoTorusPeriodic k → cosmoTorusPeriodic φ₀ →
      cosmoTorusPeriodic φ₁ →
      (∀ x, (h x).PosDef ∧ (k x).transpose = k x) →
      cosmoHamiltonianConstraint h k φ₀ φ₁ V → cosmoMomentumConstraint h k φ₀ φ₁ →
      (∀ i j, cosmoCkClose kₛ ε (fun x => h x i j)
          (fun _ => if i = j then exp (2 * H * t₀) else 0) ∧
        cosmoCkClose kₛ ε (fun x => k x i j)
          (fun _ => if i = j then H * exp (2 * H * t₀) else 0)) →
      cosmoCkClose kₛ ε φ₀ (fun _ => 0) → cosmoCkClose kₛ ε φ₁ (fun _ => 0) →
      ∃ (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (φ : (Fin 4 → ℝ) → ℝ) (δ : ℝ), 0 < δ ∧
        (∀ a b, ContDiffOn ℝ ∞ (fun X => g X a b) {X | t₀ - δ < X 0}) ∧
        ContDiffOn ℝ ∞ φ {X | t₀ - δ < X 0} ∧
        (∀ X a b, g X a b = g X b a) ∧
        (∀ X (i : Fin 3), g (X + Pi.single i.succ 1) = g X ∧ φ (X + Pi.single i.succ 1) = φ X) ∧
        (∀ X, t₀ ≤ X 0 → (cosmoSpatial g X).PosDef ∧ (g X)⁻¹ 0 0 < 0) ∧
        (∀ X, t₀ ≤ X 0 → ∀ a b, cosmoCoordRicci g X a b =
          cosmoPartial φ X a * cosmoPartial φ X b + V (φ X) * g X a b) ∧
        (∀ X, t₀ ≤ X 0 → cosmoCoordWave g φ X = deriv V (φ X)) ∧
        (∀ x, g (cosmoPoint t₀ x) 0 0 = -1 ∧ (∀ i : Fin 3, g (cosmoPoint t₀ x) 0 i.succ = 0) ∧
          (∀ i j : Fin 3, g (cosmoPoint t₀ x) i.succ j.succ = h x i j ∧
            (1 / 2) * cosmoPartial (fun Y => g Y i.succ j.succ) (cosmoPoint t₀ x) 0 = k x i j) ∧
          φ (cosmoPoint t₀ x) = φ₀ x ∧ cosmoPartial φ (cosmoPoint t₀ x) 0 = φ₁ x) ∧
        (∀ X W, t₀ ≤ X 0 → cosmoIsFutureCausal g X W →
          ∃ γ v : ℝ → Fin 4 → ℝ, γ 0 = X ∧ v 0 = W ∧ cosmoIsCoordGeodesicOn g γ v (Ici 0) ∧
            ∀ s, 0 ≤ s → t₀ ≤ γ s 0) ∧
        (∃ hinf : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ,
          (∀ i j, ContDiff ℝ ∞ (fun x => hinf x i j)) ∧ (∀ x, (hinf x).PosDef) ∧
          ∀ i j : Fin 3, TendstoUniformly
            (fun t x => exp (-2 * H * t) * g (cosmoPoint t x) i.succ j.succ)
            (fun x => hinf x i j) atTop) ∧
        TendstoUniformly (fun t x => cosmoLapse g (cosmoPoint t x)) (fun _ => 1) atTop ∧
        TendstoUniformly (fun t x => cosmoShiftSq g (cosmoPoint t x)) (fun _ => 0) atTop ∧
        ∃ C μ : ℝ, 0 < μ ∧ ∀ t x, t₀ ≤ t →
          |φ (cosmoPoint t x)| + |cosmoPartial φ (cosmoPoint t x) 0| ≤ C * exp (-μ * t)

end WantedExt.Physics.Cosmology
