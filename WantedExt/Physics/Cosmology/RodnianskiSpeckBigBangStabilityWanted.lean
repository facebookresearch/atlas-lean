/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.Cosmology.Common
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # Rodnianski–Speck stability of quiescent Big Bang singularities -/

open Set Filter Real Polynomial
open scoped Topology ContDiff

namespace WantedExt.Physics.Cosmology

/-- **Stable Big Bang formation in the sub-critical regime.** Spatial dimension `D ≥ 3`, units
`8πG = 1`, Einstein–scalar field system `Ric = dφ ⊗ dφ`, `□_g φ = 0` on `(0, 1] × Tᴰ` (fields on
`Tᴰ` are `ℤᴰ`-periodic on `ℝᴰ`). The generalized Kasner solution is
`g_K = -dt² + ∑ᵢ t^{2qᵢ}(dxⁱ)²` (`cosmoKasnerMetric`), `φ_K = B ln t`, with `∑ qᵢ = 1`,
`∑ qᵢ² + B² = 1`; it is sub-critical when `q_I + q_J - q_K < 1` for all `I < J` and all `K`.
In the sign convention `k = ∇n` (future normal; the source's second fundamental form is `-k`),
it induces on `{t = 1}` the data `h = δ`, `kᵢⱼ = qᵢ δᵢⱼ`, `φ₀ = 0`, `φ₁ = B`, and its slices have
mean curvature `tr k = 1/t`.

There are `kₛ ∈ ℕ` and `ε > 0` such that every smooth periodic solution of the constraints
(`cosmoHamiltonianConstraint` with `V = 0`, `cosmoMomentumConstraint`) with constant mean
curvature `tr_h k = 1`, `h` positive definite and `k` symmetric, `ε`-close in `Cᵏ` to the Kasner
data, has a past development on `(0, 1] × Tᴰ` (smooth near it) in coordinates with zero shift
and positive lapse `N`, in which the slices `{t = const}` have constant mean curvature `1/t`, the
data are induced on `{t = 1}` (`φ₁ = N⁻¹ ∂_t φ`), and as `t ↓ 0`: the eigenvalues of
`t kⁱⱼ(t, x)` converge to `q^∞ᵢ(x)` (stated through the coefficients of the characteristic
polynomial) and `t ∂_t φ(t, x)` to `B^∞(x)`, with `∑ q^∞ᵢ = 1`, `∑ (q^∞ᵢ)² + (B^∞)² = 1`; the
Kretschmann scalar blows up like `t⁻⁴`: `t⁴ R_{αβγδ}R^{αβγδ}` converges uniformly to a
continuous positive function; and every past-directed causal geodesic is past incomplete (it
cannot be continued to all affine parameters inside `t > 0`). `Cᵏ` closeness on the torus
controls the Sobolev norm of the source.

Sources: I. Rodnianski and J. Speck, "A regime of linear stability for the Einstein-scalar field
system with applications to nonlinear Big Bang formation", Annals of Mathematics 187 (2018),
65–156, https://doi.org/10.4007/annals.2018.187.1.2; G. Fournodavlos, I. Rodnianski and
J. Speck, "Stable Big Bang formation for Einstein's equations: the complete sub-critical
regime", J. Amer. Math. Soc. 36 (2023), 827–916, https://arxiv.org/abs/2012.05888, main
theorem. -/
public theorem_wanted rodnianski_speck_stable_big_bang (D : ℕ) (hD : 3 ≤ D)
    (q : Fin D → ℝ) (B : ℝ) (hq₁ : ∑ i, q i = 1) (hq₂ : ∑ i, q i ^ 2 + B ^ 2 = 1)
    (hsub : ∀ I J K : Fin D, I < J → q I + q J - q K < 1) :
    ∃ kₛ : ℕ, ∃ ε > 0, ∀ (h k : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ)
      (φ₀ φ₁ : (Fin D → ℝ) → ℝ),
      (∀ i j, ContDiff ℝ ∞ (fun x => h x i j) ∧ ContDiff ℝ ∞ (fun x => k x i j)) →
      ContDiff ℝ ∞ φ₀ → ContDiff ℝ ∞ φ₁ →
      cosmoTorusPeriodic h → cosmoTorusPeriodic k → cosmoTorusPeriodic φ₀ →
      cosmoTorusPeriodic φ₁ →
      (∀ x, (h x).PosDef ∧ (k x).transpose = k x ∧ ∑ i, ∑ j, (h x)⁻¹ i j * k x i j = 1) →
      cosmoHamiltonianConstraint h k φ₀ φ₁ (fun _ => 0) → cosmoMomentumConstraint h k φ₀ φ₁ →
      (∀ i j, cosmoCkClose kₛ ε (fun x => h x i j) (fun _ => if i = j then 1 else 0) ∧
        cosmoCkClose kₛ ε (fun x => k x i j) (fun _ => if i = j then q i else 0)) →
      cosmoCkClose kₛ ε φ₀ (fun _ => 0) → cosmoCkClose kₛ ε φ₁ (fun _ => B) →
      ∃ (g : (Fin (D + 1) → ℝ) → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)
        (φ : (Fin (D + 1) → ℝ) → ℝ) (δ : ℝ), 0 < δ ∧
        (∀ a b, ContDiffOn ℝ ∞ (fun X => g X a b) {X | 0 < X 0 ∧ X 0 < 1 + δ}) ∧
        ContDiffOn ℝ ∞ φ {X | 0 < X 0 ∧ X 0 < 1 + δ} ∧
        (∀ X a b, g X a b = g X b a) ∧
        (∀ X (i : Fin D), g (X + Pi.single i.succ 1) = g X ∧ φ (X + Pi.single i.succ 1) = φ X) ∧
        (∀ X, 0 < X 0 → X 0 ≤ 1 → g X 0 0 < 0 ∧ (∀ i : Fin D, g X 0 i.succ = 0) ∧
          (cosmoSpatial g X).PosDef ∧ cosmoMeanCurv g X = 1 / X 0 ∧
          (∀ a b, cosmoCoordRicci g X a b = cosmoPartial φ X a * cosmoPartial φ X b) ∧
          cosmoCoordWave g φ X = 0) ∧
        (∀ x, (∀ i j : Fin D, g (cosmoPoint 1 x) i.succ j.succ = h x i j ∧
            cosmoSecondFF g (cosmoPoint 1 x) i j = k x i j) ∧
          φ (cosmoPoint 1 x) = φ₀ x ∧
          cosmoPartial φ (cosmoPoint 1 x) 0 / cosmoLapse g (cosmoPoint 1 x) = φ₁ x) ∧
        (∃ (qinf : (Fin D → ℝ) → Fin D → ℝ) (Binf : (Fin D → ℝ) → ℝ),
          (∀ x, ∑ i, qinf x i = 1 ∧ ∑ i, qinf x i ^ 2 + Binf x ^ 2 = 1) ∧
          (∀ x (m : ℕ), Tendsto (fun t => (Matrix.charpoly (t • ((cosmoSpatial g (cosmoPoint t x))⁻¹
              * cosmoSecondFF g (cosmoPoint t x)))).coeff m) (𝓝[>] 0)
            (𝓝 ((∏ i, (X - C (qinf x i))).coeff m))) ∧
          ∀ x, Tendsto (fun t => t * cosmoPartial φ (cosmoPoint t x) 0) (𝓝[>] 0) (𝓝 (Binf x))) ∧
        (∃ Kinf : (Fin D → ℝ) → ℝ, Continuous Kinf ∧ (∀ x, 0 < Kinf x) ∧
          TendstoUniformly (fun t x => t ^ 4 * coordKretschmann g (cosmoPoint t x)) Kinf
            (𝓝[>] 0)) ∧
        ∀ (Y W : Fin (D + 1) → ℝ), 0 < Y 0 → Y 0 ≤ 1 → cosmoIsFutureCausal g Y (-W) →
          ¬ ∃ γ v : ℝ → Fin (D + 1) → ℝ, γ 0 = Y ∧ v 0 = W ∧
            cosmoIsCoordGeodesicOn g γ v (Ici 0) ∧ ∀ s, 0 ≤ s → 0 < γ s 0

end WantedExt.Physics.Cosmology
