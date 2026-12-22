/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common

/-! # Global nonlinear stability of Minkowski space for the Einstein–Vlasov system

Coordinates `X = (t, x) ∈ ℝ⁴`. A distribution function on the mass shell of mass `m ≥ 0` is
written `f(X, p)` with `p ∈ ℝ³` the spatial contravariant momentum components, the time
component `p⁰ = p⁰(X, p) > 0` being fixed by the mass shell relation `g(p, p) = -m²`.
-/

@[expose] public section

open Set Filter Topology Matrix Real MeasureTheory
open WantedExt.Physics.BlackHoles
open scoped ContDiff

noncomputable section

namespace WantedExt.Physics.RelativisticMatter

/-- The future mass shell energy: the positive root `p⁰` of
`G₀₀ (p⁰)² + 2 G₀ᵢ pⁱ p⁰ + Gᵢⱼ pⁱ pʲ + m² = 0` for a metric matrix `G` with `G₀₀ < 0`, namely
`p⁰ = (b + √(b² - G₀₀ c)) / (-G₀₀)` with `b = G₀ᵢ pⁱ`, `c = Gᵢⱼ pⁱ pʲ + m²`. -/
def rmMassShellEnergy (m : ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 3 → ℝ) : ℝ :=
  let b := ∑ i : Fin 3, G 0 i.succ * p i
  let c := ∑ i : Fin 3, ∑ j : Fin 3, G i.succ j.succ * p i * p j + m ^ 2
  (b + √(b ^ 2 - G 0 0 * c)) / (-G 0 0)

/-- The full four-momentum `(p⁰(X, p), p)` on the mass shell of `g` at `X`. -/
def rmFourMomentum (m : ℝ) (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (X : Fin 4 → ℝ)
    (p : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Matrix.vecCons (rmMassShellEnergy m (g X) p) p

/-- The Vlasov operator (geodesic spray) on the mass shell:
`X_g f = p^μ ∂_{X^μ} f - Γⁱ_{αβ} p^α p^β ∂_{pⁱ} f`, with `p = (p⁰(X, p), p)`. -/
def rmGeodesicSpray (m : ℝ) (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (f : (Fin 4 → ℝ) → (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  let P := rmFourMomentum m g X p
  fderiv ℝ (fun Y => f Y p) X P -
    fderiv ℝ (fun q => f X q) p
      (fun i => ∑ α, ∑ β, coordChristoffel g X i.succ α β * P α * P β)

/-- The Vlasov energy–momentum tensor
`T_{μν}(X) = ∫ f p_μ p_ν √(-det g) / (-p₀) dp¹ dp² dp³`, with `p_μ = g_{μν} pᵛ`, the integral
over the mass shell with its induced volume form. -/
def rmVlasovStress (m : ℝ) (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (f : (Fin 4 → ℝ) → (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => ∫ p, f X p * (g X *ᵥ rmFourMomentum m g X p) μ *
    (g X *ᵥ rmFourMomentum m g X p) ν * √(-(g X).det) /
      (-(g X *ᵥ rmFourMomentum m g X p) 0)

/-- The weighted Sobolev norm squared
`∑_{k ≤ N} ∫ (1 + |y|²)^{δ + k} ‖D^k f(y)‖² dy` of `f : ℝⁿ → ℝ`, measuring decay at infinity. -/
def rmWeightedSobolevNormSq {n : ℕ} (N : ℕ) (δ : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    ∫ y, (1 + bhEuclidRadius y ^ 2) ^ (δ + k) * ‖iteratedFDeriv ℝ k f y‖ ^ 2

/-- The Schwarzschild spatial metric of mass `m` in isotropic coordinates,
`(1 + m/(2|y|))⁴ δ`, the time-symmetric Schwarzschild data outside a ball. -/
def rmIsotropicSchwarzschildData (m : ℝ) (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 + m / (2 * bhEuclidRadius y)) ^ 4 • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- **Stability of Minkowski space for Einstein–Vlasov (Taylor 2017; Lindblad–Taylor 2020;
Fajman–Joudioux–Smulevici 2021).** Let `m ≥ 0`. There are `N`, a weight `δ > 0` and `ε > 0`
such that for every asymptotically flat initial data set `(ḡ, k, f₀)` on `ℝ³` satisfying the
Einstein–Vlasov constraint equations `R_ḡ + (tr k)² - |k|² = 16π ρ`, `div k - d tr k = 8π J`
(with `ρ`, `J` computed from `f₀`), with `ḡ - δ`, `k` and `f₀` of weighted Sobolev size `< ε`,
and with either
* (Taylor, `m = 0`; Lindblad–Taylor, `m > 0`) `f₀` compactly supported in space and momentum, or
* (Fajman–Joudioux–Smulevici, `m > 0`) `(ḡ, k)` equal to Schwarzschild data of small mass outside
  a ball, with `f₀` small in a velocity-weighted Sobolev norm,
there is a smooth solution `(g, f)` of `G(g) = 8π T[f]`, `X_g f = 0` on `{t ≥ 0}` inducing the
data on `{t = 0}`, future causally geodesically complete, with `g → η` and the energy–momentum
tensor decaying as `t → ∞`.

Sources: M. Taylor, The global nonlinear stability of Minkowski space for the massless
Einstein–Vlasov system, Ann. PDE 3 (2017), Art. 9; H. Lindblad and M. Taylor, Global stability
of Minkowski space for the Einstein–Vlasov system in the harmonic gauge, Arch. Ration. Mech.
Anal. 235 (2020), 517–633; D. Fajman, J. Joudioux and J. Smulevici, The stability of the
Minkowski space for the Einstein–Vlasov system, Anal. PDE 14 (2021), 425–531. -/
public theorem_wanted einstein_vlasov_minkowski_stability (m : ℝ) (hm : 0 ≤ m) :
    ∃ (N : ℕ) (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧
    ∀ (gb k : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (f₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ),
      bhIsSmoothRiemannianOn gb univ → (∀ i j, ContDiff ℝ ∞ (fun y => k y i j)) →
      (∀ y, (k y)ᵀ = k y) →
      ContDiff ℝ ∞ (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => f₀ z.1 z.2) → (∀ y p, 0 ≤ f₀ y p) →
      (let ρ : (Fin 3 → ℝ) → ℝ := fun y => ∫ p, f₀ y p *
          √(m ^ 2 + bhMetricPair (gb y) p p) * √(gb y).det
        let J : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y j =>
          -(∫ p, f₀ y p * (gb y *ᵥ p) j * √(gb y).det)
        ∀ y, bhCoordScalarCurvature gb y + (∑ i, ∑ j, (gb y)⁻¹ i j * k y i j) ^ 2 -
            (∑ i, ∑ j, ∑ a, ∑ b, (gb y)⁻¹ i a * (gb y)⁻¹ j b * k y i j * k y a b) =
              16 * π * ρ y ∧
          ∀ j, ∑ i, ∑ l, (gb y)⁻¹ i l * (bhCoordPartial (fun z => k z i j) y l -
            ∑ q, (coordChristoffel gb y q l i * k y q j + coordChristoffel gb y q l j * k y i q)) -
            bhCoordPartial (fun z => ∑ i, ∑ l, (gb z)⁻¹ i l * k z i l) y j = 8 * π * J y j) →
      (∑ i, ∑ j, (rmWeightedSobolevNormSq N δ
          (fun y => gb y i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) +
        rmWeightedSobolevNormSq (N - 1) (δ + 1) (fun y => k y i j)) +
        rmWeightedSobolevNormSq N δ (fun z : Fin 6 → ℝ =>
          f₀ ![z 0, z 1, z 2] ![z 3, z 4, z 5]) < ε ^ 2) →
      ((∃ R, ∀ y p, R < bhEuclidRadius y ∨ R < bhEuclidRadius p → f₀ y p = 0) ∨
        (0 < m ∧ ∃ (R mS : ℝ), 0 ≤ mS ∧ mS < ε ∧ ∀ y, R < bhEuclidRadius y →
          gb y = rmIsotropicSchwarzschildData mS y ∧ k y = 0)) →
      ∃ (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (f : (Fin 4 → ℝ) → (Fin 3 → ℝ) → ℝ),
        bhIsSmoothLorentzianOn g {X | -1 < X 0} ∧
        (∀ X, 0 ≤ X 0 → bhCoordEinstein g X = (8 * π) • rmVlasovStress m g f X) ∧
        (∀ X p, 0 ≤ X 0 → rmGeodesicSpray m g f X p = 0) ∧
        (∀ y p, f (bhSpacetimePoint 0 y) p = f₀ y p) ∧
        (∀ y, bhInducedMetricSlice g y = gb y ∧ bhInducedSecondFFSlice g y = k y) ∧
        (∀ X W : Fin 4 → ℝ, 0 ≤ X 0 → W ≠ 0 → bhMetricPair (g X) W W ≤ 0 → 0 < W 0 →
          ∃ γ w : ℝ → Fin 4 → ℝ, γ 0 = X ∧ w 0 = W ∧ bhIsGeodesicOn g γ w (Ici 0)) ∧
        (∀ i j, Tendsto (fun t => ⨆ x : Fin 3 → ℝ,
          |g (bhSpacetimePoint t x) i j - bhMinkowski i j|) atTop (𝓝 0)) ∧
        ∀ i j, Tendsto (fun t => ⨆ x : Fin 3 → ℝ,
          |rmVlasovStress m g f (bhSpacetimePoint t x) i j|) atTop (𝓝 0)

end WantedExt.Physics.RelativisticMatter
