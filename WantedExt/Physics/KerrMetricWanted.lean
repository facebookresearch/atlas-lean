/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The Kerr metric in Boyer–Lindquist coordinates

Points of `ℝ⁴` are written `x : Fin 4 → ℝ`. A metric in coordinates is a function
`g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ` giving its components `g x i j`; partial derivatives
are `∂ₖ f x = fderiv ℝ f x (Pi.single k 1)`.
-/

open Set Filter Topology Asymptotics Matrix
open scoped ContDiff

namespace WantedExt.Physics

open Real

@[expose] public section

/-- The Christoffel symbols `Γⁱⱼₖ = ½ gⁱˡ (∂ⱼ gₗₖ + ∂ₖ gₗⱼ - ∂ₗ gⱼₖ)` of a metric `g` given in
coordinates on `ℝⁿ`, with `gⁱˡ` the entries of the inverse matrix `(g x)⁻¹`. -/
noncomputable def coordChristoffel {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  (1 / 2) * ∑ l, (g x)⁻¹ i l *
    (fderiv ℝ (fun y => g y l k) x (Pi.single j 1) + fderiv ℝ (fun y => g y l j) x (Pi.single k 1)
      - fderiv ℝ (fun y => g y j k) x (Pi.single l 1))

/-- The Riemann tensor `Rⁱⱼₖₗ = ∂ₖ Γⁱₗⱼ - ∂ₗ Γⁱₖⱼ + Γⁱₖₘ Γᵐₗⱼ - Γⁱₗₘ Γᵐₖⱼ` of a metric `g` given in
coordinates on `ℝⁿ`. -/
noncomputable def coordRiemann {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i j k l : Fin n) : ℝ :=
  fderiv ℝ (fun y => coordChristoffel g y i l j) x (Pi.single k 1) -
    fderiv ℝ (fun y => coordChristoffel g y i k j) x (Pi.single l 1) +
    ∑ m, (coordChristoffel g x i k m * coordChristoffel g x m l j -
      coordChristoffel g x i l m * coordChristoffel g x m k j)

/-- The Kretschmann scalar `K = R_{ijkl} R^{ijkl} = g_{ip} g^{jq} g^{kr} g^{ls} R^i_{jkl} R^p_{qrs}`
of a metric `g` given in coordinates on `ℝⁿ`. -/
noncomputable def coordKretschmann {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, ∑ r, ∑ s,
    g x i p * (g x)⁻¹ j q * (g x)⁻¹ k r * (g x)⁻¹ l s * coordRiemann g x i j k l *
      coordRiemann g x p q r s

/-- The Kerr function `Σ = r ^ 2 + a ^ 2 * cos θ ^ 2`. -/
noncomputable def kerrSigma (a r θ : ℝ) : ℝ := r ^ 2 + a ^ 2 * cos θ ^ 2

/-- The Kerr function `Δ = r ^ 2 - 2 * M * r + a ^ 2`. -/
def kerrDelta (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

/-- The Boyer–Lindquist chart of the Kerr metric: the open set of `x = (t, r, θ, φ)` with
`θ ∈ (0, π)`, `Σ ≠ 0` and `Δ ≠ 0`. The coordinate `φ` is taken in `ℝ`; the metric does not depend
on it, so it descends to `φ ∈ ℝ/2πℤ`. -/
def kerrChart (M a : ℝ) : Set (Fin 4 → ℝ) :=
  {x | x 2 ∈ Ioo 0 π ∧ kerrSigma a (x 1) (x 2) ≠ 0 ∧ kerrDelta M a (x 1) ≠ 0}

/-- The components of the Kerr metric with mass `M` and rotation parameter `a` in Boyer–Lindquist
coordinates `x = (t, r, θ, φ)`, in units `G = c = 1` and signature `(-, +, +, +)`:
`g = -(1 - 2Mr/Σ) dt² - (4Mar sin²θ/Σ) dt dφ + (Σ/Δ) dr² + Σ dθ²
  + (r² + a² + 2Ma²r sin²θ/Σ) sin²θ dφ²`. -/
noncomputable def kerrMetric (M a : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let θ := x 2
  let S := kerrSigma a r θ
  let D := kerrDelta M a r
  !![-(1 - 2 * M * r / S), 0, 0, -(2 * M * a * r * sin θ ^ 2 / S);
     0, S / D, 0, 0;
     0, 0, S, 0;
     -(2 * M * a * r * sin θ ^ 2 / S), 0, 0, (r ^ 2 + a ^ 2 + 2 * M * a ^ 2 * r * sin θ ^ 2 / S) *
       sin θ ^ 2]

/-- The components of the Kerr metric in ingoing Kerr coordinates `y = (v, r, θ, φ̃)`:
`g = -(1 - 2Mr/Σ) (dv - a sin²θ dφ̃)² + 2 (dv - a sin²θ dφ̃) (dr - a sin²θ dφ̃)
  + Σ (dθ² + sin²θ dφ̃²)`. It is related to `kerrMetric` by `dv = dt + (r² + a²)/Δ dr` and
`dφ̃ = dφ + a/Δ dr`, and has no `1/Δ`. -/
noncomputable def kerrMetricIngoing (M a : ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := y 1
  let θ := y 2
  let S := kerrSigma a r θ
  !![-(1 - 2 * M * r / S), 1, 0, -(2 * M * a * r * sin θ ^ 2 / S);
     1, 0, 0, -(a * sin θ ^ 2);
     0, 0, S, 0;
     -(2 * M * a * r * sin θ ^ 2 / S), -(a * sin θ ^ 2), 0,
       S * sin θ ^ 2 + a ^ 2 * sin θ ^ 4 + 2 * M * a ^ 2 * r * sin θ ^ 4 / S]

end

/-- **The Kerr metric in Boyer–Lindquist coordinates.** Units `G = c = 1`, signature
`(-, +, +, +)`. Let `M > 0` and `a ∈ ℝ`, put `Σ = r² + a² cos² θ` (`kerrSigma`) and
`Δ = r² - 2Mr + a²` (`kerrDelta`), and let `g = kerrMetric M a` be the components
`g = -(1 - 2Mr/Σ) dt² - (4Mar sin²θ/Σ) dt dφ + (Σ/Δ) dr² + Σ dθ²
  + (r² + a² + 2Ma²r sin²θ/Σ) sin²θ dφ²` on the chart `kerrChart M a` of `(t, r, θ, φ)` with
`θ ∈ (0, π)`, `Σ ≠ 0`, `Δ ≠ 0`. Its angular momentum is `J = a M`. Then:

* the chart is open, and on it `g` is a smooth Lorentzian metric of signature `(-, +, +, +)`: at
  each point some invertible `P` has `Pᵀ g P = diag(-1, 1, 1, 1)`;
* `∂_t` and `∂_φ` are Killing fields: the components of `g` do not depend on `t` or `φ` (so the
  translations in `t` and `φ` are isometries, and `φ` may be taken in `ℝ/2πℤ`), and for these
  constant vector fields the Killing equation reduces to `∂_t gᵢⱼ = ∂_φ gᵢⱼ = 0`;
* `M` is the mass and `J = a M` the angular momentum: as `r → ∞` at fixed `θ`,
  `g_tt = -1 + 2M/r + O(1/r²)` and `g_tφ = -2J sin²θ/r + O(1/r²)`;
* `a > 0` means rotation in the direction of increasing `φ`: for `r > 0` the frame-dragging angular
  velocity `ω = -g_tφ / g_φφ` has the sign of `a`;
* `a ↦ -a` together with `φ ↦ -φ` leaves `g` unchanged;
* for `a ≠ 0` and `θ ∈ (0, π)`, `Σ = 0` exactly at `r = 0`, `θ = π/2`, and this ring is a
  curvature singularity: the Kretschmann scalar of `g` tends to `+∞` as `r → 0` (through
  `r ≠ 0`) in the equatorial plane `θ = π/2`; for `a = 0`, `Σ = r²`, vanishing at `r = 0` for
  every `θ`;
* for `a ≠ 0`, `Δ = 0` exactly at `r = M ± √(M² - a²)` when `|a| ≤ M`, and never when `|a| > M`;
  for `a = 0`, `Δ = r (r - 2M)`;
* the zeros of `Δ` (for every `a`, including `r = 2M` when `a = 0`) are coordinate singularities:
  the ingoing Kerr form `kerrMetricIngoing M a` is smooth and Lorentzian at every point with
  `θ ∈ (0, π)` and `Σ ≠ 0`, including where `Δ = 0`, and on the chart its pullback under
  `dv = dt + (r² + a²)/Δ dr`, `dφ̃ = dφ + a/Δ dr` (Jacobian `Jac`, at any point with the same `r`
  and `θ`, as the ingoing components depend only on `r` and `θ`) is `g`;
* for `a = 0`, the Kretschmann scalar of `g` is `48 M² / r⁶` on the chart, and it diverges as
  `r → 0`: `r = 0` is the Schwarzschild curvature singularity.

The coordinate-singularity clause states the regularity of the ingoing form cited by Teukolsky;
horizons and extremality are treated separately. The ring-singularity clause uses the standard
Kerr Kretschmann scalar, which equals `48 M² / r⁶` on the equator `θ = π/2`.

Sources: R. P. Kerr, "Gravitational field of a spinning mass as an example of algebraically
special metrics", Phys. Rev. Lett. 11 (1963), 237–238; R. H. Boyer and R. W. Lindquist, "Maximal
analytic extension of the Kerr metric", J. Math. Phys. 8 (1967), 265–281; S. A. Teukolsky,
"The Kerr metric", Class. Quantum Grav. 32 (2015), 124006, arXiv:1410.2130v2, §2, Eqs. (2.1)
and (2.7) and the paragraph after (2.7); D. Tong, *General Relativity*, Cambridge Part III lecture
notes (2019), §6.1.2, Eq. (6.3), and §6.3.2. -/
public theorem_wanted kerrMetric_boyerLindquist {M : ℝ} (hM : 0 < M) (a : ℝ) :
    let g := kerrMetric M a
    let J := a * M
    let η : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![-1, 1, 1, 1]
    let IsLorentzian : Matrix (Fin 4) (Fin 4) ℝ → Prop := fun A =>
      ∃ P : Matrix (Fin 4) (Fin 4) ℝ, IsUnit P ∧ Pᵀ * A * P = η
    -- the chart is open; `g` is a smooth Lorentzian metric on it
    IsOpen (kerrChart M a) ∧
    (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (kerrChart M a)) ∧
    (∀ x ∈ kerrChart M a, IsLorentzian (g x)) ∧
    -- `∂_t` and `∂_φ` are Killing fields
    (∀ x : Fin 4 → ℝ, ∀ s : ℝ,
      g (x + s • Pi.single 0 1) = g x ∧ g (x + s • Pi.single 3 1) = g x) ∧
    (∀ x ∈ kerrChart M a, ∀ i j,
      fderiv ℝ (fun y => g y i j) x (Pi.single 0 1) = 0 ∧
        fderiv ℝ (fun y => g y i j) x (Pi.single 3 1) = 0) ∧
    -- mass `M` and angular momentum `J = a M`
    (∀ t θ φ : ℝ,
      (fun r : ℝ => g ![t, r, θ, φ] 0 0 - (-1 + 2 * M / r)) =O[atTop] (fun r : ℝ => (r ^ 2)⁻¹) ∧
      (fun r : ℝ => g ![t, r, θ, φ] 0 3 - (-(2 * J * sin θ ^ 2 / r))) =O[atTop]
        (fun r : ℝ => (r ^ 2)⁻¹)) ∧
    -- `a > 0` is rotation towards increasing `φ`
    (∀ x ∈ kerrChart M a, 0 < x 1 →
      (0 < a → 0 < -(g x 0 3 / g x 3 3)) ∧ (a < 0 → -(g x 0 3 / g x 3 3) < 0)) ∧
    -- `a ↦ -a` with `φ ↦ -φ` is a symmetry
    (∀ x : Fin 4 → ℝ,
      (diagonal ![1, 1, 1, -1])ᵀ * kerrMetric M (-a) (Function.update x 3 (-x 3)) *
        diagonal ![1, 1, 1, -1] = g x) ∧
    -- zeros of `Σ`: for `a ≠ 0`, the ring `r = 0`, `θ = π/2`, a curvature singularity
    (a ≠ 0 → ∀ r θ : ℝ, θ ∈ Ioo 0 π → (kerrSigma a r θ = 0 ↔ r = 0 ∧ θ = π / 2)) ∧
    (a ≠ 0 → ∀ t φ : ℝ,
      Tendsto (fun r : ℝ => coordKretschmann g ![t, r, π / 2, φ]) (𝓝[≠] 0) atTop) ∧
    (a = 0 → ∀ r θ : ℝ, kerrSigma a r θ = r ^ 2 ∧ (kerrSigma a r θ = 0 ↔ r = 0)) ∧
    -- zeros of `Δ`
    (a ≠ 0 → |a| ≤ M → ∀ r : ℝ,
      kerrDelta M a r = 0 ↔ r = M + √(M ^ 2 - a ^ 2) ∨ r = M - √(M ^ 2 - a ^ 2)) ∧
    (a ≠ 0 → M < |a| → ∀ r : ℝ, kerrDelta M a r ≠ 0) ∧
    (a = 0 → ∀ r : ℝ, kerrDelta M a r = r * (r - 2 * M)) ∧
    -- the zeros of `Δ` are coordinate singularities
    (∀ i j, ContDiffOn ℝ ∞ (fun y => kerrMetricIngoing M a y i j)
      {y | y 2 ∈ Ioo 0 π ∧ kerrSigma a (y 1) (y 2) ≠ 0}) ∧
    (∀ y : Fin 4 → ℝ, y 2 ∈ Ioo 0 π → kerrSigma a (y 1) (y 2) ≠ 0 →
      IsLorentzian (kerrMetricIngoing M a y)) ∧
    (∀ x ∈ kerrChart M a, ∀ y : Fin 4 → ℝ, y 1 = x 1 → y 2 = x 2 →
      let D := kerrDelta M a (x 1)
      let Jac : Matrix (Fin 4) (Fin 4) ℝ :=
        !![1, (x 1 ^ 2 + a ^ 2) / D, 0, 0;
           0, 1, 0, 0;
           0, 0, 1, 0;
           0, a / D, 0, 1]
      Jacᵀ * kerrMetricIngoing M a y * Jac = g x) ∧
    -- for `a = 0`, the Kretschmann scalar and the curvature singularity at `r = 0`
    (a = 0 → (∀ x ∈ kerrChart M a, coordKretschmann g x = 48 * M ^ 2 / x 1 ^ 6) ∧
      ∀ t θ φ : ℝ, θ ∈ Ioo 0 π →
        Tendsto (fun r : ℝ => coordKretschmann g ![t, r, θ, φ]) (𝓝[≠] 0) atTop)

end WantedExt.Physics
