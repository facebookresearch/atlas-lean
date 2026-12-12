/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Connected.Basic

/-!
# Secular and resonant orbital stability

Formal target statements for six stability theorems of planetary and hierarchical
systems:

1. **Gascheau–Routh**: linear stability of the triangular Lagrange points exactly when
   `27 μ (1 - μ) < 1`, and Routh's criterion `27 (m₁m₂ + m₂m₃ + m₃m₁) < (m₁ + m₂ + m₃)²`
   for the Lagrange equilateral relative equilibrium.
2. **Lagrange–Laplace**: the linear secular system has real frequencies and conserves
   the angular-momentum-deficit-like sums `∑ Λⱼ (hⱼ² + kⱼ²)` and `∑ Λⱼ (pⱼ² + qⱼ²)`.
3. **Poisson**: no pure secular terms in the semi-major axes to second order in the
   planetary masses.
4. **von Zeipel–Lidov–Kozai**: quadrupole secular oscillations, instability of circular
   orbits iff `cos² i < 3/5`, and `e_max = √(1 - (5/3) cos² i₀)`.
5. **Gladman / Marchal–Bozis**: Hill stability of two-planet systems.
6. **Nekhoroshev**: exponential stability of steep (here convex) near-integrable
   analytic Hamiltonians.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set Matrix Polynomial

namespace WantedExt.EarthScience.SecularResonantOrbitalStabilityWanted

noncomputable section

/-! ## Gascheau–Routh -/

/-- Rotating-frame effective potential of the circular restricted three-body problem,
`Ω(x, y) = (x² + y²)/2 + (1 - μ)/r₁ + μ/r₂`, with `r₁ = √((x + μ)² + y²)` and
`r₂ = √((x - 1 + μ)² + y²)` the distances to the primaries at `(-μ, 0)` and `(1 - μ, 0)`. -/
def crtbpPotential (μ x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) / 2 + (1 - μ) / Real.sqrt ((x + μ) ^ 2 + y ^ 2) +
    μ / Real.sqrt ((x - 1 + μ) ^ 2 + y ^ 2)

/-- Partial derivative `∂Ω/∂x` of the restricted three-body potential. -/
def crtbpOmegaX (μ x y : ℝ) : ℝ := deriv (fun u => crtbpPotential μ u y) x

/-- Partial derivative `∂Ω/∂y` of the restricted three-body potential. -/
def crtbpOmegaY (μ x y : ℝ) : ℝ := deriv (fun v => crtbpPotential μ x v) y

/-- Linearization at `(x, y)` of `ẍ - 2ẏ = ∂Ω/∂x`, `ÿ + 2ẋ = ∂Ω/∂y` in the state
`(ξ, η, ξ', η')`: the matrix
`[[0, 0, 1, 0], [0, 0, 0, 1], [Ωxx, Ωxy, 0, 2], [Ωyx, Ωyy, -2, 0]]`. -/
def crtbpLinearization (μ x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     deriv (fun u => crtbpOmegaX μ u y) x, deriv (fun v => crtbpOmegaX μ x v) y, 0, 2;
     deriv (fun u => crtbpOmegaY μ u y) x, deriv (fun v => crtbpOmegaY μ x v) y, -2, 0]

/-- Euclidean distance `√((u₀ - v₀)² + (u₁ - v₁)²)` in the plane. -/
def planarDist (u v : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2)

/-- Newtonian acceleration (`G = 1`) of body `k` in the planar three-body problem,
`aₖ = ∑_{j ≠ k} mⱼ (qⱼ - qₖ) / |qⱼ - qₖ|³`, coordinate `i`. -/
def threeBodyAccel (m : Fin 3 → ℝ) (q : Fin 3 → Fin 2 → ℝ) (k : Fin 3) (i : Fin 2) : ℝ :=
  ∑ j ∈ Finset.univ.erase k, m j * (q j i - q k i) / planarDist (q j) (q k) ^ 3

/-- Vector field of the planar three-body problem (`G = 1`) in a frame rotating with
angular velocity `ν`: `q̇ₖ = vₖ`, `v̇ₖ,₀ = 2ν vₖ,₁ + ν² qₖ,₀ + aₖ,₀`,
`v̇ₖ,₁ = -2ν vₖ,₀ + ν² qₖ,₁ + aₖ,₁`. -/
def threeBodyRotatingField (m : Fin 3 → ℝ) (ν : ℝ)
    (z : (Fin 3 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ)) :
    (Fin 3 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ) :=
  (z.2, fun k =>
    ![2 * ν * z.2 k 1 + ν ^ 2 * z.1 k 0 + threeBodyAccel m z.1 k 0,
      -2 * ν * z.2 k 0 + ν ^ 2 * z.1 k 1 + threeBodyAccel m z.1 k 1])

/-- **Gascheau–Routh stability theorem for the triangular Lagrange points.**
Let `0 < μ ≤ 1/2`. The triangular points `L₄, L₅ = (1/2 - μ, ±√3/2)` are equilibria of
the rotating restricted problem, and the characteristic polynomial of the linearization
there is `λ⁴ + λ² + (27/4) μ (1 - μ)`. Consequently:
1. if `27 μ (1 - μ) < 1` (equivalently `μ < μ_R = (1 - √(23/27))/2`), the four eigenvalues
   are distinct and purely imaginary and every linearized solution stays bounded;
2. if `27 μ (1 - μ) = 1`, the eigenvalues form a double imaginary pair, every linearized
   solution grows at most linearly, and some linearized solution is unbounded (a
   nontrivial Jordan block);
3. if `27 μ (1 - μ) > 1`, some eigenvalue has positive real part.
For positive masses `m₀, m₁, m₂` with `M = ∑ mᵢ`, `G = 1` and unit side, the Lagrange
equilateral configuration (barycenter at the origin) is an equilibrium of the frame
rotating with `ν = √M`, and its linearization is spectrally stable with every eigenvalue
other than the symmetry eigenvalues `0, ±i√M` (`ν = √M`) simple if and only if
`27 (m₀m₁ + m₁m₂ + m₂m₀) < M²` (Routh's criterion; `27 μ (1 - μ) < 1` as `m₂ → 0`).

Sources: E. Gascheau, Comptes Rendus de l'Académie des Sciences (1843); E. J. Routh,
*On Laplace's three particles, with a supplement on the stability of steady motion*,
Proceedings of the London Mathematical Society (1875); C. D. Murray and S. F. Dermott,
*Solar System Dynamics*, Cambridge University Press (1999). -/
public theorem_wanted gascheau_routh_triangular_lagrange_stability
    (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    crtbpOmegaX μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2) = 0 ∧
    crtbpOmegaY μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2) = 0 ∧
    (crtbpLinearization μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2)).charpoly =
      X ^ 4 + X ^ 2 + C (27 / 4 * μ * (1 - μ)) ∧
    (27 * μ * (1 - μ) < 1 ↔ μ < (1 - Real.sqrt (23 / 27)) / 2) ∧
    (27 * μ * (1 - μ) < 1 →
      ((crtbpLinearization μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2)).charpoly.map
          (algebraMap ℝ ℂ)).roots.Nodup ∧
      (∀ z ∈ ((crtbpLinearization μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2)).charpoly.map
          (algebraMap ℝ ℂ)).roots, z.re = 0) ∧
      ∀ v : ℝ → Fin 4 → ℝ,
        (∀ t, HasDerivAt v (crtbpLinearization μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2) *ᵥ v t) t) →
        ∃ B : ℝ, ∀ t, ‖v t‖ ≤ B) ∧
    (27 * μ * (1 - μ) = 1 →
      (∀ z ∈ ((crtbpLinearization μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2)).charpoly.map
          (algebraMap ℝ ℂ)).roots,
        z.re = 0 ∧
        ((crtbpLinearization μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2)).charpoly.map
          (algebraMap ℝ ℂ)).roots.count z = 2) ∧
      (∀ v : ℝ → Fin 4 → ℝ,
        (∀ t, HasDerivAt v (crtbpLinearization μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2) *ᵥ v t) t) →
        ∃ B : ℝ, ∀ t, ‖v t‖ ≤ B * (1 + |t|)) ∧
      ∃ v : ℝ → Fin 4 → ℝ,
        (∀ t, HasDerivAt v (crtbpLinearization μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2) *ᵥ v t) t) ∧
        ¬ ∃ B : ℝ, ∀ t, ‖v t‖ ≤ B) ∧
    (1 < 27 * μ * (1 - μ) →
      ∃ z ∈ ((crtbpLinearization μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2)).charpoly.map
          (algebraMap ℝ ℂ)).roots, 0 < z.re) ∧
    (∀ (m : Fin 3 → ℝ), (∀ i, 0 < m i) →
      ∀ q₀ : Fin 3 → Fin 2 → ℝ,
        (∀ i j, i ≠ j → planarDist (q₀ i) (q₀ j) = 1) →
        (∀ c : Fin 2, ∑ i, m i * q₀ i c = 0) →
        threeBodyRotatingField m (Real.sqrt (∑ i, m i)) (q₀, 0) = 0 ∧
        (((∀ z ∈ ((LinearMap.charpoly
              (fderiv ℝ (threeBodyRotatingField m (Real.sqrt (∑ i, m i))) (q₀, 0) :
                ((Fin 3 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ)) →ₗ[ℝ]
                  ((Fin 3 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ)))).map
              (algebraMap ℝ ℂ)).roots, z.re = 0) ∧
          (∀ z ∈ ((LinearMap.charpoly
              (fderiv ℝ (threeBodyRotatingField m (Real.sqrt (∑ i, m i))) (q₀, 0) :
                ((Fin 3 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ)) →ₗ[ℝ]
                  ((Fin 3 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ)))).map
              (algebraMap ℝ ℂ)).roots,
            z ≠ 0 → z ≠ (Real.sqrt (∑ i, m i) : ℂ) * Complex.I →
            z ≠ -((Real.sqrt (∑ i, m i) : ℂ) * Complex.I) →
            ((LinearMap.charpoly
              (fderiv ℝ (threeBodyRotatingField m (Real.sqrt (∑ i, m i))) (q₀, 0) :
                ((Fin 3 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ)) →ₗ[ℝ]
                  ((Fin 3 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ)))).map
              (algebraMap ℝ ℂ)).roots.count z = 1)) ↔
          27 * (m 0 * m 1 + m 1 * m 2 + m 2 * m 0) < (∑ i, m i) ^ 2))

/-! ## Lagrange–Laplace -/

/-- Laplace coefficient
`b_s^{(l)}(α) = (1/π) ∫_0^{2π} cos (l ψ) / (1 - 2 α cos ψ + α²)^s dψ`. -/
def laplaceCoeff (s : ℝ) (l : ℕ) (α : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
    Real.cos (l * ψ) / (1 - 2 * α * Real.cos ψ + α ^ 2) ^ s

/-- Semi-major-axis ratio `α_{jk} = min (aⱼ, aₖ) / max (aⱼ, aₖ)`. -/
def axisRatio {N : ℕ} (a : Fin N → ℝ) (j k : Fin N) : ℝ :=
  min (a j) (a k) / max (a j) (a k)

/-- `ᾱ_{jk} = α_{jk}` if `aⱼ < aₖ` (perturber exterior) and `ᾱ_{jk} = 1` otherwise. -/
def axisRatioBar {N : ℕ} (a : Fin N → ℝ) (j k : Fin N) : ℝ :=
  if a j < a k then axisRatio a j k else 1

/-- Secular eccentricity matrix:
`A_{jj} = (nⱼ/4) ∑_{k ≠ j} mₖ/(M + mⱼ) α_{jk} ᾱ_{jk} b_{3/2}^{(1)}(α_{jk})` and
`A_{jk} = -(nⱼ/4) mₖ/(M + mⱼ) α_{jk} ᾱ_{jk} b_{3/2}^{(2)}(α_{jk})` for `j ≠ k`. -/
def secularA {N : ℕ} (M : ℝ) (m a n : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j k =>
    if j = k then
      n j / 4 * ∑ l ∈ Finset.univ.erase j,
        m l / (M + m j) * axisRatio a j l * axisRatioBar a j l *
          laplaceCoeff (3 / 2) 1 (axisRatio a j l)
    else
      -(n j / 4) * (m k / (M + m j)) * axisRatio a j k * axisRatioBar a j k *
        laplaceCoeff (3 / 2) 2 (axisRatio a j k)

/-- Secular inclination matrix: `B_{jj} = -A_{jj}` and
`B_{jk} = (nⱼ/4) mₖ/(M + mⱼ) α_{jk} ᾱ_{jk} b_{3/2}^{(1)}(α_{jk})` for `j ≠ k`. -/
def secularB {N : ℕ} (M : ℝ) (m a n : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j k =>
    if j = k then -secularA M m a n j j
    else
      (n j / 4) * (m k / (M + m j)) * axisRatio a j k * axisRatioBar a j k *
        laplaceCoeff (3 / 2) 1 (axisRatio a j k)

/-- Circular angular momenta `Λⱼ = mⱼ nⱼ aⱼ²`. -/
def secularLambda {N : ℕ} (m a n : Fin N → ℝ) (j : Fin N) : ℝ := m j * n j * a j ^ 2

/-- **Lagrange–Laplace secular stability theorem.**
For planets of masses `mⱼ > 0` with distinct semi-major axes `aⱼ > 0` and mean motions
`nⱼ > 0`, `nⱼ² aⱼ³ = G (M + mⱼ)`, the Lagrange–Laplace system
`ḣ = A k`, `k̇ = -A h`, `ṗ = B q`, `q̇ = -B p` satisfies:
1. `Λ A` and `Λ B` are symmetric, `A` and `B` have real eigenvalues `g`, `s`, and every
   solution is `hⱼ = ∑ₖ e_{jk} sin (gₖ t + βₖ)`, `kⱼ = ∑ₖ e_{jk} cos (gₖ t + βₖ)`, and
   likewise for `(p, q)` with frequencies `sₖ`;
2. `∑ Λⱼ (hⱼ² + kⱼ²)` and `∑ Λⱼ (pⱼ² + qⱼ²)` are conserved;
3. `eⱼ(t)² ≤ Λⱼ⁻¹ ∑ₖ Λₖ eₖ(0)²` and `Iⱼ(t)² ≤ Λⱼ⁻¹ ∑ₖ Λₖ Iₖ(0)²` for all `t`, where
   `eⱼ² = hⱼ² + kⱼ²` and `Iⱼ² = pⱼ² + qⱼ²`.

Sources: J.-L. Lagrange, Nouveaux Mémoires de l'Académie Royale des Sciences de Berlin
(1776); P.-S. Laplace, Mémoires de l'Académie Royale des Sciences de Paris (1784);
C. D. Murray and S. F. Dermott, *Solar System Dynamics* (1999); S. Tremaine, *Dynamics
of Planetary Systems*, Princeton University Press (2023). -/
public theorem_wanted lagrange_laplace_secular_stability {N : ℕ} (G M : ℝ)
    (m a n : Fin N → ℝ) (hG : 0 < G) (hM : 0 < M) (hm : ∀ j, 0 < m j) (ha : ∀ j, 0 < a j)
    (hinj : Function.Injective a) (hn : ∀ j, 0 < n j)
    (hkep : ∀ j, n j ^ 2 * a j ^ 3 = G * (M + m j)) :
    (Matrix.diagonal (secularLambda m a n) * secularA M m a n).IsSymm ∧
    (Matrix.diagonal (secularLambda m a n) * secularB M m a n).IsSymm ∧
    (∃ g : Fin N → ℝ, (secularA M m a n).charpoly = ∏ i, (X - C (g i)) ∧
      ∀ hv kv : ℝ → Fin N → ℝ,
        (∀ t, HasDerivAt hv (secularA M m a n *ᵥ kv t) t) →
        (∀ t, HasDerivAt kv (-(secularA M m a n *ᵥ hv t)) t) →
        ∃ (e : Fin N → Fin N → ℝ) (β : Fin N → ℝ), ∀ t j,
          hv t j = ∑ i, e j i * Real.sin (g i * t + β i) ∧
          kv t j = ∑ i, e j i * Real.cos (g i * t + β i)) ∧
    (∃ s : Fin N → ℝ, (secularB M m a n).charpoly = ∏ i, (X - C (s i)) ∧
      ∀ pv qv : ℝ → Fin N → ℝ,
        (∀ t, HasDerivAt pv (secularB M m a n *ᵥ qv t) t) →
        (∀ t, HasDerivAt qv (-(secularB M m a n *ᵥ pv t)) t) →
        ∃ (I : Fin N → Fin N → ℝ) (β : Fin N → ℝ), ∀ t j,
          pv t j = ∑ i, I j i * Real.sin (s i * t + β i) ∧
          qv t j = ∑ i, I j i * Real.cos (s i * t + β i)) ∧
    (∀ hv kv pv qv : ℝ → Fin N → ℝ,
      (∀ t, HasDerivAt hv (secularA M m a n *ᵥ kv t) t) →
      (∀ t, HasDerivAt kv (-(secularA M m a n *ᵥ hv t)) t) →
      (∀ t, HasDerivAt pv (secularB M m a n *ᵥ qv t) t) →
      (∀ t, HasDerivAt qv (-(secularB M m a n *ᵥ pv t)) t) →
      ∀ t,
        ∑ j, secularLambda m a n j * (hv t j ^ 2 + kv t j ^ 2) =
          ∑ j, secularLambda m a n j * (hv 0 j ^ 2 + kv 0 j ^ 2) ∧
        ∑ j, secularLambda m a n j * (pv t j ^ 2 + qv t j ^ 2) =
          ∑ j, secularLambda m a n j * (pv 0 j ^ 2 + qv 0 j ^ 2) ∧
        ∀ j,
          hv t j ^ 2 + kv t j ^ 2 ≤ (secularLambda m a n j)⁻¹ *
            ∑ i, secularLambda m a n i * (hv 0 i ^ 2 + kv 0 i ^ 2) ∧
          pv t j ^ 2 + qv t j ^ 2 ≤ (secularLambda m a n j)⁻¹ *
            ∑ i, secularLambda m a n i * (pv 0 i ^ 2 + qv 0 i ^ 2))

/-! ## Poisson -/

/-- Partial derivative of `f : (Fin N → ℝ) → ℝ` in coordinate `j` at `x`,
`∂f/∂xⱼ (x) = d/ds f (x with xⱼ := s) |_{s = xⱼ}`. -/
def partialCoord {N : ℕ} (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) (j : Fin N) : ℝ :=
  deriv (fun s => f (Function.update x j s)) (x j)

/-- Integer combination `k · λ = ∑ⱼ kⱼ λⱼ`. -/
def intDot {N : ℕ} (k : Fin N → ℤ) (x : Fin N → ℝ) : ℝ := ∑ j, (k j : ℝ) * x j

/-- Disturbing function as a finite Fourier series in the mean longitudes `λ`:
`ℛ(Λ, λ, ξ, η) = ∑_{k ∈ S} (Cc_k(Λ, ξ, η) cos (k·λ) + Cs_k(Λ, ξ, η) sin (k·λ))`, with
coefficients depending on the circular actions `Λ` and the secular variables `(ξ, η)`. -/
def disturbingFn {N d : ℕ} (S : Finset (Fin N → ℤ))
    (Cc Cs : (Fin N → ℤ) → (Fin N → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (Λ lam : Fin N → ℝ) (ξ η : Fin d → ℝ) : ℝ :=
  ∑ k ∈ S, (Cc k Λ ξ η * Real.cos (intDot k lam) + Cs k Λ ξ η * Real.sin (intDot k lam))

/-- Keplerian mean motion `nⱼ(Λ) = G² M² μⱼ³ / Λⱼ³` in Delaunay actions
`Λⱼ = μⱼ √(G M aⱼ)`. -/
def keplerMeanMotion {N : ℕ} (G M : ℝ) (μ Λ : Fin N → ℝ) (j : Fin N) : ℝ :=
  G ^ 2 * M ^ 2 * μ j ^ 3 / Λ j ^ 3

/-- Semi-major axis `aⱼ = Λⱼ² / (μⱼ² G M)` recovered from the Delaunay action. -/
def semiMajorOfAction {N : ℕ} (G M : ℝ) (μ Λ : Fin N → ℝ) (j : Fin N) : ℝ :=
  Λ j ^ 2 / (μ j ^ 2 * G * M)

/-- Planetary equations of motion in canonical Delaunay–Poincaré variables
`(Λ, λ, ξ, η)` for the Hamiltonian `-∑ G²M²μⱼ³/(2Λⱼ²) - ε ℛ`:
`Λ̇ⱼ = ε ∂ℛ/∂λⱼ`, `λ̇ⱼ = nⱼ(Λ) - ε ∂ℛ/∂Λⱼ`, `ξ̇ᵢ = -ε ∂ℛ/∂ηᵢ`, `η̇ᵢ = ε ∂ℛ/∂ξᵢ`.
Since `ȧⱼ = (2Λⱼ/(μⱼ² G M)) Λ̇ⱼ`, the first equation is Lagrange's equation
`ȧⱼ = (2/(nⱼ aⱼ)) ∂ℛⱼ/∂λⱼ` with `ℛⱼ = ε ℛ / μⱼ`. -/
def planetaryField {N d : ℕ} (G M : ℝ) (μ : Fin N → ℝ) (S : Finset (Fin N → ℤ))
    (Cc Cs : (Fin N → ℤ) → (Fin N → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (ε : ℝ)
    (x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin N → ℝ) × (Fin N → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) :=
  (fun j => ε * partialCoord (fun l => disturbingFn S Cc Cs x.1 l x.2.2.1 x.2.2.2) x.2.1 j,
   fun j => keplerMeanMotion G M μ x.1 j -
     ε * partialCoord (fun L => disturbingFn S Cc Cs L x.2.1 x.2.2.1 x.2.2.2) x.1 j,
   fun i => -(ε * partialCoord (fun e => disturbingFn S Cc Cs x.1 x.2.1 x.2.2.1 e) x.2.2.2 i),
   fun i => ε * partialCoord (fun c => disturbingFn S Cc Cs x.1 x.2.1 c x.2.2.2) x.2.2.1 i)

/-- `f` is a finite sum of purely periodic terms (a constant allowed):
`f t = c₀ + ∑_{ω ∈ F} (c_ω cos (ω t) + d_ω sin (ω t))` with every `ω ∈ F` nonzero. -/
def IsPeriodicSum (f : ℝ → ℝ) : Prop :=
  ∃ (F : Finset ℝ) (c₀ : ℝ) (c d : ℝ → ℝ), (∀ ω ∈ F, ω ≠ 0) ∧
    ∀ t, f t = c₀ + ∑ ω ∈ F, (c ω * Real.cos (ω * t) + d ω * Real.sin (ω * t))

/-- `f` is a trigonometric polynomial of zero mean:
`f t = ∑_{ω ∈ F} (c_ω cos (ω t) + d_ω sin (ω t))` with every `ω ∈ F` nonzero. -/
def IsZeroMeanTrig (f : ℝ → ℝ) : Prop :=
  ∃ (F : Finset ℝ) (c d : ℝ → ℝ), (∀ ω ∈ F, ω ≠ 0) ∧
    ∀ t, f t = ∑ ω ∈ F, (c ω * Real.cos (ω * t) + d ω * Real.sin (ω * t))

/-- **Poisson's theorem on the secular invariance of planetary semi-major axes.**
Consider `N` planets of masses `ε μⱼ` (`μⱼ > 0`) about a star of mass `M`, in the
canonical form of Lagrange's planetary equations (`planetaryField`), with a disturbing
function that is a finite Fourier series in the mean longitudes with `C³` coefficients.
Let `sol ε t` be the solution family with an `ε`-independent initial state `x₀`
(`x₀.1 = Λ⁰`, `Λ⁰ⱼ > 0`), `C³` on an open set containing `{0} × ℝ`, and write
`aⱼ(t) = aⱼ⁽⁰⁾ + ε aⱼ⁽¹⁾(t) + ε² aⱼ⁽²⁾(t) + O(ε³)` with
`aⱼ⁽¹⁾ = ∂_ε aⱼ|_{ε=0}` and `aⱼ⁽²⁾ = (1/2) ∂_ε² aⱼ|_{ε=0}`. Assume the unperturbed mean
motions `n⁰ = n(Λ⁰)` are non-resonant on every integer vector occurring to second order
(`k`, `k + k'`, `k - k'` for `k, k' ∈ S`). Then:
1. (Lagrange) `aⱼ⁽¹⁾` is a finite sum of purely periodic terms (no secular term);
2. (Poisson) `aⱼ⁽²⁾ = P + t Q` with `P` purely periodic and `Q` a zero-mean trigonometric
   polynomial: it contains no pure secular term `c t`, `c ≠ 0`.

Sources: S. D. Poisson, *Mémoire sur les inégalités séculaires des moyens mouvements des
planètes*, Journal de l'École Polytechnique (1809); J.-L. Lagrange, Nouveaux Mémoires de
l'Académie Royale des Sciences de Berlin (1776); C. D. Murray and S. F. Dermott,
*Solar System Dynamics* (1999). -/
public theorem_wanted poisson_secular_invariance_semimajor_axes {N d : ℕ} (G M : ℝ)
    (μ : Fin N → ℝ) (S : Finset (Fin N → ℤ))
    (Cc Cs : (Fin N → ℤ) → (Fin N → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (hG : 0 < G) (hM : 0 < M) (hμ : ∀ j, 0 < μ j)
    (hCc : ∀ k, ContDiff ℝ 3
      (fun p : (Fin N → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) => Cc k p.1 p.2.1 p.2.2))
    (hCs : ∀ k, ContDiff ℝ 3
      (fun p : (Fin N → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) => Cs k p.1 p.2.1 p.2.2))
    (x₀ : (Fin N → ℝ) × (Fin N → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) (hΛ : ∀ j, 0 < x₀.1 j)
    (hnr : ∀ k ∈ S, ∀ k' ∈ S,
      (k ≠ 0 → intDot k (keplerMeanMotion G M μ x₀.1) ≠ 0) ∧
      (k + k' ≠ 0 → intDot (k + k') (keplerMeanMotion G M μ x₀.1) ≠ 0) ∧
      (k - k' ≠ 0 → intDot (k - k') (keplerMeanMotion G M μ x₀.1) ≠ 0))
    (sol : ℝ → ℝ → (Fin N → ℝ) × (Fin N → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hU0 : ∀ t, ((0 : ℝ), t) ∈ U)
    (hsmooth : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => sol p.1 p.2) U)
    (hode : ∀ p ∈ U,
      HasDerivAt (sol p.1) (planetaryField G M μ S Cc Cs p.1 (sol p.1 p.2)) p.2)
    (hinit : ∀ ε, (ε, (0 : ℝ)) ∈ U → sol ε 0 = x₀) :
    ∀ j : Fin N,
      IsPeriodicSum (fun t => deriv (fun ε => semiMajorOfAction G M μ (sol ε t).1 j) 0) ∧
      ∃ P Q : ℝ → ℝ, IsPeriodicSum P ∧ IsZeroMeanTrig Q ∧
        ∀ t, iteratedDeriv 2 (fun ε => semiMajorOfAction G M μ (sol ε t).1 j) 0 / 2 =
          P t + t * Q t

/-! ## von Zeipel–Lidov–Kozai -/

/-- Quadrupole prefactor `C_q = G m' a² / (16 a'³ (1 - e'²)^{3/2})`. -/
def lkQuadCoeff (G m' a a' e' : ℝ) : ℝ :=
  G * m' * a ^ 2 / (16 * a' ^ 3 * (1 - e' ^ 2) ^ ((3 : ℝ) / 2))

/-- Doubly averaged quadrupole potential in terms of `e²`, `cos² i` and `ω`:
`-C_q [(2 + 3e²)(3 cos² i - 1) + 15 e² sin² i cos 2ω]`. -/
def lkPotentialCore (Cq e2 c2 ω : ℝ) : ℝ :=
  -Cq * ((2 + 3 * e2) * (3 * c2 - 1) + 15 * e2 * (1 - c2) * Real.cos (2 * ω))

/-- Secular potential `⟨Φ⟩(e, i, ω)` of the test-particle hierarchical problem. -/
def lkSecularPotential (Cq e i ω : ℝ) : ℝ :=
  lkPotentialCore Cq (e ^ 2) (Real.cos i ^ 2) ω

/-- `⟨Φ⟩` in Delaunay variables `(g = ω, G, H)` with `L = √(G m₀ a)`:
`e² = 1 - (G/L)²`, `cos i = H/G`. -/
def lkDelaunayHamiltonian (Cq L g Gd Hd : ℝ) : ℝ :=
  lkPotentialCore Cq (1 - (Gd / L) ^ 2) ((Hd / Gd) ^ 2) g

/-- Reduced Hamiltonian in nonsingular variables `x = √(2P) cos ω`, `y = √(2P) sin ω`,
`P = L - G`, at fixed `Θ = H/L`: with `j = 1 - (x² + y²)/(2L) = √(1 - e²)`,
`e² = 1 - j²`, `cos² i = Θ²/j²` and `e² cos 2ω = (1 + j)(x² - y²)/(2L)`,
`K = -C_q [(2 + 3e²)(3 cos² i - 1) + 15 (1 - cos² i)(1 + j)(x² - y²)/(2L)]`. -/
def lkReducedHamiltonian (Cq L Θ x y : ℝ) : ℝ :=
  -Cq * ((2 + 3 * (1 - (1 - (x ^ 2 + y ^ 2) / (2 * L)) ^ 2)) *
      (3 * (Θ ^ 2 / (1 - (x ^ 2 + y ^ 2) / (2 * L)) ^ 2) - 1) +
    15 * (1 - Θ ^ 2 / (1 - (x ^ 2 + y ^ 2) / (2 * L)) ^ 2) *
      (2 - (x ^ 2 + y ^ 2) / (2 * L)) * (x ^ 2 - y ^ 2) / (2 * L))

/-- Eccentricity `e = √(1 - j²)`, `j = 1 - (x² + y²)/(2L)`, of a reduced state. -/
def lkEcc (L x y : ℝ) : ℝ := Real.sqrt (1 - (1 - (x ^ 2 + y ^ 2) / (2 * L)) ^ 2)

/-- Reduced Hamiltonian vector field `ẋ = ∂K/∂y`, `ẏ = -∂K/∂x`. -/
def lkReducedField (Cq L Θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (deriv (fun v => lkReducedHamiltonian Cq L Θ p.1 v) p.2,
   -deriv (fun u => lkReducedHamiltonian Cq L Θ u p.2) p.1)

/-- Linearization of the reduced field at the circular orbit `x = y = 0`:
`[[K_xy, K_yy], [-K_xx, -K_yx]]` evaluated at the origin. -/
def lkCircularLinearization (Cq L Θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![deriv (fun u => deriv (fun v => lkReducedHamiltonian Cq L Θ u v) 0) 0,
     deriv (fun v => deriv (fun w => lkReducedHamiltonian Cq L Θ 0 w) v) 0;
     -deriv (fun u => deriv (fun w => lkReducedHamiltonian Cq L Θ w 0) u) 0,
     -deriv (fun v => deriv (fun u => lkReducedHamiltonian Cq L Θ u v) 0) 0]

/-- **von Zeipel–Lidov–Kozai hierarchical three-body oscillation theorem.**
With `C_q > 0`, `L > 0` and the quadrupole doubly averaged potential `⟨Φ⟩`:
1. along every solution of the Delaunay equations `ġ = ∂⟨Φ⟩/∂G`, `Ġ = -∂⟨Φ⟩/∂g`,
   `ḣ = ∂⟨Φ⟩/∂H`, `Ḣ = -∂⟨Φ⟩/∂h = 0` (with `0 < |H| < G < L`), `⟨Φ⟩` and
   `Θ = √(1 - e²) cos i = H/L` are conserved (`a` is constant by construction);
2. for `Θ² < 1` the circular orbit is an equilibrium of the reduced system, linearly
   unstable iff `Θ² < 3/5`, i.e. iff `i_c < i < 180° - i_c`, `i_c = arccos √(3/5)`;
3. for `0 < Θ² < 3/5` (the limit `e → 0⁺` at `cos i₀ = Θ`), the trajectories on the
   level of the circular orbit have `e ≤ e_max = √(1 - (5/3) Θ²)`, reach `e_max` only
   at `ω = 90°` or `270°` (`x = 0`), and such an orbit leaving and returning to `e → 0`
   attains `e_max`;
4. for `0 < Θ² < 3/5` there are equilibria at `ω = 90°, 270°` with
   `cos² i = (3/5)(1 - e²)`, strict local extrema of the reduced Hamiltonian, around
   which `ω` librates.
(`Θ = 0` is excluded in 3–4 because there `e_max = 1`, the singular radial orbit.)

Sources: H. von Zeipel, Astronomische Nachrichten (1910); M. L. Lidov, Planetary and
Space Science (1962); Y. Kozai, *Secular perturbations of asteroids with high
inclination and eccentricity*, The Astronomical Journal (1962); S. Tremaine,
*Dynamics of Planetary Systems* (2023). -/
public theorem_wanted von_zeipel_lidov_kozai_oscillation_theorem
    (G m₀ m' a a' e' : ℝ) (hG : 0 < G) (hm₀ : 0 < m₀) (hm' : 0 < m') (ha : 0 < a)
    (haa : a < a') (he' : 0 ≤ e' ∧ e' < 1) :
    (∀ e i ω : ℝ, 0 ≤ e → e < 1 →
      lkSecularPotential (lkQuadCoeff G m' a a' e') e i ω =
        lkDelaunayHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) ω
          (Real.sqrt (G * m₀ * a) * Real.sqrt (1 - e ^ 2))
          (Real.sqrt (G * m₀ * a) * Real.sqrt (1 - e ^ 2) * Real.cos i)) ∧
    (∀ g Gd h Hd : ℝ → ℝ,
      (∀ t, 0 < |Hd t| ∧ |Hd t| < Gd t ∧ Gd t < Real.sqrt (G * m₀ * a)) →
      (∀ t, HasDerivAt g (deriv (fun s => lkDelaunayHamiltonian (lkQuadCoeff G m' a a' e')
          (Real.sqrt (G * m₀ * a)) (g t) s (Hd t)) (Gd t)) t) →
      (∀ t, HasDerivAt Gd (-deriv (fun s => lkDelaunayHamiltonian (lkQuadCoeff G m' a a' e')
          (Real.sqrt (G * m₀ * a)) s (Gd t) (Hd t)) (g t)) t) →
      (∀ t, HasDerivAt h (deriv (fun s => lkDelaunayHamiltonian (lkQuadCoeff G m' a a' e')
          (Real.sqrt (G * m₀ * a)) (g t) (Gd t) s) (Hd t)) t) →
      (∀ t, HasDerivAt Hd 0 t) →
      ∀ t, lkDelaunayHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a))
          (g t) (Gd t) (Hd t) =
        lkDelaunayHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a))
          (g 0) (Gd 0) (Hd 0) ∧
        Hd t / Real.sqrt (G * m₀ * a) = Hd 0 / Real.sqrt (G * m₀ * a)) ∧
    (∀ Θ : ℝ, Θ ^ 2 < 1 →
      lkReducedField (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ (0, 0) = 0 ∧
      ((∃ z ∈ ((lkCircularLinearization (lkQuadCoeff G m' a a' e')
          (Real.sqrt (G * m₀ * a)) Θ).charpoly.map (algebraMap ℝ ℂ)).roots, 0 < z.re) ↔
        Θ ^ 2 < 3 / 5)) ∧
    (∀ i : ℝ, 0 ≤ i → i ≤ Real.pi →
      (Real.cos i ^ 2 < 3 / 5 ↔
        Real.arccos (Real.sqrt (3 / 5)) < i ∧ i < Real.pi - Real.arccos (Real.sqrt (3 / 5)))) ∧
    (∀ Θ : ℝ, Θ ≠ 0 → Θ ^ 2 < 3 / 5 →
      (∀ x y : ℝ, |Θ| < 1 - (x ^ 2 + y ^ 2) / (2 * Real.sqrt (G * m₀ * a)) →
        lkReducedHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ x y =
          lkReducedHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ 0 0 →
        lkEcc (Real.sqrt (G * m₀ * a)) x y ≤ Real.sqrt (1 - 5 / 3 * Θ ^ 2) ∧
        (lkEcc (Real.sqrt (G * m₀ * a)) x y = Real.sqrt (1 - 5 / 3 * Θ ^ 2) → x = 0)) ∧
      (∃ p : ℝ → ℝ × ℝ,
        (∀ t, HasDerivAt p (lkReducedField (lkQuadCoeff G m' a a' e')
          (Real.sqrt (G * m₀ * a)) Θ (p t)) t) ∧
        (∀ t, |Θ| < 1 - ((p t).1 ^ 2 + (p t).2 ^ 2) / (2 * Real.sqrt (G * m₀ * a))) ∧
        (∀ t, p t ≠ 0) ∧
        (∀ t, lkReducedHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ
            (p t).1 (p t).2 =
          lkReducedHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ 0 0) ∧
        Tendsto (fun t => lkEcc (Real.sqrt (G * m₀ * a)) (p t).1 (p t).2) atTop (nhds 0) ∧
        Tendsto (fun t => lkEcc (Real.sqrt (G * m₀ * a)) (p t).1 (p t).2) atBot (nhds 0) ∧
        ∃ t₀, (p t₀).1 = 0 ∧
          lkEcc (Real.sqrt (G * m₀ * a)) (p t₀).1 (p t₀).2 = Real.sqrt (1 - 5 / 3 * Θ ^ 2)) ∧
      ∃ y₀ : ℝ, 0 < y₀ ∧
        |Θ| < 1 - y₀ ^ 2 / (2 * Real.sqrt (G * m₀ * a)) ∧
        Θ ^ 2 / (1 - lkEcc (Real.sqrt (G * m₀ * a)) 0 y₀ ^ 2) =
          3 / 5 * (1 - lkEcc (Real.sqrt (G * m₀ * a)) 0 y₀ ^ 2) ∧
        ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
          lkReducedField (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ
            (0, σ * y₀) = 0 ∧
          ∃ δ > 0,
            (∀ x y : ℝ, (x, y) ≠ (0, σ * y₀) → |x| < δ → |y - σ * y₀| < δ →
              lkReducedHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ x y <
                lkReducedHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ
                  0 (σ * y₀)) ∨
            (∀ x y : ℝ, (x, y) ≠ (0, σ * y₀) → |x| < δ → |y - σ * y₀| < δ →
              lkReducedHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ
                  0 (σ * y₀) <
                lkReducedHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ x y))

/-! ## Gladman / Marchal–Bozis Hill stability -/

/-- Euclidean distance `√(∑ᵢ (uᵢ - vᵢ)²)` in `ℝ³`. -/
def dist3 (u v : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i, (u i - v i) ^ 2)

/-- Barycentric moment of inertia `I = (1/M) ∑_{i<j} mᵢ mⱼ rᵢⱼ²`, `M = ∑ mᵢ`. -/
def hillInertia (m : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (1 / (2 * ∑ i, m i)) * ∑ i, ∑ j, m i * m j * dist3 (q i) (q j) ^ 2

/-- Force function `U = G ∑_{i<j} mᵢ mⱼ / rᵢⱼ`. -/
def hillForceFn (G : ℝ) (m : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (G / 2) * ∑ i, ∑ j ∈ Finset.univ.erase i, m i * m j / dist3 (q i) (q j)

/-- Barycentric energy `h = ∑ mᵢ |vᵢ|²/2 - U`. -/
def hillEnergy (G : ℝ) (m : Fin 3 → ℝ) (q v : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, m i * (∑ c, v i c ^ 2) / 2 - hillForceFn G m q

/-- Squared magnitude `c²` of the angular momentum `∑ mᵢ qᵢ × vᵢ`. -/
def hillAngMomSq (m : Fin 3 → ℝ) (q v : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ c, (∑ i, m i * crossProduct (q i) (v i) c) ^ 2

/-- Newtonian acceleration `∑_{j ≠ i} G mⱼ (qⱼ - qᵢ)/rᵢⱼ³` of body `i`. -/
def hillAccel (G : ℝ) (m : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) (i : Fin 3) : Fin 3 → ℝ :=
  fun c => ∑ j ∈ Finset.univ.erase i, G * m j * (q j c - q i c) / dist3 (q j) (q i) ^ 3

/-- Collinear moment of inertia `(1/M)(m₀m₁ r₀₁² + m₀m₂ r₀₂² + m₁m₂ r₁₂²)` for positions
`x₀, x₁, x₂` on a line. -/
def collinearInertia (m : Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (m 0 * m 1 * (x 1 - x 0) ^ 2 + m 0 * m 2 * (x 2 - x 0) ^ 2 + m 1 * m 2 * (x 2 - x 1) ^ 2) /
    (∑ i, m i)

/-- Collinear force function `G (m₀m₁/r₀₁ + m₀m₂/r₀₂ + m₁m₂/r₁₂)`. -/
def collinearForceFn (G : ℝ) (m : Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  G * (m 0 * m 1 / |x 1 - x 0| + m 0 * m 2 / |x 2 - x 0| + m 1 * m 2 / |x 2 - x 1|)

/-- Critical value `(c²h)_crit = -(1/2) max(I U²_{012}, I U²_{102})`, using the larger
of the two collinear Euler values adjacent to the `(0, 1)` binary (`x₀ < x₁ < x₂` and
`x₁ < x₀ < x₂`), which isolates the `(0, 1)`-binary component in shape space. -/
def hillCritical (G : ℝ) (m : Fin 3 → ℝ) : ℝ :=
  -(1 / 2) * max
    (sInf ((fun x : Fin 3 → ℝ => collinearInertia m x * collinearForceFn G m x ^ 2) ''
      {x | x 0 < x 1 ∧ x 1 < x 2}))
    (sInf ((fun x : Fin 3 → ℝ => collinearInertia m x * collinearForceFn G m x ^ 2) ''
      {x | x 1 < x 0 ∧ x 0 < x 2}))

/-- Sundman-accessible configurations for `c²h = κ`: barycentric collision-free
configurations with `I U² ≥ -2κ`. -/
def hillAccessible (G : ℝ) (m : Fin 3 → ℝ) (κ : ℝ) : Set (Fin 3 → Fin 3 → ℝ) :=
  {q | (∀ i j, i ≠ j → q i ≠ q j) ∧ (∀ c, ∑ i, m i * q i c = 0) ∧
    -2 * κ ≤ hillInertia m q * hillForceFn G m q ^ 2}

/-- Gladman's circular coplanar initial angular momentum
`c = m₁ √(G m₀ a₁) + m₂ √(G m₀ a₂)`. -/
def gladmanAngMom (G m₀ m₁ m₂ a₁ a₂ : ℝ) : ℝ :=
  m₁ * Real.sqrt (G * m₀ * a₁) + m₂ * Real.sqrt (G * m₀ * a₂)

/-- Gladman's circular coplanar initial energy `h = -G m₀ m₁/(2a₁) - G m₀ m₂/(2a₂)`. -/
def gladmanEnergy (G m₀ m₁ m₂ a₁ a₂ : ℝ) : ℝ :=
  -(G * m₀ * m₁ / (2 * a₁)) - G * m₀ * m₂ / (2 * a₂)

/-- **Gladman's Hill-stability theorem for two-planet systems.**
1. (Marchal–Bozis) For every collision-free barycentric solution of the three-body
   problem (star `0`, planets `1, 2`) with `h < 0` and `c > 0`: `c²h` is conserved, the
   motion stays in the Sundman region `I U² ≥ -2c²h`; if `c²h < (c²h)_crit` that region
   is disconnected (using the larger of the two Euler values adjacent to the `(0, 1)`
   binary), and a motion starting in the `(0, 1)`-binary component remains in that
   component forever with `r₁₂² ≥ κ I` and `r₀₂² ≥ κ I` for a fixed `κ > 0` (no close
   encounter of `m₂` with `m₀` or `m₁`).
2. (Gladman, using Gladman's leading-order heliocentric `c` and `h`) For circular
   coplanar orbits `a₂ = a₁ + Δ` with `μᵢ = mᵢ/m₀`,
   `μ₁ = s ρ`, `μ₂ = s (1 - ρ)` at fixed ratio, there is a critical separation
   `Δ_crit(s)` with `c²h < (c²h)_crit ↔ Δ > Δ_crit` and
   `Δ_crit/a₁ = 2 · 3^{1/6} s^{1/3} + O(s^{2/3})` as `s → 0⁺`, i.e. to leading order
   `Δ > 2√3 R_{H,m}` with `R_{H,m} = ((m₁ + m₂)/(3m₀))^{1/3} (a₁ + a₂)/2`.

Sources: C. Marchal and G. Bozis, *Hill stability and distance curves for the general
three-body problem*, Celestial Mechanics (1982); B. Gladman, *Dynamics of systems of two
close planets*, Icarus (1993); S. Tremaine, *Dynamics of Planetary Systems* (2023). -/
public theorem_wanted gladman_hill_stability_two_planet_systems
    (G : ℝ) (hG : 0 < G) (m : Fin 3 → ℝ) (hm : ∀ i, 0 < m i) :
    (∀ q v : ℝ → Fin 3 → Fin 3 → ℝ,
      (∀ t i j, i ≠ j → q t i ≠ q t j) →
      (∀ t c, ∑ i, m i * q t i c = 0) → (∀ t c, ∑ i, m i * v t i c = 0) →
      (∀ t i, HasDerivAt (fun s => q s i) (v t i) t) →
      (∀ t i, HasDerivAt (fun s => v s i) (hillAccel G m (q t) i) t) →
      hillEnergy G m (q 0) (v 0) < 0 → 0 < hillAngMomSq m (q 0) (v 0) →
      (∀ t, hillAngMomSq m (q t) (v t) * hillEnergy G m (q t) (v t) =
        hillAngMomSq m (q 0) (v 0) * hillEnergy G m (q 0) (v 0)) ∧
      (∀ t, q t ∈ hillAccessible G m
        (hillAngMomSq m (q 0) (v 0) * hillEnergy G m (q 0) (v 0))) ∧
      (hillAngMomSq m (q 0) (v 0) * hillEnergy G m (q 0) (v 0) < hillCritical G m →
        ¬ IsPreconnected (hillAccessible G m
          (hillAngMomSq m (q 0) (v 0) * hillEnergy G m (q 0) (v 0))) ∧
        ((∃ ε > 0, ∀ p ∈ hillAccessible G m
            (hillAngMomSq m (q 0) (v 0) * hillEnergy G m (q 0) (v 0)),
            dist3 (p 0) (p 1) < ε * min (dist3 (p 0) (p 2)) (dist3 (p 1) (p 2)) →
            p ∈ connectedComponentIn (hillAccessible G m
              (hillAngMomSq m (q 0) (v 0) * hillEnergy G m (q 0) (v 0))) (q 0)) →
          (∀ t, q t ∈ connectedComponentIn (hillAccessible G m
            (hillAngMomSq m (q 0) (v 0) * hillEnergy G m (q 0) (v 0))) (q 0)) ∧
          ∃ κ > 0, ∀ t, κ * hillInertia m (q t) ≤ dist3 (q t 1) (q t 2) ^ 2 ∧
            κ * hillInertia m (q t) ≤ dist3 (q t 0) (q t 2) ^ 2))) ∧
    (∀ (m₀ a₁ ρ : ℝ), 0 < m₀ → 0 < a₁ → 0 < ρ → ρ < 1 →
      ∃ s₀ > 0, ∃ Δc : ℝ → ℝ,
        (∀ s ∈ Ioo 0 s₀, ∀ Δ > 0,
          gladmanAngMom G m₀ (s * ρ * m₀) (s * (1 - ρ) * m₀) a₁ (a₁ + Δ) ^ 2 *
              gladmanEnergy G m₀ (s * ρ * m₀) (s * (1 - ρ) * m₀) a₁ (a₁ + Δ) <
            hillCritical G ![m₀, s * ρ * m₀, s * (1 - ρ) * m₀] ↔ Δc s < Δ) ∧
        ∃ K : ℝ, ∀ s ∈ Ioo 0 s₀,
          |Δc s / a₁ - 2 * (3 : ℝ) ^ ((1 : ℝ) / 6) * s ^ ((1 : ℝ) / 3)| ≤
            K * s ^ ((2 : ℝ) / 3))

/-! ## Nekhoroshev -/

/-- Real point of `ℂⁿ`: `I ↦ (Iⱼ : ℂ)ⱼ`. -/
def toComplexVec {n : ℕ} (I : Fin n → ℝ) : Fin n → ℂ := fun j => (I j : ℂ)

/-- Complex action neighborhood `{I ∈ ℂⁿ : ∃ I₀ ∈ closure D, ∀ j, |Iⱼ - I₀ⱼ| < r}`. -/
def actionNbhd {n : ℕ} (D : Set (Fin n → ℝ)) (r : ℝ) : Set (Fin n → ℂ) :=
  {I | ∃ I₀ ∈ closure D, ∀ j, ‖I j - (I₀ j : ℂ)‖ < r}

/-- Complex neighborhood of `closure D × 𝕋ⁿ`: actions in `actionNbhd D r` and angles with
`|Im φⱼ| < s`. -/
def phaseNbhd {n : ℕ} (D : Set (Fin n → ℝ)) (r s : ℝ) : Set ((Fin n → ℂ) × (Fin n → ℂ)) :=
  {z | z.1 ∈ actionNbhd D r ∧ ∀ j, |(z.2 j).im| < s}

/-- Real restriction `h(I) = Re hC(I)` of the integrable part. -/
def realIntegrable {n : ℕ} (hC : (Fin n → ℂ) → ℂ) (I : Fin n → ℝ) : ℝ :=
  (hC (toComplexVec I)).re

/-- Real restriction `f(I, φ) = Re fC(I, φ)` of the perturbation. -/
def realPerturbation {n : ℕ} (fC : (Fin n → ℂ) → (Fin n → ℂ) → ℂ)
    (I φ : Fin n → ℝ) : ℝ :=
  (fC (toComplexVec I) (toComplexVec φ)).re

/-- **Nekhoroshev's exponential stability theorem** (convex, hence steep, case).
Let `D ⊂ ℝⁿ` be open and bounded and `H = h(I) + ε f(I, φ)` with `h`, `f` real analytic
and bounded on a fixed complex neighborhood of `closure D × 𝕋ⁿ` (holomorphic `hC`, `fC`
real on real points, `f` `2π`-periodic in each angle, `|fC| ≤ 1`), and `h` with uniformly
positive definite Hessian on `D`. Then there are `ε₀, a, b, C, T₀ > 0` depending only on
`n`, `h` and the analyticity domain such that for `0 < ε < ε₀` every solution of
`İ = -ε ∂f/∂φ`, `φ̇ = ∂h/∂I + ε ∂f/∂I` whose initial action is at distance at least
`C εᵇ` from the complement of `D` satisfies `|I(t) - I(0)| ≤ C εᵇ` for
`|t| ≤ T₀ exp((ε₀/ε)ᵃ)`. (Its extension to the properly degenerate planetary Hamiltonian,
in Poincaré variables with `ε` the planet-to-star mass ratio, keeps semi-major axes near
their initial values over exponentially long times.)

Sources: N. N. Nekhoroshev, *An exponential estimate of the time of stability of
nearly-integrable Hamiltonian systems*, Russian Mathematical Surveys (1977);
S. Tremaine, *Dynamics of Planetary Systems* (2023). -/
public theorem_wanted nekhoroshev_exponential_stability_planetary {n : ℕ}
    (D : Set (Fin n → ℝ)) (hDo : IsOpen D) (hDb : Bornology.IsBounded D) (r s : ℝ)
    (hr : 0 < r) (hs : 0 < s) (hC : (Fin n → ℂ) → ℂ)
    (hhol : DifferentiableOn ℂ hC (actionNbhd D r))
    (hreal : ∀ I : Fin n → ℝ, (hC (toComplexVec I)).im = 0)
    (hbdd : ∃ B, ∀ I ∈ actionNbhd D r, ‖hC I‖ ≤ B)
    (hconvex : ∃ c > 0, ∀ I ∈ D, ∀ w : Fin n → ℝ,
      c * ∑ j, w j ^ 2 ≤ ∑ i, ∑ j,
        partialCoord (fun J => partialCoord (realIntegrable hC) J i) I j * w i * w j) :
    ∃ ε₀ > 0, ∃ a > 0, ∃ b > 0, ∃ C > 0, ∃ T₀ > 0,
      ∀ fC : (Fin n → ℂ) → (Fin n → ℂ) → ℂ,
        DifferentiableOn ℂ (fun z : (Fin n → ℂ) × (Fin n → ℂ) => fC z.1 z.2)
          (phaseNbhd D r s) →
        (∀ z ∈ phaseNbhd D r s, ‖fC z.1 z.2‖ ≤ 1) →
        (∀ I φ : Fin n → ℝ, (fC (toComplexVec I) (toComplexVec φ)).im = 0) →
        (∀ (I φ : Fin n → ℂ) (j : Fin n),
          fC I (Function.update φ j (φ j + 2 * Real.pi)) = fC I φ) →
        ∀ ε ∈ Ioo 0 ε₀, ∀ I φ : ℝ → Fin n → ℝ,
          (∀ t, HasDerivAt I
            (fun j => -(ε * partialCoord (realPerturbation fC (I t)) (φ t) j)) t) →
          (∀ t, HasDerivAt φ
            (fun j => partialCoord (realIntegrable hC) (I t) j +
              ε * partialCoord (fun J => realPerturbation fC J (φ t)) (I t) j) t) →
          (∀ y : Fin n → ℝ, dist y (I 0) < C * ε ^ b → y ∈ D) →
          ∀ t : ℝ, |t| ≤ T₀ * Real.exp ((ε₀ / ε) ^ a) → ‖I t - I 0‖ ≤ C * ε ^ b

end

end WantedExt.EarthScience.SecularResonantOrbitalStabilityWanted
