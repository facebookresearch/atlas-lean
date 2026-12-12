/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Geomagnetic fields, core flux and the solar wind

Formal target statements for four results on representing, inverting and transporting
planetary magnetic fields:

1. The Mie–Elsasser poloidal–toroidal decomposition on spherical shells.
2. Backus's non-uniqueness theorem for geomagnetic scalar intensity.
3. The Roberts–Scott–Backus frozen-flux null-flux theorem.
4. Parker's transonic solar-wind critical-point theorem.

Space is modeled as `Fin 3 → ℝ`, with Euclidean quantities written out through
coordinates. Integrals over a sphere `|x| = r` use the spherical parametrization
`x = (r sin θ cos φ, r sin θ sin φ, r cos θ)` with area element `r² sin θ dθ dφ`.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set

namespace WantedExt.EarthScience.GeomagneticFieldsCoreFluxSolarWindWanted

noncomputable section

/-- Points and vectors of Euclidean space `ℝ³`, as coordinate triples `Fin 3 → ℝ`. -/
abbrev R3 : Type := Fin 3 → ℝ

/-- Euclidean squared length `|x|² = x₀² + x₁² + x₂²`. -/
def normSq (x : R3) : ℝ := ∑ i : Fin 3, x i ^ 2

/-- Euclidean length `|x| = √(x₀² + x₁² + x₂²)`. -/
def eNorm (x : R3) : ℝ := Real.sqrt (normSq x)

/-- Euclidean dot product `u · v = u₀ v₀ + u₁ v₁ + u₂ v₂`. -/
def dot (u v : R3) : ℝ := ∑ i : Fin 3, u i * v i

/-- Cross product `u × v = (u₁ v₂ - u₂ v₁, u₂ v₀ - u₀ v₂, u₀ v₁ - u₁ v₀)`. -/
def cross (u v : R3) : R3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Partial derivative `∂ⱼ f(x) = Df(x) eⱼ` along the `j`-th coordinate vector `eⱼ`
(componentwise for vector-valued `f`). -/
def pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : R3 → E) (j : Fin 3) (x : R3) : E :=
  fderiv ℝ f x (Pi.single j (1 : ℝ))

/-- Gradient `∇f(x) = (∂₀ f(x), ∂₁ f(x), ∂₂ f(x))`. -/
def grad (f : R3 → ℝ) (x : R3) : R3 := fun j => pd f j x

/-- Divergence `∇ · F(x) = ∂₀ F₀ + ∂₁ F₁ + ∂₂ F₂`. -/
def div (F : R3 → R3) (x : R3) : ℝ := ∑ i : Fin 3, pd F i x i

/-- Curl `∇ × F = (∂₁ F₂ - ∂₂ F₁, ∂₂ F₀ - ∂₀ F₂, ∂₀ F₁ - ∂₁ F₀)`. -/
def curl (F : R3 → R3) (x : R3) : R3 :=
  ![pd F 1 x 2 - pd F 2 x 1, pd F 2 x 0 - pd F 0 x 2, pd F 0 x 1 - pd F 1 x 0]

/-- Laplacian `∇² f(x) = ∑ⱼ ∂ⱼ ∂ⱼ f(x)` of a scalar field. -/
def lap (f : R3 → ℝ) (x : R3) : ℝ := ∑ j : Fin 3, pd (fun y => pd f j y) j x

/-- Open Euclidean ball `{x : |x| < a}`. -/
def ballE (a : ℝ) : Set R3 := {x | normSq x < a ^ 2}

/-- Closed Euclidean ball `{x : |x| ≤ a}`. -/
def closedBallE (a : ℝ) : Set R3 := {x | normSq x ≤ a ^ 2}

/-- Open exterior `{x : |x| > a}`. -/
def extE (a : ℝ) : Set R3 := {x | a ^ 2 < normSq x}

/-- Closed exterior `{x : |x| ≥ a}`. -/
def extClosedE (a : ℝ) : Set R3 := {x | a ^ 2 ≤ normSq x}

/-- Sphere `S_a = {x : |x| = a}`. -/
def sphereE (a : ℝ) : Set R3 := {x | normSq x = a ^ 2}

/-- Spherical point `(r sin θ cos φ, r sin θ sin φ, r cos θ)`. -/
def sphPoint (r θ φ : ℝ) : R3 :=
  ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

/-- Surface integral `∫_{S_r} f dS = ∫_0^π ∫_0^{2π} f(x(r, θ, φ)) r² sin θ dφ dθ`. -/
def sphereIntegral (r : ℝ) (f : R3 → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    f (sphPoint r θ φ) * (r ^ 2 * Real.sin θ)

/-! ### Mie–Elsasser decomposition -/

/-- Spherical shell `{r₁ < |x| < r₂}` for `r₁ > 0`, or the ball `{|x| < r₂}` (origin
included) for `r₁ = 0`; `r₂ = ⊤` encodes `r₂ = ∞`. -/
def shellE (r₁ : ℝ) (r₂ : WithTop ℝ) : Set R3 :=
  {x | (r₁ = 0 ∨ r₁ < eNorm x) ∧ ((eNorm x : ℝ) : WithTop ℝ) < r₂}

/-- Euler (radial) derivative `D f(x) = x · ∇f(x) = r ∂_r f`. -/
def eulerOp (f : R3 → ℝ) (x : R3) : ℝ := dot x (grad f x)

/-- Angular Laplacian `ℒ² f = -r² ∇_H² f`, through the identity `r² ∇² = D² + D - ℒ²` with
`D = r ∂_r`: `ℒ² f = D(D f) + D f - |x|² ∇² f`; its eigenvalues on spherical harmonics of
degree `l` are `l (l + 1)`. -/
def angularLaplacian (f : R3 → ℝ) (x : R3) : ℝ :=
  eulerOp (eulerOp f) x + eulerOp f x - normSq x * lap f x

/-- Poloidal field `∇ × ∇ × (P x)`. -/
def poloidal (P : R3 → ℝ) (x : R3) : R3 := curl (fun y => curl (fun z => P z • z) y) x

/-- Toroidal field `∇ × (T x)`. -/
def toroidal (T : R3 → ℝ) (x : R3) : R3 := curl (fun y => T y • y) x

/-- **Mie–Elsasser poloidal–toroidal decomposition on spherical shells.**
Let `0 ≤ r₁ < r₂ ≤ ∞` and `V` the shell `r₁ < |x| < r₂` (the ball `|x| < r₂`, origin
included, if `r₁ = 0`). Let `B ∈ C^∞(V; ℝ³)` with `∇ · B = 0` and, if `r₁ > 0`, zero flux
`∫_{S_r} B · r̂ dS = 0` through every sphere `r₁ < r < r₂`. Then there are
`P, T ∈ C^∞(V)` with `B = ∇ × ∇ × (P x) + ∇ × (T x)` and `∫_{S_r} P = ∫_{S_r} T = 0` for each
`r`; they satisfy `ℒ² P = x · B` and `ℒ² T = x · (∇ × B)`; under the zero-mean
normalization they are unique, and without it they are unique up to adding functions of
`r` alone; the toroidal part is tangent to the spheres and the poloidal part carries all of
`x · B`.

Sources: G. Mie, *Beiträge zur Optik trüber Medien, speziell kolloidaler Metallösungen*,
Annalen der Physik 25 (1908); W. M. Elsasser, *Induction effects in terrestrial magnetism.
Part I. Theory*, Physical Review 69 (1946); G. Backus, *Poloidal and toroidal fields in
geomagnetic field modeling*, Reviews of Geophysics 24 (1986). -/
public theorem_wanted mie_elsasser_poloidal_toroidal_decomposition
    (r₁ : ℝ) (r₂ : WithTop ℝ) (B : R3 → R3) (hr₁ : 0 ≤ r₁) (hr : (r₁ : WithTop ℝ) < r₂)
    (hB : ∀ n : ℕ, ContDiffOn ℝ n B (shellE r₁ r₂))
    (hdiv : ∀ x ∈ shellE r₁ r₂, div B x = 0)
    (hflux : 0 < r₁ → ∀ r : ℝ, r₁ < r → (r : WithTop ℝ) < r₂ →
      sphereIntegral r (fun x => dot (B x) x / r) = 0) :
    ∃ P T : R3 → ℝ,
      (∀ n : ℕ, ContDiffOn ℝ n P (shellE r₁ r₂)) ∧
      (∀ n : ℕ, ContDiffOn ℝ n T (shellE r₁ r₂)) ∧
      (∀ x ∈ shellE r₁ r₂, B x = poloidal P x + toroidal T x) ∧
      (∀ r : ℝ, r₁ < r → (r : WithTop ℝ) < r₂ →
        sphereIntegral r P = 0 ∧ sphereIntegral r T = 0) ∧
      (∀ x ∈ shellE r₁ r₂,
        angularLaplacian P x = dot x (B x) ∧ angularLaplacian T x = dot x (curl B x)) ∧
      (∀ P' T' : R3 → ℝ,
        (∀ n : ℕ, ContDiffOn ℝ n P' (shellE r₁ r₂)) →
        (∀ n : ℕ, ContDiffOn ℝ n T' (shellE r₁ r₂)) →
        (∀ x ∈ shellE r₁ r₂, B x = poloidal P' x + toroidal T' x) →
        (∀ r : ℝ, r₁ < r → (r : WithTop ℝ) < r₂ →
          sphereIntegral r P' = 0 ∧ sphereIntegral r T' = 0) →
        ∀ x ∈ shellE r₁ r₂, P' x = P x ∧ T' x = T x) ∧
      (∀ P' T' : R3 → ℝ,
        (∀ n : ℕ, ContDiffOn ℝ n P' (shellE r₁ r₂)) →
        (∀ n : ℕ, ContDiffOn ℝ n T' (shellE r₁ r₂)) →
        (∀ x ∈ shellE r₁ r₂, B x = poloidal P' x + toroidal T' x) →
        ∃ f g : ℝ → ℝ, ∀ x ∈ shellE r₁ r₂,
          P' x = P x + f (eNorm x) ∧ T' x = T x + g (eNorm x)) ∧
      (∀ x ∈ shellE r₁ r₂,
        dot x (toroidal T x) = 0 ∧ dot x (poloidal P x) = dot x (B x))

/-! ### Backus's scalar-intensity non-uniqueness -/

/-- `U` is an internal-source potential outside the sphere `|x| = a` with no monopole: `U`
is `C^∞` and harmonic in `|x| > a`, `U = O(|x|⁻²)` as `|x| → ∞`, and its gradient is
continuous on `|x| ≥ a`. -/
def IsInternalPotential (a : ℝ) (U : R3 → ℝ) : Prop :=
  (∀ n : ℕ, ContDiffOn ℝ n U (extE a)) ∧
  (∀ x ∈ extE a, lap U x = 0) ∧
  (∃ C R : ℝ, ∀ x, R ≤ eNorm x → |U x| ≤ C / eNorm x ^ 2) ∧
  ContinuousOn (grad U) (extClosedE a)

/-- Membership in `ℋ`: `B = -∇U` on `|x| ≥ a` for an internal-source potential `U`. -/
def InInternalFieldSpace (a : ℝ) (B : R3 → R3) : Prop :=
  ∃ U : R3 → ℝ, IsInternalPotential a U ∧ ∀ x ∈ extClosedE a, B x = -grad U x

/-- Legendre polynomial by Rodrigues' formula `P_n(x) = (2ⁿ n!)⁻¹ dⁿ/dxⁿ (x² - 1)ⁿ`. -/
def legendreP (n : ℕ) (x : ℝ) : ℝ :=
  (1 / (2 ^ n * (Nat.factorial n : ℝ))) * (deriv^[n] (fun y : ℝ => (y ^ 2 - 1) ^ n)) x

/-- Unnormalized associated Legendre function `P_n^1(x) = (1 - x²)^{1/2} P_n'(x)`. -/
def assocLegendre1 (n : ℕ) (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2) * deriv (legendreP n) x

/-- Backus coefficients indexed by `k` with odd degree `n = 2k + 1`: `c₁ = 1` and
`c_{n+2} = -n (n + 2)(2n + 5) / (3 (n + 3)² (2n + 1)) c_n`. -/
def backusCoeff : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    -(((2 * k + 1 : ℝ)) * ((2 * k + 1 : ℝ) + 2) * (2 * (2 * k + 1 : ℝ) + 5)) /
      (3 * ((2 * k + 1 : ℝ) + 3) ^ 2 * (2 * (2 * k + 1 : ℝ) + 1)) * backusCoeff k

/-- Axial dipole potential `U_M = a (a/r)² cos θ = a (a/r)² x₂ / r`. -/
def axialDipolePotential (a : ℝ) (x : R3) : ℝ := a * (a / eNorm x) ^ 2 * (x 2 / eNorm x)

/-- `k`-th term `c_n (a/r)^{n+1} P_n^1(cos θ) cos φ`, `n = 2k + 1`, of Backus's series, with
`cos θ = x₂ / r` and `cos φ = x₀ / √(x₀² + x₁²)`. -/
def backusTerm (a : ℝ) (k : ℕ) (x : R3) : ℝ :=
  backusCoeff k * (a / eNorm x) ^ (2 * k + 2) * assocLegendre1 (2 * k + 1) (x 2 / eNorm x) *
    (x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2))

/-- Backus's companion potential `U_N = a ∑_{n odd} c_n (a/r)^{n+1} P_n^1(cos θ) cos φ`. -/
def backusCompanionPotential (a : ℝ) (x : R3) : ℝ := a * ∑' k : ℕ, backusTerm a k x

/-- **Backus's non-uniqueness theorem for geomagnetic scalar intensity.**
Let `a > 0`, `S = {|x| = a}`, and `ℋ` the fields `B = -∇U` of internal sources with no
monopole (`U` harmonic in `|x| > a`, `U = O(|x|⁻²)`, `B` continuous on `|x| ≥ a`). Then:
1. There are `B, B' ∈ ℋ` with `B' ≠ B`, `B' ≠ -B`, but `|B| = |B'|` on `S`.
2. If `M, N ∈ ℋ` are nonzero with `M · N = 0` on `S`, then `B = M + N`, `B' = M - N` is such
   a pair (by `|M ± N|² = |M|² + |N|² ± 2 M · N`).
3. For the axial dipole `U_M = a (a/r)² cos θ`, the series
   `U_N = a ∑_{n odd} c_n (a/r)^{n+1} P_n^1(cos θ) cos φ` with `c₁ = 1`,
   `c_{n+2} = -n(n+2)(2n+5)/(3(n+3)²(2n+1)) c_n` has `|c_{n+2}/c_n| → 1/3`, converges for
   `r > a/√3`, is real-analytic on `|x| ≥ a`, and gives a nonzero `N = -∇U_N ∈ ℋ` with
   `M · N = 0` on `S`.

Sources: G. E. Backus, *Non-uniqueness of the external geomagnetic field determined by
surface intensity measurements*, Journal of Geophysical Research 75 (1970); G. Backus,
R. Parker and C. Constable, *Foundations of Geomagnetism*, Cambridge University Press
(1996). -/
public theorem_wanted backus_scalar_intensity_nonuniqueness (a : ℝ) (ha : 0 < a) :
    (∃ B B' : R3 → R3, InInternalFieldSpace a B ∧ InInternalFieldSpace a B' ∧
      (∃ x ∈ extClosedE a, B' x ≠ B x) ∧ (∃ x ∈ extClosedE a, B' x ≠ -B x) ∧
      ∀ x ∈ sphereE a, normSq (B x) = normSq (B' x)) ∧
    (∀ M N : R3 → R3, InInternalFieldSpace a M → InInternalFieldSpace a N →
      (∃ x ∈ extClosedE a, M x ≠ 0) → (∃ x ∈ extClosedE a, N x ≠ 0) →
      (∀ x ∈ sphereE a, dot (M x) (N x) = 0) →
      InInternalFieldSpace a (fun x => M x + N x) ∧
      InInternalFieldSpace a (fun x => M x - N x) ∧
      (∃ x ∈ extClosedE a, M x - N x ≠ M x + N x) ∧
      (∃ x ∈ extClosedE a, M x - N x ≠ -(M x + N x)) ∧
      ∀ x ∈ sphereE a, normSq (M x + N x) = normSq (M x - N x)) ∧
    Tendsto (fun k => |backusCoeff (k + 1) / backusCoeff k|) atTop (nhds (1 / 3)) ∧
    (∀ x : R3, a ^ 2 / 3 < normSq x → Summable (fun k => backusTerm a k x)) ∧
    AnalyticOnNhd ℝ (backusCompanionPotential a) (extClosedE a) ∧
    IsInternalPotential a (axialDipolePotential a) ∧
    IsInternalPotential a (backusCompanionPotential a) ∧
    (∃ x ∈ sphereE a, grad (backusCompanionPotential a) x ≠ 0) ∧
    ∀ x ∈ sphereE a,
      dot (grad (axialDipolePotential a) x) (grad (backusCompanionPotential a) x) = 0

/-! ### Roberts–Scott–Backus null-flux theorem -/

/-- Radial projection `y ↦ (c / |y|) y` onto the sphere `|x| = c`. -/
def radialProj (c : ℝ) (y : R3) : R3 := (c / eNorm y) • y

/-- Surface divergence `∇_H · F` on `|x| = c` of a tangent field `F`, computed as the
divergence of its `0`-homogeneous radial extension `y ↦ F(c y / |y|)`. -/
def surfaceDiv (c : ℝ) (F : R3 → R3) (x : R3) : ℝ := div (fun y => F (radialProj c y)) x

/-- Surface gradient `∇_H f` on `|x| = c`, the gradient of the radial extension of `f`. -/
def surfaceGrad (c : ℝ) (f : R3 → ℝ) (x : R3) : R3 := grad (fun y => f (radialProj c y)) x

/-- Boundary of `A` relative to the surface `S`: `closure A ∩ closure (S \ A)`. -/
def relFrontier (S A : Set R3) : Set R3 := closure A ∩ closure (S \ A)

/-- Radial field `B_r = B · x / c` on the core–mantle boundary `|x| = c`. -/
def radialField (c : ℝ) (B : ℝ → R3 → R3) (t : ℝ) (x : R3) : ℝ := dot (B t x) x / c

/-- **Roberts–Scott–Backus frozen-flux null-flux theorem.**
The core `|x| < c` is a perfectly conducting fluid with smooth velocity `u`, `u · r̂ = 0`
on `S = {|x| = c}`; the mantle is an insulator, and `B` is smooth up to `S` from inside,
satisfies `∂_t B = ∇ × (u × B)` in the core, and has `B_r` continuous across `S` (so `B_r`
below is the core-side value). Let `Y` be the flow of `u_H = u|_S` on `S`. Then:
1. `∂_t B_r + ∇_H · (u_H B_r) = 0` on `S`;
2. for a closed region `S₀ ⊆ S` bounded by a curve on which `B_r = 0` and `∇_H B_r ≠ 0`,
   `S(t) = Y(S₀, t)` is again bounded by a null-flux curve and `∫_{S(t)} B_r dS` is constant;
3. if every zero of `B_r` on `S` is regular at all times, the flow carries the null-flux
   curves onto the null-flux curves (so their number and topology are invariant) and the
   total unsigned flux `∫_S |B_r| dS` is constant.

Sources: P. H. Roberts and S. Scott, *On analysis of the secular variation. 1. A
hydromagnetic constraint: theory*, Journal of Geomagnetism and Geoelectricity 17 (1965);
G. E. Backus, *Kinematics of geomagnetic secular variation in a perfectly conducting core*,
Philosophical Transactions of the Royal Society of London A 263 (1968). -/
public theorem_wanted roberts_scott_backus_null_flux_theorem
    (c : ℝ) (u B Y : ℝ → R3 → R3) (hc : 0 < c)
    (hu : ∀ n : ℕ, ContDiffOn ℝ n (fun q : ℝ × R3 => u q.1 q.2) (Ici 0 ×ˢ closedBallE c))
    (hB : ∀ n : ℕ, ContDiffOn ℝ n (fun q : ℝ × R3 => B q.1 q.2) (Ici 0 ×ˢ closedBallE c))
    (htan : ∀ t ≥ (0 : ℝ), ∀ x ∈ sphereE c, dot (u t x) x = 0)
    (hind : ∀ t > (0 : ℝ), ∀ x ∈ ballE c,
      deriv (fun s => B s x) t = curl (fun y => cross (u t y) (B t y)) x)
    (hY0 : ∀ x ∈ sphereE c, Y 0 x = x)
    (hYS : ∀ t ≥ (0 : ℝ), ∀ x ∈ sphereE c, Y t x ∈ sphereE c)
    (hYode : ∀ t ≥ (0 : ℝ), ∀ x ∈ sphereE c,
      HasDerivWithinAt (fun s => Y s x) (u t (Y t x)) (Ici 0) t) :
    (∀ t > (0 : ℝ), ∀ x ∈ sphereE c,
      deriv (fun s => radialField c B s x) t +
        surfaceDiv c (fun y => radialField c B t y • u t y) x = 0) ∧
    (∀ S₀ : Set R3, S₀ ⊆ sphereE c → IsClosed S₀ →
      (∀ x ∈ relFrontier (sphereE c) S₀,
        radialField c B 0 x = 0 ∧ surfaceGrad c (radialField c B 0) x ≠ 0) →
      ∀ t ≥ (0 : ℝ),
        (∀ y ∈ relFrontier (sphereE c) (Y t '' S₀), radialField c B t y = 0) ∧
        sphereIntegral c ((Y t '' S₀).indicator (radialField c B t)) =
          sphereIntegral c (S₀.indicator (radialField c B 0))) ∧
    ((∀ t ≥ (0 : ℝ), ∀ x ∈ sphereE c,
        radialField c B t x = 0 → surfaceGrad c (radialField c B t) x ≠ 0) →
      (∀ t ≥ (0 : ℝ), Y t '' {x | x ∈ sphereE c ∧ radialField c B 0 x = 0} =
        {y | y ∈ sphereE c ∧ radialField c B t y = 0}) ∧
      ∀ t ≥ (0 : ℝ), sphereIntegral c (fun x => |radialField c B t x|) =
        sphereIntegral c (fun x => |radialField c B 0 x|))

/-! ### Parker's transonic solar wind -/

/-- Parker integral `H(r, v) = v²/c² - ln(v²/c²) - 4 ln(r/r_c) - 4 r_c/r`. -/
def parkerH (c rc r v : ℝ) : ℝ :=
  v ^ 2 / c ^ 2 - Real.log (v ^ 2 / c ^ 2) - 4 * Real.log (r / rc) - 4 * rc / r

/-- Smooth positive solution on `r > r₀` of the isothermal wind velocity equation
`(v - c²/v) v' = 2c²/r - GM/r²`. -/
def IsWindSolution (G M c r₀ : ℝ) (v : ℝ → ℝ) : Prop :=
  (∀ r > r₀, 0 < v r) ∧ (∀ n : ℕ, ContDiffOn ℝ n v (Ioi r₀)) ∧
  ∀ r > r₀, (v r - c ^ 2 / v r) * deriv v r = 2 * c ^ 2 / r - G * M / r ^ 2

/-- **Parker's transonic solar-wind critical-point theorem.**
Let `G, M, c > 0`, `p = c² ρ`, and consider smooth steady flows `v, ρ > 0` on `r > r₀ > 0`
with `(ρ v r²)' = 0` and `ρ v v' = -c² ρ' - GM ρ/r²`; let `r_c = GM/(2c²) > r₀`. Then:
1. `(v - c²/v) v' = 2c²/r - GM/r²`, and its smooth positive solutions are exactly the curves
   on which `H(r, v)` is constant;
2. the only singular point in `r, v > 0` is `(r_c, c)`, where `H = -3`; the level set
   `H = -3` consists of two smooth curves (graphs over `r > 0`) crossing transversally
   there, one accelerating everywhere;
3. exactly one solution is subsonic on `(r₀, r_c)`, smooth through `r_c` and supersonic on
   `r > r_c`; it lies on `H = -3`, has `v' > 0`, `v ~ 2c √(ln(r/r_c))`, and `ρ, p → 0`;
   every other smooth solution on `(r₀, ∞)` is everywhere subsonic, everywhere supersonic,
   or the decelerating branch of `H = -3` (double-valued solution curves are not functions
   of `r` and do not arise); everywhere-subsonic breezes have `p → L > 0`.

Sources: E. N. Parker, *Dynamics of the interplanetary gas and magnetic fields*,
Astrophysical Journal 128 (1958); E. N. Parker, *Interplanetary Dynamical Processes*,
Interscience (1963); H. J. G. L. M. Lamers and J. P. Cassinelli, *Introduction to Stellar
Winds*, Cambridge University Press (1999). -/
public theorem_wanted parker_transonic_solar_wind_critical_point
    (G M c r₀ : ℝ) (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) (hr₀ : 0 < r₀)
    (hr₀c : r₀ < G * M / (2 * c ^ 2)) :
    (∀ v ρ : ℝ → ℝ, (∀ r > r₀, 0 < v r ∧ 0 < ρ r) →
      (∀ n : ℕ, ContDiffOn ℝ n v (Ioi r₀)) → (∀ n : ℕ, ContDiffOn ℝ n ρ (Ioi r₀)) →
      (∀ r > r₀, deriv (fun s => ρ s * v s * s ^ 2) r = 0) →
      (∀ r > r₀, ρ r * v r * deriv v r = -(c ^ 2 * deriv ρ r) - G * M * ρ r / r ^ 2) →
      ∀ r > r₀, (v r - c ^ 2 / v r) * deriv v r = 2 * c ^ 2 / r - G * M / r ^ 2) ∧
    (∀ v : ℝ → ℝ, (∀ r > r₀, 0 < v r) → (∀ n : ℕ, ContDiffOn ℝ n v (Ioi r₀)) →
      ((∀ r > r₀, (v r - c ^ 2 / v r) * deriv v r = 2 * c ^ 2 / r - G * M / r ^ 2) ↔
        ∃ C : ℝ, ∀ r > r₀, parkerH c (G * M / (2 * c ^ 2)) r (v r) = C)) ∧
    (∀ r v : ℝ, 0 < r → 0 < v →
      ((v - c ^ 2 / v = 0 ∧ 2 * c ^ 2 / r - G * M / r ^ 2 = 0) ↔
        (r = G * M / (2 * c ^ 2) ∧ v = c))) ∧
    parkerH c (G * M / (2 * c ^ 2)) (G * M / (2 * c ^ 2)) c = -3 ∧
    (∃ vp vm : ℝ → ℝ,
      (∀ n : ℕ, ContDiffOn ℝ n vp (Ioi 0)) ∧ (∀ n : ℕ, ContDiffOn ℝ n vm (Ioi 0)) ∧
      (∀ r > (0 : ℝ), 0 < vp r ∧ 0 < vm r) ∧
      {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ parkerH c (G * M / (2 * c ^ 2)) q.1 q.2 = -3} =
        {q : ℝ × ℝ | 0 < q.1 ∧ q.2 = vp q.1} ∪ {q : ℝ × ℝ | 0 < q.1 ∧ q.2 = vm q.1} ∧
      vp (G * M / (2 * c ^ 2)) = c ∧ vm (G * M / (2 * c ^ 2)) = c ∧
      deriv vp (G * M / (2 * c ^ 2)) ≠ deriv vm (G * M / (2 * c ^ 2)) ∧
      ∀ r > (0 : ℝ), 0 < deriv vp r) ∧
    (∃ v : ℝ → ℝ, IsWindSolution G M c r₀ v ∧
      (∀ r ∈ Ioo r₀ (G * M / (2 * c ^ 2)), v r < c) ∧
      (∀ r > G * M / (2 * c ^ 2), c < v r) ∧
      (∀ w : ℝ → ℝ, IsWindSolution G M c r₀ w →
        (∀ r ∈ Ioo r₀ (G * M / (2 * c ^ 2)), w r < c) →
        (∀ r > G * M / (2 * c ^ 2), c < w r) → EqOn w v (Ioi r₀)) ∧
      (∀ r > r₀, parkerH c (G * M / (2 * c ^ 2)) r (v r) = -3) ∧
      (∀ r > r₀, 0 < deriv v r) ∧
      Tendsto (fun r => v r / (2 * c * Real.sqrt (Real.log (r / (G * M / (2 * c ^ 2))))))
        atTop (nhds 1) ∧
      (∀ ρ : ℝ → ℝ, (∀ r > r₀, 0 < ρ r) → (∀ n : ℕ, ContDiffOn ℝ n ρ (Ioi r₀)) →
        (∀ r > r₀, deriv (fun s => ρ s * v s * s ^ 2) r = 0) →
        Tendsto ρ atTop (nhds 0) ∧ Tendsto (fun r => c ^ 2 * ρ r) atTop (nhds 0)) ∧
      (∀ w : ℝ → ℝ, IsWindSolution G M c r₀ w →
        EqOn w v (Ioi r₀) ∨ (∀ r > r₀, w r < c) ∨ (∀ r > r₀, c < w r) ∨
        ((∀ r ∈ Ioo r₀ (G * M / (2 * c ^ 2)), c < w r) ∧
          ∀ r > G * M / (2 * c ^ 2), w r < c))) ∧
    (∀ w ρ : ℝ → ℝ, IsWindSolution G M c r₀ w → (∀ r > r₀, w r < c) →
      (∀ r > r₀, 0 < ρ r) → (∀ n : ℕ, ContDiffOn ℝ n ρ (Ioi r₀)) →
      (∀ r > r₀, deriv (fun s => ρ s * w s * s ^ 2) r = 0) →
      ∃ L : ℝ, 0 < L ∧ Tendsto (fun r => c ^ 2 * ρ r) atTop (nhds L))

end

end WantedExt.EarthScience.GeomagneticFieldsCoreFluxSolarWindWanted
