/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Fin.VecNotation

/-!
# Hydrostatic planetary figures and rotation

Formal target statements for five results on equilibrium figures of rotating
self-gravitating fluid planets:

1. Clairaut's theorem of geodesy `f + β = 5m/2 + O(f^2)`.
2. Clairaut's differential equation, Radau's equation and identity, and the
   Radau–Darwin moment-of-inertia theorem.
3. The Maclaurin spheroid and Jacobi triaxial ellipsoid sequences and their
   bifurcation.
4. Lichtenstein's existence theorem for slowly rotating layered fluid planets.
5. The Poincaré–Wavre theorem on barotropic rotation.

Space is modelled as coordinate vectors `Fin 3 → ℝ` with the Euclidean norm
written out explicitly; partial derivatives are directional derivatives along
the coordinate axes.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set

namespace WantedExt.EarthScience.HydrostaticPlanetaryFiguresRotationWanted

noncomputable section

/-- Points `x = (x₀, x₁, x₂)` of three-dimensional space. -/
abbrev Point3 : Type := Fin 3 → ℝ

/-- Euclidean norm `|x| = √(x₀² + x₁² + x₂²)`. -/
def euclidNorm (x : Point3) : ℝ := Real.sqrt (∑ i : Fin 3, x i ^ 2)

/-- Partial derivative `∂_i f (x) = d/dt f (x + t eᵢ)` at `t = 0`. -/
def pd (i : Fin 3) (f : Point3 → ℝ) (x : Point3) : ℝ :=
  deriv (fun t : ℝ => f (x + t • Pi.single i (1 : ℝ))) 0

/-- Gradient vector `∇f (x) = (∂₀ f, ∂₁ f, ∂₂ f)(x)`. -/
def grad3 (f : Point3 → ℝ) (x : Point3) : Point3 := fun i => pd i f x

/-- Gradient magnitude `|∇f (x)|`. -/
def gradNorm (f : Point3 → ℝ) (x : Point3) : ℝ := euclidNorm (grad3 f x)

/-- Laplacian `Δf = ∑ᵢ ∂ᵢ ∂ᵢ f`. -/
def laplacian3 (f : Point3 → ℝ) (x : Point3) : ℝ := ∑ i : Fin 3, pd i (pd i f) x

/-- `f` is harmonic on `U`: `C^2` near every point of `U` with `Δf = 0` there. -/
def IsHarmonicOn (f : Point3 → ℝ) (U : Set Point3) : Prop :=
  ∀ x ∈ U, ContDiffAt ℝ 2 f x ∧ laplacian3 f x = 0

/-- Cross product `u × v` in coordinates. -/
def cross3 (u v : Point3) : Point3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Curl `∇ × g` of a vector field `g`, in coordinates. -/
def curl3 (g : Point3 → Point3) (x : Point3) : Point3 :=
  ![pd 1 (fun y => g y 2) x - pd 2 (fun y => g y 1) x,
    pd 2 (fun y => g y 0) x - pd 0 (fun y => g y 2) x,
    pd 0 (fun y => g y 1) x - pd 1 (fun y => g y 0) x]

/-- Point with spherical coordinates `(r, θ, φ)`, `θ` the co-latitude:
`(r sin θ cos φ, r sin θ sin φ, r cos θ)`. -/
def sphPoint (r θ φ : ℝ) : Point3 :=
  ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

/-- Co-latitude `θ = arccos (x₂ / |x|)` of a nonzero point. -/
def colat (x : Point3) : ℝ := Real.arccos (x 2 / euclidNorm x)

/-- Cylindrical radius `s = √(x₀² + x₁²)`. -/
def cylR (x : Point3) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

/-- Rotation by angle `α` about the `x₂`-axis. -/
def rotZ (α : ℝ) (x : Point3) : Point3 :=
  ![Real.cos α * x 0 - Real.sin α * x 1, Real.sin α * x 0 + Real.cos α * x 1, x 2]

/-- Legendre polynomial `P₂(t) = (3t² - 1)/2`. -/
def legendreP2 (t : ℝ) : ℝ := (3 * t ^ 2 - 1) / 2

/-- Effective gravity potential `W = V + ω²(x₀² + x₁²)/2` of a body rotating with
angular velocity `ω` about the `x₂`-axis. -/
def effectivePotential (V : Point3 → ℝ) (ω : ℝ) (x : Point3) : ℝ :=
  V x + (1 / 2 : ℝ) * ω ^ 2 * (x 0 ^ 2 + x 1 ^ 2)

/-- Rotation parameter `m = ω² a³ / (G M)`. -/
def rotationParameter (G M a ω : ℝ) : ℝ := ω ^ 2 * a ^ 3 / (G * M)

/-- Exterior `{(r, θ, φ) : 0 ≤ θ ≤ π, r > ρ(θ)}` of the axisymmetric closed
surface `r = ρ(θ)`. -/
def exteriorOfFigure (ρf : ℝ → ℝ) : Set Point3 :=
  {x | ∃ r θ φ : ℝ, θ ∈ Icc 0 Real.pi ∧ ρf θ < r ∧ x = sphPoint r θ φ}

/-- **Clairaut's theorem of geodesy.**
Consider a family of planets of fixed mass `M > 0` and equatorial radius `a`,
indexed by the flattening `f = (a - c)/a ∈ (0, f₀)`, whose surface `S_f` is the
axisymmetric, equatorially symmetric surface `r = ρ_f(θ)` with `ρ_f(π/2) = a`,
`ρ_f(0) = c = a(1 - f)` and `ρ_f(θ) = a(1 - f cos²θ) + O(f²)`, rotating with
angular velocity `ω_f` about the `x₂`-axis with `m = ω_f² a³/(GM) = O(f)`.
The potential `V_f` (the `C¹` Newtonian potential of the body) is harmonic outside
`S_f`, `V_f = GM/|x| + O(|x|^{-3})` (centre of mass at the origin), and `S_f` is a
level surface of `W_f = V_f + ω_f²(x₀² + x₁²)/2`. Then, uniformly up to `O(f²)`:
`V_f = (GM/r)[1 - J₂ (a/r)² P₂(cos θ)]` outside `S_f` with `J₂ = (2f - m)/3`;
gravity `g = |∇W_f|` on `S_f` at latitude `φ = π/2 - θ` equals
`g_e(1 + β sin²φ)` with `β = (g_p - g_e)/g_e`; and `f + β = 5m/2`.
No hypothesis on the internal density is made.

Sources: A. C. Clairaut, *Théorie de la figure de la terre* (1743);
W. A. Heiskanen and H. Moritz, *Physical Geodesy* (1967);
B. Hofmann-Wellenhof and H. Moritz, *Physical Geodesy*, 2nd ed. (2006);
H. Jeffreys, *The Earth*, 6th ed. (1976). -/
public theorem_wanted clairaut_theorem_of_geodesy
    (G M a K f₀ : ℝ) (hG : 0 < G) (hM : 0 < M) (ha : 0 < a) (hK : 0 ≤ K) (hf₀ : 0 < f₀)
    (ω : ℝ → ℝ) (ρf : ℝ → ℝ → ℝ) (V : ℝ → Point3 → ℝ) (W₀ : ℝ → ℝ)
    (hC2 : ∀ f ∈ Ioo 0 f₀, ContDiffOn ℝ 2 (ρf f) (Icc 0 Real.pi))
    (hpos : ∀ f ∈ Ioo 0 f₀, ∀ θ ∈ Icc 0 Real.pi, 0 < ρf f θ)
    (hsym : ∀ f ∈ Ioo 0 f₀, ∀ θ ∈ Icc 0 Real.pi, ρf f (Real.pi - θ) = ρf f θ)
    (hequator : ∀ f ∈ Ioo 0 f₀, ρf f (Real.pi / 2) = a)
    (hpole : ∀ f ∈ Ioo 0 f₀, ρf f 0 = a * (1 - f))
    (hshape : ∀ f ∈ Ioo 0 f₀, ∀ j ≤ 2, ∀ θ ∈ Icc 0 Real.pi,
      |iteratedDerivWithin j (fun t => ρf f t - a * (1 - f * Real.cos t ^ 2))
        (Icc 0 Real.pi) θ| ≤ K * f ^ 2)
    (hm : ∀ f ∈ Ioo 0 f₀, rotationParameter G M a (ω f) ≤ K * f)
    (hVreg : ∀ f ∈ Ioo 0 f₀, ContDiff ℝ 1 (V f))
    (hVharm : ∀ f ∈ Ioo 0 f₀, IsHarmonicOn (V f) (exteriorOfFigure (ρf f)))
    (hVfar : ∀ f ∈ Ioo 0 f₀, ∃ C₀ R₀ : ℝ, ∀ x : Point3, R₀ ≤ euclidNorm x →
      |V f x - G * M / euclidNorm x| ≤ C₀ / euclidNorm x ^ 3)
    (hlevel : ∀ f ∈ Ioo 0 f₀, ∀ θ ∈ Icc 0 Real.pi, ∀ φ : ℝ,
      effectivePotential (V f) (ω f) (sphPoint (ρf f θ) θ φ) = W₀ f) :
    ∃ (C f₁ : ℝ) (J₂ : ℝ → ℝ), 0 < f₁ ∧ f₁ ≤ f₀ ∧ ∀ f ∈ Ioo 0 f₁,
      let m := rotationParameter G M a (ω f)
      let W := effectivePotential (V f) (ω f)
      let ge := gradNorm W (sphPoint a (Real.pi / 2) 0)
      let gp := gradNorm W (sphPoint (a * (1 - f)) 0 0)
      let β := (gp - ge) / ge
      (∀ r θ φ : ℝ, θ ∈ Icc 0 Real.pi → ρf f θ < r →
        |V f (sphPoint r θ φ) -
          G * M / r * (1 - J₂ f * (a / r) ^ 2 * legendreP2 (Real.cos θ))| ≤ C * f ^ 2) ∧
      |J₂ f - (2 * f - m) / 3| ≤ C * f ^ 2 ∧
      (∀ θ ∈ Icc 0 Real.pi, ∀ φ : ℝ,
        |gradNorm W (sphPoint (ρf f θ) θ φ) - ge * (1 + β * Real.cos θ ^ 2)| ≤ C * f ^ 2) ∧
      |f + β - (5 / 2 : ℝ) * m| ≤ C * f ^ 2

/-- Mean density `ρ̄(s) = (3/s³) ∫₀ˢ ρ(t) t² dt` inside mean radius `s`. -/
def meanDensity (ρ : ℝ → ℝ) (s : ℝ) : ℝ :=
  3 / s ^ 3 * ∫ t in (0 : ℝ)..s, ρ t * t ^ 2

/-- Admissible radial density on `[0, R]`: nonnegative, non-increasing,
positive at some `s₁ ∈ (0, R]`, and continuous (within `[0, R]`) off the finite set `D`. -/
def IsRadialDensity (ρ : ℝ → ℝ) (R : ℝ) (D : Finset ℝ) : Prop :=
  (∀ s ∈ Icc 0 R, 0 ≤ ρ s) ∧ (∃ s₁ ∈ Ioc 0 R, 0 < ρ s₁) ∧ AntitoneOn ρ (Icc 0 R) ∧
    ∀ s ∈ Icc 0 R, s ∉ D → ContinuousWithinAt ρ (Icc 0 R) s

/-- Derivative of `ε` within `(0, R]`, written `ε'`. -/
def dWithin (ε : ℝ → ℝ) (R s : ℝ) : ℝ := derivWithin ε (Ioc 0 R) s

/-- `ε` is a regular solution of Clairaut's problem: `C¹` on `(0, R]`, twice
differentiable at interior continuity points of `ρ` with
`s² ε'' + 6 (ρ/ρ̄)(s ε' + ε) - 6 ε = 0`, bounded near `0`, `s ε'(s) → 0` as
`s → 0⁺`, and `R ε'(R) + 2 ε(R) = 5m/2`. -/
def IsClairautFlattening (ρ : ℝ → ℝ) (R : ℝ) (D : Finset ℝ) (m : ℝ) (ε : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 ε (Ioc 0 R) ∧
  (∀ s ∈ Ioo 0 R, s ∉ D →
    DifferentiableAt ℝ (dWithin ε R) s ∧
    s ^ 2 * deriv (dWithin ε R) s +
      6 * (ρ s / meanDensity ρ s) * (s * dWithin ε R s + ε s) - 6 * ε s = 0) ∧
  (∃ B : ℝ, ∀ s ∈ Ioc 0 R, |ε s| ≤ B) ∧
  Tendsto (fun s => s * dWithin ε R s) (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
  R * dWithin ε R R + 2 * ε R = (5 / 2 : ℝ) * m

/-- Radau's function `ψ(η) = (1 + η/2 - η²/10) / √(1 + η)`. -/
def radauPsi (η : ℝ) : ℝ := (1 + η / 2 - η ^ 2 / 10) / Real.sqrt (1 + η)

/-- **Clairaut's equation and the Radau–Darwin moment-of-inertia theorem.**
For a planet of mean radius `R`, rotating with `ω ≠ 0`, with admissible
density `ρ` (piecewise continuous, non-increasing, `ρ(0) > 0`), mass
`M = 4π ∫₀ᴿ ρ s² ds` and `m = ω² R³/(GM)`, to first order in `m`:
1. Clairaut's problem `s²ε'' + 6(ρ/ρ̄)(sε' + ε) - 6ε = 0`, `Rε'(R) + 2ε(R) = 5m/2`
   has a unique regular solution `ε` (the flattening of the level surfaces).
2. `η = sε'/ε` tends to `0` at `0`, solves Radau's equation
   `sη' + η² - η - 6 + 6(ρ/ρ̄)(η + 1) = 0`, and `0 ≤ η ≤ 3`; hence `ε > 0` is
   non-decreasing and `f = ε(R) = 5m/(2(η_R + 2))`.
3. Radau's identity `(ρ̄ s⁵ √(1+η))' = 5 ρ̄ s⁴ ψ(η)`, and `|ψ(η) - 1| < 10⁻³` on
   `[0, 3/5]`.
4. With `C = (8π/3) ∫₀ᴿ ρ s⁴ ds` and `ψ̄ = ∫ ρ̄ s⁴ ψ(η) / ∫ ρ̄ s⁴`:
   `C/(MR²) = (2/3)[1 - (2/(5ψ̄)) √(1 + η_R)]`, `η_R = 5m/(2f) - 2`, and
   `|ψ̄ - 1| < 10⁻³` when `η ≤ 3/5`. For constant density `η ≡ 0`,
   `f = 5m/4` and `C/(MR²) = 2/5`.

Sources: A. C. Clairaut (1743); R. Radau, C. R. Acad. Sci. Paris 100 (1885);
G. H. Darwin, Mon. Not. R. Astron. Soc. 60 (1899); H. Jeffreys, *The Earth*,
6th ed. (1976); H. Moritz, *The Figure of the Earth* (1990). -/
public theorem_wanted clairaut_ode_and_radau_darwin_inertia
    (ρ : ℝ → ℝ) (R G ω : ℝ) (D : Finset ℝ) (hR : 0 < R) (hG : 0 < G) (hω : ω ≠ 0)
    (hρ : IsRadialDensity ρ R D) :
    let M := 4 * Real.pi * ∫ s in (0 : ℝ)..R, ρ s * s ^ 2
    let m := ω ^ 2 * R ^ 3 / (G * M)
    ∃ ε : ℝ → ℝ, IsClairautFlattening ρ R D m ε ∧
      (∀ ε' : ℝ → ℝ, IsClairautFlattening ρ R D m ε' → EqOn ε' ε (Ioc 0 R)) ∧
      let η : ℝ → ℝ := fun s => s * dWithin ε R s / ε s
      ((∀ s ∈ Ioc 0 R, 0 < ε s) ∧ MonotoneOn ε (Ioc 0 R) ∧
        Tendsto η (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
        (∀ s ∈ Ioo 0 R, s ∉ D → DifferentiableAt ℝ η s ∧
          s * deriv η s + η s ^ 2 - η s - 6 + 6 * (ρ s / meanDensity ρ s) * (η s + 1) = 0) ∧
        (∀ s ∈ Ioc 0 R, 0 ≤ η s ∧ η s ≤ 3) ∧
        ε R = 5 * m / (2 * (η R + 2))) ∧
      (∀ s ∈ Ioo 0 R, s ∉ D →
        HasDerivAt (fun t => meanDensity ρ t * t ^ 5 * Real.sqrt (1 + η t))
          (5 * meanDensity ρ s * s ^ 4 * radauPsi (η s)) s) ∧
      (∀ x ∈ Icc (0 : ℝ) (3 / 5), |radauPsi x - 1| < 1 / 1000) ∧
      (let C := 8 * Real.pi / 3 * ∫ s in (0 : ℝ)..R, ρ s * s ^ 4
       let ψbar := (∫ s in (0 : ℝ)..R, meanDensity ρ s * s ^ 4 * radauPsi (η s)) /
         ∫ s in (0 : ℝ)..R, meanDensity ρ s * s ^ 4
       C / (M * R ^ 2) = 2 / 3 * (1 - 2 / (5 * ψbar) * Real.sqrt (1 + η R)) ∧
       η R = 5 * m / (2 * ε R) - 2 ∧
       ((∀ s ∈ Ioc 0 R, η s ≤ 3 / 5) → |ψbar - 1| < 1 / 1000) ∧
       ((∀ s ∈ Icc 0 R, ρ s = ρ 0) →
         (∀ s ∈ Ioc 0 R, η s = 0) ∧ ε R = 5 * m / 4 ∧ C / (M * R ^ 2) = 2 / 5))

/-- Ellipsoid potential integral `A_i = a₁a₂a₃ ∫₀^∞ du / ((aᵢ² + u) Δ(u))`,
`Δ(u) = √((a₁² + u)(a₂² + u)(a₃² + u))`, with `aᵢ = ai`. -/
def ellA (a₁ a₂ a₃ ai : ℝ) : ℝ :=
  a₁ * a₂ * a₃ * ∫ u in Ioi (0 : ℝ),
    1 / ((ai ^ 2 + u) * Real.sqrt ((a₁ ^ 2 + u) * (a₂ ^ 2 + u) * (a₃ ^ 2 + u)))

/-- Index symbol `A₁₂ = a₁a₂a₃ ∫₀^∞ du / ((a₁² + u)(a₂² + u) Δ(u))`. -/
def ellA12 (a₁ a₂ a₃ : ℝ) : ℝ :=
  a₁ * a₂ * a₃ * ∫ u in Ioi (0 : ℝ),
    1 / ((a₁ ^ 2 + u) * (a₂ ^ 2 + u) *
      Real.sqrt ((a₁ ^ 2 + u) * (a₂ ^ 2 + u) * (a₃ ^ 2 + u)))

/-- Solid ellipsoid `x₀²/a₁² + x₁²/a₂² + x₂²/a₃² < 1` (open) or `≤ 1` (closed). -/
def ellQuad (a₁ a₂ a₃ : ℝ) (x : Point3) : ℝ :=
  x 0 ^ 2 / a₁ ^ 2 + x 1 ^ 2 / a₂ ^ 2 + x 2 ^ 2 / a₃ ^ 2

/-- Relative equilibrium of the homogeneous ellipsoid of density `ρ` rotating with
`Ω` about `x₂`: a pressure `p`, continuous on the closed ellipsoid, differentiable
inside with `∇p = ρ ∇(V + Ω²(x₀² + x₁²)/2)` where
`V(x) = Gρ ∫_E dy / |x - y|`, positive inside and zero on the boundary. -/
def IsEllipsoidEquilibrium (G ρ Ω a₁ a₂ a₃ : ℝ) : Prop :=
  let E : Set Point3 := {y | ellQuad a₁ a₂ a₃ y ≤ 1}
  let V : Point3 → ℝ := fun x => G * ρ * ∫ y in E, 1 / euclidNorm (x - y)
  ∃ p : Point3 → ℝ, ContinuousOn p E ∧
    (∀ x, ellQuad a₁ a₂ a₃ x < 1 → DifferentiableAt ℝ p x ∧ 0 < p x ∧
      ∀ i : Fin 3, pd i p x = ρ * pd i (effectivePotential V Ω) x) ∧
    ∀ x, ellQuad a₁ a₂ a₃ x = 1 → p x = 0

/-- Maclaurin function `F(e) = (2√(1-e²)/e³)(3 - 2e²) arcsin e - 6(1 - e²)/e²`. -/
def maclaurinFn (e : ℝ) : ℝ :=
  2 * Real.sqrt (1 - e ^ 2) / e ^ 3 * (3 - 2 * e ^ 2) * Real.arcsin e -
    6 * (1 - e ^ 2) / e ^ 2

/-- **Maclaurin spheroid and Jacobi ellipsoid bifurcation theorem.**
For `ρ, G > 0`, `Ω ≠ 0`, `a₁ ≥ a₂ > 0`, `a₃ > 0`, the ellipsoid is in relative
equilibrium iff `(A₁ - Ω̃)a₁² = (A₂ - Ω̃)a₂² = A₃a₃²`, `Ω̃ = Ω²/(2πGρ)`.
1. Maclaurin (`a₁ = a₂ = a`, `a₃ = c`): equilibrium forces `c < a`, and then holds
   iff `Ω²/(πGρ) = F(e)`, `e = √(1 - c²/a²)`; `F → 0` at `0⁺` and `1⁻`, with a single
   maximum `≈ 0.4493` at `e ≈ 0.9300`, so each value in `(0, F_max)` is attained
   by exactly two eccentricities, values above `F_max` by none.
2. Jacobi (`a₁ > a₂`): equilibrium iff `a₁²a₂²A₁₂ = a₃²A₃` and
   `Ω²/(2πGρ) = A₁ - a₂²A₁₂`, and then `a₁ > a₂ > a₃`; up to scale the solutions
   are `(1, t, b(t))`, `t ∈ (0, 1)`, and `Ω²/(πGρ)` increases strictly in `t`
   from `0` (as `t → 0⁺`) to `≈ 0.3742` (as `t → 1⁻`).
3. Bifurcation: `b(t) → c₀`, the unique `c₀ ∈ (0, 1)` with
   `A₁₂(1,1,c₀) = c₀² A₃(1,1,c₀)`; there `e ≈ 0.8127`, `c₀ ≈ 0.5827`,
   `Ω²/(πGρ) ≈ 0.3742`.

Sources: C. Maclaurin, *A Treatise of Fluxions* (1742); C. G. J. Jacobi,
Ann. Phys. Chem. 33 (1834); S. Chandrasekhar, *Ellipsoidal Figures of
Equilibrium* (1969); H. Poincaré, *Figures d'équilibre d'une masse fluide* (1902). -/
public theorem_wanted maclaurin_spheroid_jacobi_ellipsoid_bifurcation
    (G ρ : ℝ) (hG : 0 < G) (hρ : 0 < ρ) :
    (∀ Ω a₁ a₂ a₃ : ℝ, Ω ≠ 0 → a₂ ≤ a₁ → 0 < a₂ → 0 < a₃ →
      (IsEllipsoidEquilibrium G ρ Ω a₁ a₂ a₃ ↔
        (ellA a₁ a₂ a₃ a₁ - Ω ^ 2 / (2 * Real.pi * G * ρ)) * a₁ ^ 2 =
            (ellA a₁ a₂ a₃ a₂ - Ω ^ 2 / (2 * Real.pi * G * ρ)) * a₂ ^ 2 ∧
          (ellA a₁ a₂ a₃ a₂ - Ω ^ 2 / (2 * Real.pi * G * ρ)) * a₂ ^ 2 =
            ellA a₁ a₂ a₃ a₃ * a₃ ^ 2)) ∧
    (∀ Ω a c : ℝ, Ω ≠ 0 → 0 < a → 0 < c →
      (IsEllipsoidEquilibrium G ρ Ω a a c → c < a) ∧
      (c < a → (IsEllipsoidEquilibrium G ρ Ω a a c ↔
        Ω ^ 2 / (Real.pi * G * ρ) = maclaurinFn (Real.sqrt (1 - c ^ 2 / a ^ 2))))) ∧
    Tendsto maclaurinFn (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
    Tendsto maclaurinFn (nhdsWithin 1 (Iio 1)) (nhds 0) ∧
    (∃ eM ∈ Ioo (0 : ℝ) 1,
      StrictMonoOn maclaurinFn (Ioc 0 eM) ∧ StrictAntiOn maclaurinFn (Ico eM 1) ∧
      |eM - 0.9300| < 5 / 10000 ∧ |maclaurinFn eM - 0.4493| < 1 / 10000 ∧
      (∀ q ∈ Ioo 0 (maclaurinFn eM), ∃ e₁ e₂ : ℝ, e₁ < e₂ ∧
        e₁ ∈ Ioo (0 : ℝ) 1 ∧ e₂ ∈ Ioo (0 : ℝ) 1 ∧
        maclaurinFn e₁ = q ∧ maclaurinFn e₂ = q ∧
        ∀ e ∈ Ioo (0 : ℝ) 1, maclaurinFn e = q → e = e₁ ∨ e = e₂) ∧
      (∀ q, maclaurinFn eM < q → ∀ e ∈ Ioo (0 : ℝ) 1, maclaurinFn e ≠ q)) ∧
    (∀ Ω a₁ a₂ a₃ : ℝ, Ω ≠ 0 → a₂ < a₁ → 0 < a₂ → 0 < a₃ →
      (IsEllipsoidEquilibrium G ρ Ω a₁ a₂ a₃ ↔
        a₁ ^ 2 * a₂ ^ 2 * ellA12 a₁ a₂ a₃ = a₃ ^ 2 * ellA a₁ a₂ a₃ a₃ ∧
        Ω ^ 2 / (2 * Real.pi * G * ρ) = ellA a₁ a₂ a₃ a₁ - a₂ ^ 2 * ellA12 a₁ a₂ a₃) ∧
      (IsEllipsoidEquilibrium G ρ Ω a₁ a₂ a₃ → a₃ < a₂)) ∧
    (∃ (b : ℝ → ℝ) (c₀ : ℝ),
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < b t ∧ ∀ a₃ : ℝ, 0 < a₃ →
        (1 ^ 2 * t ^ 2 * ellA12 1 t a₃ = a₃ ^ 2 * ellA 1 t a₃ a₃ ↔ a₃ = b t)) ∧
      (let q : ℝ → ℝ := fun t => 2 * (ellA 1 t (b t) 1 - t ^ 2 * ellA12 1 t (b t))
       StrictMonoOn q (Ioo 0 1) ∧
       Tendsto q (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
       Tendsto q (nhdsWithin 1 (Iio 1))
         (nhds (maclaurinFn (Real.sqrt (1 - c₀ ^ 2))))) ∧
      c₀ ∈ Ioo (0 : ℝ) 1 ∧ ellA12 1 1 c₀ = c₀ ^ 2 * ellA 1 1 c₀ c₀ ∧
      (∀ c ∈ Ioo (0 : ℝ) 1, ellA12 1 1 c = c ^ 2 * ellA 1 1 c c → c = c₀) ∧
      Tendsto b (nhdsWithin 1 (Iio 1)) (nhds c₀) ∧
      |Real.sqrt (1 - c₀ ^ 2) - 0.8127| < 1 / 10000 ∧ |c₀ - 0.5827| < 1 / 10000 ∧
      |maclaurinFn (Real.sqrt (1 - c₀ ^ 2)) - 0.3742| < 1 / 10000)

/-- Telescoped density of an `N`-layer body: layer `k < N` lies inside interface
`k`, `|x| < R_k (1 + h_k(θ))`, and outside interface `k - 1`, with density `ρ_k`;
`ρ_N := 0`. -/
def layeredDensity (N : ℕ) (R ρ : ℕ → ℝ) (h : ℕ → ℝ → ℝ) (x : Point3) : ℝ :=
  ∑ k ∈ Finset.range N,
    (ρ k - (if k + 1 < N then ρ (k + 1) else 0)) *
      (if euclidNorm x < R k * (1 + h k (colat x)) then 1 else 0)

/-- Newtonian potential `V(x) = G ∫ ρ(y)/|x - y| dy`. -/
def newtonPotential (G : ℝ) (dens : Point3 → ℝ) (x : Point3) : ℝ :=
  G * ∫ y, dens y / euclidNorm (x - y)

/-- Radial step density `ρ(s) = ρ_k` for `R_{k-1} ≤ s < R_k` (`R_{-1} := 0`),
`ρ(s) = 0` for `s ≥ R_{N-1}`. -/
def stepDensity (N : ℕ) (R ρ : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N,
    (ρ k - (if k + 1 < N then ρ (k + 1) else 0)) * (if s < R k then 1 else 0)

/-- `h` describes an admissible rotating figure for the layered body at angular
velocity `Ω`: every `h_k` is real-analytic, even, symmetric about `π/2`
(axisymmetric and equatorially symmetric interfaces `r = R_k(1 + h_k(θ))`),
preserves the layer volume (`∫₀^π (1 + h_k)³ sin θ dθ = 2`), and every interface is
a level surface of `W = V + Ω² r² sin²θ / 2`, `V` the body's Newtonian potential. -/
def IsRotatingLayeredFigure (G : ℝ) (N : ℕ) (R ρ : ℕ → ℝ) (Ω : ℝ)
    (h : ℕ → ℝ → ℝ) : Prop :=
  ∀ k < N,
    AnalyticOnNhd ℝ (h k) univ ∧ (∀ θ, h k (-θ) = h k θ) ∧
    (∀ θ, h k (Real.pi - θ) = h k θ) ∧
    (∫ θ in (0 : ℝ)..Real.pi, (1 + h k θ) ^ 3 * Real.sin θ) = 2 ∧
    ∃ c : ℝ, ∀ θ ∈ Icc 0 Real.pi, ∀ φ : ℝ,
      effectivePotential (newtonPotential G (layeredDensity N R ρ h)) Ω
        (sphPoint (R k * (1 + h k θ)) θ φ) = c

/-- **Lichtenstein's existence theorem for rotating fluid planets.**
A body of `N ≥ 1` concentric incompressible layers with radii
`0 < R₀ < … < R_{N-1}` and densities `ρ₀ > … > ρ_{N-1} > 0` has `Ω_* > 0` such that
for `|Ω| < Ω_*` there is a rotating figure `h(Ω)`, real-analytic in `Ω²`
(`h_k(θ) = H_k(θ, Ω²)`, `H_k(θ, ·)` analytic, `H_k(θ, 0) = 0`), with `h = O(Ω²)`,
whose first-order term is Clairaut's: `∂_q H_k(θ, 0) = -(2/3) (R³/(GM)) ε₁(R_k) P₂(cos θ)`
where `ε₁` is the Clairaut flattening for `m = 1`, `R = R_{N-1}`; and the figure is
unique among admissible figures `C¹`-close to the spheres.
(Page not yet ready; function classes and normalization pending.)

Sources: L. Lichtenstein, Math. Z. 1 (1918); L. Lichtenstein,
*Gleichgewichtsfiguren rotierender Flüssigkeiten* (1933); U. Heilig,
Ann. Inst. H. Poincaré Phys. Théor. 60 (1994). -/
public theorem_wanted lichtenstein_rotating_fluid_planet_existence
    (G : ℝ) (N : ℕ) (R ρ : ℕ → ℝ) (hG : 0 < G) (hN : 1 ≤ N)
    (hR0 : 0 < R 0) (hR : ∀ k, k + 1 < N → R k < R (k + 1))
    (hρ : ∀ k, k + 1 < N → ρ (k + 1) < ρ k) (hρpos : ∀ k < N, 0 < ρ k) :
    let M := ∫ y, layeredDensity N R ρ (fun _ _ => 0) y
    ∃ (Ωs δ C : ℝ) (H : ℕ → ℝ → ℝ → ℝ) (ε₁ : ℝ → ℝ), 0 < Ωs ∧ 0 < δ ∧
      IsClairautFlattening (stepDensity N R ρ) (R (N - 1))
        ((Finset.range N).image R) 1 ε₁ ∧
      (∀ k < N, ∀ θ : ℝ, AnalyticOnNhd ℝ (H k θ) (Ioo (-Ωs ^ 2) (Ωs ^ 2)) ∧
        H k θ 0 = 0 ∧
        deriv (H k θ) 0 = -(2 / 3) * (R (N - 1) ^ 3 / (G * M)) * ε₁ (R k) *
          legendreP2 (Real.cos θ)) ∧
      ∀ Ω : ℝ, |Ω| < Ωs →
        IsRotatingLayeredFigure G N R ρ Ω (fun k θ => H k θ (Ω ^ 2)) ∧
        (∀ k < N, ∀ θ : ℝ, |H k θ (Ω ^ 2)| ≤ C * Ω ^ 2) ∧
        ∀ h' : ℕ → ℝ → ℝ, IsRotatingLayeredFigure G N R ρ Ω h' →
          (∀ k < N, ∀ θ : ℝ, |h' k θ| < δ ∧ |deriv (h' k) θ| < δ) →
          ∀ k < N, ∀ θ : ℝ, h' k θ = H k θ (Ω ^ 2)

/-- **Poincaré–Wavre barotropic rotation theorem.**
Let `D` be a connected open set, invariant under rotations about `x₂`, meeting
every vertical line in an interval. Let `ρ > 0` and `p` be `C¹`, the angular
velocity `ω = Ω(s, z)` be `C¹`, `Φ` be `C²`, and assume the steady Euler equation
`∇p = ρ g_eff`, `g_eff = -∇Φ + ω² s e_s = -∇Φ + ω²(x₀, x₁, 0)`. Then the following
are equivalent: (1) `∂_z(ω²) = 0`; (2) `g_eff = -∇U` for a `C¹` function `U`;
(3) `∇ × g_eff = 0`; (4) `∇ρ × g_eff = 0`; (5) `∇ρ × ∇p = 0`. In that case
`ω² = F(s)` and `U = Φ - ∫_{s₀}^s F(σ)σ dσ` is a potential for every attained
`s₀`, and near points with `∇p ≠ 0` the level sets of `U`, `p` coincide and `ρ` is
constant on them.

Sources: H. Poincaré, *Figures d'équilibre d'une masse fluide* (1902);
R. Wavre, *Figures planétaires et géodésie* (1932); J.-L. Tassoul,
*Theory of Rotating Stars* (1978). -/
public theorem_wanted poincare_wavre_barotropic_rotation_theorem
    (D : Set Point3) (ρ p Φ : Point3 → ℝ) (Ω : ℝ → ℝ → ℝ)
    (hDo : IsOpen D) (hDc : IsConnected D)
    (hDrot : ∀ α : ℝ, ∀ x ∈ D, rotZ α x ∈ D)
    (hDz : ∀ x ∈ D, ∀ y ∈ D, x 0 = y 0 → x 1 = y 1 → ∀ t ∈ Icc (0 : ℝ) 1,
      (![x 0, x 1, (1 - t) * x 2 + t * y 2] : Point3) ∈ D)
    (hρ : ContDiffOn ℝ 1 ρ D) (hρpos : ∀ x ∈ D, 0 < ρ x) (hp : ContDiffOn ℝ 1 p D)
    (hΩ : ContDiffOn ℝ 1 (fun x => Ω (cylR x) (x 2)) D) (hΦ : ContDiffOn ℝ 2 Φ D)
    (hEuler : ∀ x ∈ D, ∀ i : Fin 3, pd i p x =
      ρ x * (-pd i Φ x + Ω (cylR x) (x 2) ^ 2 * (if i = 2 then 0 else x i))) :
    let geff : Point3 → Point3 := fun x i =>
      -pd i Φ x + Ω (cylR x) (x 2) ^ 2 * (if i = 2 then 0 else x i)
    let cyl : Prop := ∀ x ∈ D, deriv (fun z => Ω (cylR x) z ^ 2) (x 2) = 0
    let IsPot : (Point3 → ℝ) → Prop := fun U =>
      ContDiffOn ℝ 1 U D ∧ ∀ x ∈ D, ∀ i : Fin 3, geff x i = -pd i U x
    ((cyl ↔ ∃ U, IsPot U) ∧ (cyl ↔ ∀ x ∈ D, curl3 geff x = 0) ∧
      (cyl ↔ ∀ x ∈ D, cross3 (grad3 ρ x) (geff x) = 0) ∧
      (cyl ↔ ∀ x ∈ D, cross3 (grad3 ρ x) (grad3 p x) = 0)) ∧
    (cyl → ∃ F : ℝ → ℝ, (∀ x ∈ D, Ω (cylR x) (x 2) ^ 2 = F (cylR x)) ∧
      ∀ s₀ ∈ cylR '' D,
        let U : Point3 → ℝ := fun x => Φ x - ∫ σ in s₀..cylR x, F σ * σ
        IsPot U ∧ ∀ x ∈ D, grad3 p x ≠ 0 → ∃ Nb ∈ nhds x, ∀ y ∈ Nb ∩ D, ∀ z ∈ Nb ∩ D,
          (p y = p z ↔ U y = U z) ∧ (p y = p z → ρ y = ρ z))

end

end WantedExt.EarthScience.HydrostaticPlanetaryFiguresRotationWanted
