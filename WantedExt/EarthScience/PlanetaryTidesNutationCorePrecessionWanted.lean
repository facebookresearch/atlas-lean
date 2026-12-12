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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Planetary tides, nutation and core precession

Formal target statements for two results on the deformation and free rotation
of planets:

1. Love numbers of a spherically symmetric elastic planet, Kelvin's closed form
   for the homogeneous incompressible sphere, and the Maxwell viscoelastic
   normal-mode expansion (Wu–Peltier).
2. Euler's free nutation, the Poincaré–Hough Chandler wobble and Free Core
   Nutation of a rigid mantle with a fluid core, and Love's elastic lengthening
   of the Chandler period.

Space is modelled as coordinate vectors `Fin 3 → ℝ` with the Euclidean norm
written out explicitly.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set

namespace WantedExt.EarthScience.PlanetaryTidesNutationCorePrecessionWanted

noncomputable section

/-- Points `x = (x₀, x₁, x₂)` of three-dimensional space. -/
abbrev Point3 : Type := Fin 3 → ℝ

/-- Euclidean norm `|x| = √(x₀² + x₁² + x₂²)`. -/
def euclidNorm (x : Point3) : ℝ := Real.sqrt (∑ i : Fin 3, x i ^ 2)

/-- Dot product `x · y = ∑ᵢ xᵢ yᵢ`. -/
def dot3 (x y : Point3) : ℝ := ∑ i : Fin 3, x i * y i

/-- Unit sphere `S² = {ξ : |ξ| = 1}`. -/
def unitSphere : Set Point3 := {ξ | euclidNorm ξ = 1}

/-- Partial derivative `∂_i f (x) = d/dt f (x + t eᵢ)` at `t = 0`. -/
def pd (i : Fin 3) (f : Point3 → ℝ) (x : Point3) : ℝ :=
  deriv (fun t : ℝ => f (x + t • Pi.single i (1 : ℝ))) 0

/-- Gradient vector `∇f (x)`. -/
def grad3 (f : Point3 → ℝ) (x : Point3) : Point3 := fun i => pd i f x

/-- Laplacian `Δf = ∑ᵢ ∂ᵢ ∂ᵢ f`. -/
def laplacian3 (f : Point3 → ℝ) (x : Point3) : ℝ := ∑ i : Fin 3, pd i (pd i f) x

/-- `f` is harmonic on `U`: `C^2` near every point of `U` with `Δf = 0` there. -/
def IsHarmonicOn (f : Point3 → ℝ) (U : Set Point3) : Prop :=
  ∀ x ∈ U, ContDiffAt ℝ 2 f x ∧ laplacian3 f x = 0

/-- `P` is a solid harmonic of degree `n`: `C²`, harmonic on all of space and
positively homogeneous of degree `n` (a harmonic homogeneous polynomial). -/
def IsSolidHarmonic (n : ℕ) (P : Point3 → ℝ) : Prop :=
  ContDiff ℝ 2 P ∧ (∀ x, laplacian3 P x = 0) ∧ ∀ (t : ℝ) (x : Point3), 0 < t →
    P (t • x) = t ^ n * P x

/-- Surface gradient on the unit sphere `∇₁P(ξ) = ∇P(ξ) - (ξ·∇P(ξ)) ξ`. -/
def surfaceGrad (P : Point3 → ℝ) (ξ : Point3) : Point3 :=
  grad3 P ξ - dot3 ξ (grad3 P ξ) • ξ

/-- Orthogonal linear maps `Q` (`|Qx| = |x|`), reflections included. -/
def IsOrthogonalMap (Q : Point3 →ₗ[ℝ] Point3) : Prop := ∀ x, euclidNorm (Q x) = euclidNorm x

/-- Static surface response of a spherically symmetric, isotropic, linear planet of
surface gravity `g` to degree-`n` forcing potentials `(r/a)ⁿ Wₙ Yₙ`, each represented
by a solid harmonic `P` with `P|_{S²} = Wₙ Yₙ`: the radial displacement, the
deformation potential and the horizontal displacement at the surface point `aξ`,
as functions of `ξ ∈ S²`. Linearity is in `P`; isotropy and spherical symmetry are
equivariance under all orthogonal maps; the horizontal displacement is tangent. -/
structure SphericalLinearResponse (n : ℕ) where
  radial : (Point3 → ℝ) → Point3 → ℝ
  potential : (Point3 → ℝ) → Point3 → ℝ
  horizontal : (Point3 → ℝ) → Point3 → Point3
  linear : ∀ (c : ℝ) (P₁ P₂ : Point3 → ℝ), IsSolidHarmonic n P₁ → IsSolidHarmonic n P₂ →
    ∀ ξ ∈ unitSphere,
      radial (fun x => c * P₁ x + P₂ x) ξ = c * radial P₁ ξ + radial P₂ ξ ∧
      potential (fun x => c * P₁ x + P₂ x) ξ = c * potential P₁ ξ + potential P₂ ξ ∧
      horizontal (fun x => c * P₁ x + P₂ x) ξ = c • horizontal P₁ ξ + horizontal P₂ ξ
  equivariant : ∀ (Q : Point3 →ₗ[ℝ] Point3) (P : Point3 → ℝ), IsOrthogonalMap Q →
    IsSolidHarmonic n P → ∀ ξ ∈ unitSphere,
      radial (fun x => P (Q x)) ξ = radial P (Q ξ) ∧
      potential (fun x => P (Q x)) ξ = potential P (Q ξ) ∧
      Q (horizontal (fun x => P (Q x)) ξ) = horizontal P (Q ξ)
  tangent : ∀ P : Point3 → ℝ, IsSolidHarmonic n P → ∀ ξ ∈ unitSphere,
    dot3 (horizontal P ξ) ξ = 0

/-- Kelvin's static problem for a homogeneous incompressible elastic sphere of
radius `a`, density `ρ`, rigidity `μ`, surface gravity `g = (4/3)πGρa`, forced by
`W(x) = P(x)/aⁿ`. Unknowns: displacement `u`, Eulerian pressure increment `pE`,
deformation potential `φᵢ` inside and `φₒ` outside. Equations: `∇·u = 0` and
`μΔu - ∇pE + ρ∇(W + φᵢ) = 0` in `|x| < a`; `φᵢ` harmonic in `|x| < a`, `φₒ` harmonic in
`|x| > a`, `φₒ = O(|x|⁻¹)`; on `|x| = a`: `φᵢ = φₒ`,
`∂_r φₒ - ∂_r φᵢ = -4πGρ u_r` (surface mass sheet `ρ u_r`), and zero Lagrangian
traction `(-(pE - ρ g u_r) I + μ(∇u + ∇uᵀ)) x/a = 0`, `u_r = u·x/a`. -/
def IsKelvinSphereSolution (G ρ μ a : ℝ) (n : ℕ) (P : Point3 → ℝ)
    (u : Point3 → Point3) (pE φi φo : Point3 → ℝ) : Prop :=
  let g := 4 / 3 * Real.pi * G * ρ * a
  let W : Point3 → ℝ := fun x => P x / a ^ n
  let ur : Point3 → ℝ := fun x => dot3 (u x) x / a
  let dr : (Point3 → ℝ) → Point3 → ℝ := fun f x => dot3 (grad3 f x) x / euclidNorm x
  ContDiff ℝ 2 u ∧ ContDiff ℝ 1 pE ∧ ContDiff ℝ 2 φi ∧
  ContDiffOn ℝ 2 φo {x | a / 2 < euclidNorm x} ∧
  IsHarmonicOn φi {x | euclidNorm x < a} ∧ IsHarmonicOn φo {x | a < euclidNorm x} ∧
  (∃ C R₀ : ℝ, ∀ x, R₀ ≤ euclidNorm x → |φo x| ≤ C / euclidNorm x) ∧
  (∀ x, euclidNorm x < a →
    ∑ i : Fin 3, pd i (fun y => u y i) x = 0 ∧
    ∀ i : Fin 3, μ * laplacian3 (fun y => u y i) x - pd i pE x +
      ρ * pd i (fun y => W y + φi y) x = 0) ∧
  ∀ x, euclidNorm x = a →
    φi x = φo x ∧ dr φo x - dr φi x = -4 * Real.pi * G * ρ * ur x ∧
    ∀ i : Fin 3, ∑ j : Fin 3,
      ((if i = j then -(pE x - ρ * g * ur x) else 0) +
        μ * (pd j (fun y => u y i) x + pd i (fun y => u y j) x)) * (x j / a) = 0

/-- Kelvin's degree-2 radial Love number `h₂ = (5/2)/(1 + μ̃)`,
`μ̃ = 19μ/(2ρga)`, `g = (4/3)πGρa`. -/
def kelvinH2 (G ρ μ a : ℝ) : ℝ :=
  (5 / 2) / (1 + 19 * μ / (2 * ρ * (4 / 3 * Real.pi * G * ρ * a) * a))

/-- Kelvin's degree-2 potential Love number `k₂ = (3/2)/(1 + μ̃)`. -/
def kelvinK2 (G ρ μ a : ℝ) : ℝ :=
  (3 / 2) / (1 + 19 * μ / (2 * ρ * (4 / 3 * Real.pi * G * ρ * a) * a))

/-- Laplace-domain Maxwell rigidity `μ(s) = μ s / (s + μ/ν)`. -/
def maxwellRigidity (μ ν s : ℝ) : ℝ := μ * s / (s + μ / ν)

/-- **Kelvin–Love tidal Love numbers and Wu–Peltier viscoelastic normal modes.**
1. For any spherically symmetric isotropic linear response to degree-`n` forcing
   (`n ≥ 2`) there are `hₙ, kₙ, lₙ`, independent of the order and the amplitude, with
   radial displacement `hₙ Wₙ Yₙ/g`, potential `kₙ Wₙ Yₙ` and horizontal displacement
   `lₙ Wₙ ∇₁Yₙ/g` at the surface.
2. Kelvin's homogeneous incompressible sphere (`μ > 0`): for degree-2 forcing the
   static problem has a solution with `u_r = h₂ W/g`, `φ = k₂ W` on `r = a`, and every
   solution agrees with these up to degree-one (rigid-translation) terms, where
   `h₂ = (5/2)/(1 + μ̃)`, `k₂ = (3/2)/(1 + μ̃) = (3/5) h₂`, with fluid limits
   `5/2`, `3/2` as `μ → 0⁺`.
3. Maxwell rheology: replacing `μ` by `μ(s) = μs/(s + μ/ν)` gives
   `k₂(s) = (3/2)(s + μ/ν)/((1 + μ̃)s + μ/ν) = k₂ᴱ + r₁/(s + s₁)` with one mode
   `s₁ = μ/(ν(1 + μ̃))`, `r₁ = (3/2)(μ̃/(1 + μ̃)) s₁`, time kernel
   `k₂ᴱ δ(t) + r₁ e^{-s₁t} H(t)` (Laplace transform of `r₁ e^{-s₁t}` is `r₁/(s + s₁)`),
   and fluid limit `k₂(0⁺) = k₂ᴱ + r₁/s₁ = 3/2`. For a finitely layered model whose
   `kₙ(s) = N(s)/∏ⱼ(s + sⱼ)` (`deg N ≤ J`, distinct `sⱼ > 0`):
   `kₙ(s) = kₙᴱ + ∑ rⱼ/(s + sⱼ)`, `kₙᴱ = lim_{s→∞} kₙ(s)`, `kₙ(0) = kₙᴱ + ∑ rⱼ/sⱼ`,
   and `∑ rⱼ/(s + sⱼ)` is the Laplace transform of `∑ rⱼ e^{-sⱼt}`.

Sources: W. Thomson, Phil. Trans. R. Soc. 153 (1863); A. E. H. Love, Proc. R. Soc.
A 82 (1909); A. E. H. Love, *Some Problems of Geodynamics* (1911); W. R. Peltier,
Rev. Geophys. Space Phys. 12 (1974); P. Wu and W. R. Peltier, Geophys. J. R.
Astron. Soc. 70 (1982); W. H. Munk and G. J. F. MacDonald, *The Rotation of the
Earth* (1960). -/
public theorem_wanted kelvin_love_tidal_and_wu_peltier_gia_numbers
    (G ρ μ ν a : ℝ) (hG : 0 < G) (hρ : 0 < ρ) (hμ : 0 < μ) (hν : 0 < ν) (ha : 0 < a) :
    let g := 4 / 3 * Real.pi * G * ρ * a
    let μt := 19 * μ / (2 * ρ * g * a)
    (∀ (n : ℕ) (gs : ℝ), 2 ≤ n → 0 < gs → ∀ resp : SphericalLinearResponse n,
      ∃ h k l : ℝ, ∀ P : Point3 → ℝ, IsSolidHarmonic n P → ∀ ξ ∈ unitSphere,
        resp.radial P ξ = h * P ξ / gs ∧ resp.potential P ξ = k * P ξ ∧
        resp.horizontal P ξ = (l / gs) • surfaceGrad P ξ) ∧
    (∀ P : Point3 → ℝ, IsSolidHarmonic 2 P →
      (∃ u pE φi φo, IsKelvinSphereSolution G ρ μ a 2 P u pE φi φo ∧
        ∀ x, euclidNorm x = a →
          dot3 (u x) x / a = kelvinH2 G ρ μ a * (P x / a ^ 2) / g ∧
          φo x = kelvinK2 G ρ μ a * (P x / a ^ 2)) ∧
      ∀ u pE φi φo, IsKelvinSphereSolution G ρ μ a 2 P u pE φi φo →
        ∃ b c : Point3, ∀ x, euclidNorm x = a →
          dot3 (u x) x / a = kelvinH2 G ρ μ a * (P x / a ^ 2) / g + dot3 b x ∧
          φo x = kelvinK2 G ρ μ a * (P x / a ^ 2) + dot3 c x) ∧
    kelvinH2 G ρ μ a = (5 / 2) / (1 + μt) ∧ kelvinK2 G ρ μ a = (3 / 2) / (1 + μt) ∧
    kelvinK2 G ρ μ a = 3 / 5 * kelvinH2 G ρ μ a ∧
    Tendsto (fun m => kelvinH2 G ρ m a) (nhdsWithin 0 (Ioi 0)) (nhds (5 / 2)) ∧
    Tendsto (fun m => kelvinK2 G ρ m a) (nhdsWithin 0 (Ioi 0)) (nhds (3 / 2)) ∧
    (let kE := (3 / 2) / (1 + μt)
     let s₁ := μ / (ν * (1 + μt))
     let r₁ := 3 / 2 * (μt / (1 + μt)) * s₁
     (∀ s : ℝ, 0 < s →
        kelvinK2 G ρ (maxwellRigidity μ ν s) a =
          3 / 2 * (s + μ / ν) / ((1 + μt) * s + μ / ν) ∧
        kelvinK2 G ρ (maxwellRigidity μ ν s) a = kE + r₁ / (s + s₁) ∧
        (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (r₁ * Real.exp (-s₁ * t))) =
          r₁ / (s + s₁)) ∧
     (∀ s : ℝ, (1 + μt) * s + μ / ν = 0 ↔ s = -s₁) ∧
     Tendsto (fun s => kelvinK2 G ρ (maxwellRigidity μ ν s) a)
       (nhdsWithin 0 (Ioi 0)) (nhds (3 / 2)) ∧
     kE + r₁ / s₁ = 3 / 2 ∧
     Tendsto (fun s => kelvinK2 G ρ (maxwellRigidity μ ν s) a) atTop (nhds kE)) ∧
    ∀ (J : ℕ) (sj : Fin J → ℝ) (cN : Fin (J + 1) → ℝ),
      Function.Injective sj → (∀ j, 0 < sj j) →
      let kfun : ℝ → ℝ := fun s =>
        (∑ i : Fin (J + 1), cN i * s ^ (i : ℕ)) / ∏ j : Fin J, (s + sj j)
      ∃ (kE : ℝ) (r : Fin J → ℝ),
        (∀ s : ℝ, (∀ j, s ≠ -sj j) → kfun s = kE + ∑ j : Fin J, r j / (s + sj j)) ∧
        Tendsto kfun atTop (nhds kE) ∧
        kfun 0 = kE + ∑ j : Fin J, r j / sj j ∧
        ∀ s : ℝ, 0 ≤ s →
          (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
              ∑ j : Fin J, r j * Real.exp (-sj j * t)) =
            ∑ j : Fin J, r j / (s + sj j)

/-- Torque-free Euler equations of a rigid body with principal moments
`(A, A, C)`: `Aω₀' + (C - A)ω₁ω₂ = 0`, `Aω₁' - (C - A)ω₀ω₂ = 0`, `Cω₂' = 0`. -/
def IsEulerFreeRotation (A C : ℝ) (ω : ℝ → Point3) : Prop :=
  ∀ t : ℝ, HasDerivAt (fun s => ω s 0) (-(C - A) / A * ω t 1 * ω t 2) t ∧
    HasDerivAt (fun s => ω s 1) ((C - A) / A * ω t 0 * ω t 2) t ∧
    HasDerivAt (fun s => ω s 2) 0 t

/-- Linearized Poincaré equations, mantle frame, for complex equatorial wobble
`m = (ω₀ + iω₁)/Ω` of the mantle and `m_f` of the fluid core relative to the mantle:
`A m' + A_f m_f' + iΩ((A - C) m + A_f m_f) = 0` (whole planet,
`dH/dt + ω × H = 0`) and `A_f(m' + m_f') + iΩ C_f m_f = 0` (core,
`dH_f/dt - ω_f × H_f = 0`, uniform-vorticity flow). -/
def IsPoincareCoreLinearized (A C Af Cf Ω : ℝ) (m mf : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, DifferentiableAt ℝ m t ∧ DifferentiableAt ℝ mf t ∧
    (A : ℂ) * deriv m t + (Af : ℂ) * deriv mf t +
        Complex.I * (Ω : ℂ) * (((A - C : ℝ) : ℂ) * m t + (Af : ℂ) * mf t) = 0 ∧
    (Af : ℂ) * (deriv m t + deriv mf t) + Complex.I * (Ω : ℂ) * (Cf : ℂ) * mf t = 0

/-- `lam` is a free normal-mode angular frequency of the Poincaré system: a
nonzero solution `(m, m_f)(t) = (α, β) e^{i lam t}`. -/
def IsPoincareModeFreq (A C Af Cf Ω lam : ℝ) : Prop :=
  ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧
    IsPoincareCoreLinearized A C Af Cf Ω
      (fun t => α * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))
      (fun t => β * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))

/-- Linearized Liouville equation of an elastic planet without fluid core:
`A m' + κ m' + iΩ((A - C) m + κ m) = 0`, where the wobble-induced inertia
increment is `c₁₃ + i c₂₃ = κ m`, `κ = k₂ a⁵ Ω² / (3G)`. -/
def IsElasticWobble (A C κ Ω : ℝ) (m : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, DifferentiableAt ℝ m t ∧
    ((A + κ : ℝ) : ℂ) * deriv m t +
      Complex.I * (Ω : ℂ) * (((A - C + κ : ℝ) : ℂ) * m t) = 0

/-- **Poincaré–Hough–Love core precession, Chandler wobble and FCN theorem.**
Frequencies are angular, in the planet frame, positive prograde.
1. Euler: a free rigid body with `A = B < C` spinning about its axis at `Ω`
   wobbles at `σ_E = ((C - A)/A) Ω`.
2. Poincaré–Hough: for a rigid mantle (moment `A_m`) with a fluid core
   (`A_f < C_f`), `A = A_m + A_f`, `e = (C - A)/A`, `e_f = (C_f - A_f)/A_f`, the
   linearized system has exactly two normal modes,
   `σ_CW = (A/A_m) e Ω` and `σ_FCN = -Ω(1 + (A/A_m) e_f)`, up to `O(e² + e_f²)`;
   in inertial space the FCN is retrograde at `-(A/A_m) e_f Ω`.
3. Love: an elastic planet without fluid core (Love number `k₂`, radius `a`) has
   Chandler frequency `σ_C = σ_E(1 - k₂/k_s)` to first order,
   `k_s = 3G(C - A)/(a⁵Ω²)`; the relative error is at most `e · k₂/k_s`.

Sources: S. S. Hough, Phil. Trans. R. Soc. A 186 (1895); H. Poincaré, Bull.
Astron. 27 (1910); A. E. H. Love, Proc. R. Soc. A 82 (1909); W. H. Munk and
G. J. F. MacDonald, *The Rotation of the Earth* (1960); K. Lambeck, *The Earth's
Variable Rotation* (1980); P. M. Mathews, T. A. Herring and B. A. Buffett,
J. Geophys. Res. 107 (2002). -/
public theorem_wanted poincare_hough_love_core_precession_chandler :
    (∀ (A C Ω : ℝ) (ω : ℝ → Point3), 0 < A → A < C → IsEulerFreeRotation A C ω →
      ω 0 2 = Ω →
      let σE := (C - A) / A * Ω
      ∀ t : ℝ, ω t 2 = Ω ∧
        ω t 0 = ω 0 0 * Real.cos (σE * t) - ω 0 1 * Real.sin (σE * t) ∧
        ω t 1 = ω 0 0 * Real.sin (σE * t) + ω 0 1 * Real.cos (σE * t)) ∧
    (∀ (Am Af Ω : ℝ), 0 < Am → 0 < Af → Ω ≠ 0 →
      ∃ K δ : ℝ, 0 < δ ∧ ∀ C Cf : ℝ,
        let A := Am + Af
        let e := (C - A) / A
        let ef := (Cf - Af) / Af
        0 < e → e < δ → 0 < ef → ef < δ →
        ∃ l₁ l₂ : ℝ, l₁ ≠ l₂ ∧
          (∀ lam : ℝ, IsPoincareModeFreq A C Af Cf Ω lam ↔ lam = l₁ ∨ lam = l₂) ∧
          |l₁ - A / Am * e * Ω| ≤ K * |Ω| * (e ^ 2 + ef ^ 2) ∧
          |l₂ + Ω * (1 + A / Am * ef)| ≤ K * |Ω| * (e ^ 2 + ef ^ 2) ∧
          |(l₂ + Ω) + A / Am * ef * Ω| ≤ K * |Ω| * (e ^ 2 + ef ^ 2)) ∧
    ∀ (A C G k₂ a Ω : ℝ), 0 < A → A < C → 0 < G → 0 < a → Ω ≠ 0 →
      let σE := (C - A) / A * Ω
      let ks := 3 * G * (C - A) / (a ^ 5 * Ω ^ 2)
      let κ := k₂ * a ^ 5 * Ω ^ 2 / (3 * G)
      0 ≤ k₂ → k₂ ≤ ks →
      ∃ σC : ℝ,
        (∀ lam : ℝ, (∃ α : ℂ, α ≠ 0 ∧ IsElasticWobble A C κ Ω
            (fun t => α * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))) ↔ lam = σC) ∧
        |σC - σE * (1 - k₂ / ks)| ≤ |σE| * ((C - A) / A) * (k₂ / ks)

end

end WantedExt.EarthScience.PlanetaryTidesNutationCorePrecessionWanted
