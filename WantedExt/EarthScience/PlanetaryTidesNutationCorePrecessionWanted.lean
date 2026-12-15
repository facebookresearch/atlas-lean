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

/-- **Points of space.** Points $x = (x_0, x_1, x_2)$ of three-dimensional space. -/
abbrev Point3 : Type := Fin 3 → ℝ

/-- **Euclidean norm.** The norm $|x| = \sqrt{x_0^2 + x_1^2 + x_2^2}$. -/
def euclidNorm (x : Point3) : ℝ := Real.sqrt (∑ i : Fin 3, x i ^ 2)

/-- **Dot product.** $x \cdot y = \sum_i x_i y_i$. -/
def dot3 (x y : Point3) : ℝ := ∑ i : Fin 3, x i * y i

/-- **Unit sphere.** $S^2 = \{\xi : |\xi| = 1\}$. -/
def unitSphere : Set Point3 := {ξ | euclidNorm ξ = 1}

/-- **Partial derivative.** $\partial_i f(x) = \frac{d}{dt} f(x + t e_i)$ at $t = 0$. -/
def pd (i : Fin 3) (f : Point3 → ℝ) (x : Point3) : ℝ :=
  deriv (fun t : ℝ => f (x + t • Pi.single i (1 : ℝ))) 0

/-- **Gradient.** The gradient vector $\nabla f(x)$. -/
def grad3 (f : Point3 → ℝ) (x : Point3) : Point3 := fun i => pd i f x

/-- **Laplacian.** $\Delta f = \sum_i \partial_i \partial_i f$. -/
def laplacian3 (f : Point3 → ℝ) (x : Point3) : ℝ := ∑ i : Fin 3, pd i (pd i f) x

/-- **Harmonic function.** $f$ is harmonic on $U$: it is $C^2$ near every point of $U$ with
$\Delta f = 0$ there. -/
def IsHarmonicOn (f : Point3 → ℝ) (U : Set Point3) : Prop :=
  ∀ x ∈ U, ContDiffAt ℝ 2 f x ∧ laplacian3 f x = 0

/-- **Solid harmonic.** $P$ is a solid harmonic of degree $n$: $C^2$, harmonic on all of space and
positively homogeneous of degree $n$ (a harmonic homogeneous polynomial). -/
def IsSolidHarmonic (n : ℕ) (P : Point3 → ℝ) : Prop :=
  ContDiff ℝ 2 P ∧ (∀ x, laplacian3 P x = 0) ∧ ∀ (t : ℝ) (x : Point3), 0 < t →
    P (t • x) = t ^ n * P x

/-- **Surface gradient.** The surface gradient on the unit sphere,
$\nabla_1 P(\xi) = \nabla P(\xi) - (\xi \cdot \nabla P(\xi)) \xi$. -/
def surfaceGrad (P : Point3 → ℝ) (ξ : Point3) : Point3 :=
  grad3 P ξ - dot3 ξ (grad3 P ξ) • ξ

/-- **Orthogonal maps.** Orthogonal linear maps $Q$ (with $|Qx| = |x|$), reflections included. -/
def IsOrthogonalMap (Q : Point3 →ₗ[ℝ] Point3) : Prop := ∀ x, euclidNorm (Q x) = euclidNorm x

/-- **Spherical linear response.** Static surface response of a spherically symmetric, isotropic,
linear planet of surface gravity $g$ to degree-$n$ forcing potentials $(r/a)^n W_n Y_n$, each
represented by a solid harmonic $P$ with $P|_{S^2} = W_n Y_n$: the radial displacement, the
deformation potential and the horizontal displacement at the surface point $a\xi$, as functions
of $\xi \in S^2$. Linearity is in $P$; isotropy and spherical symmetry are equivariance under
all orthogonal maps; the horizontal displacement is tangent. -/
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

/-- **Kelvin's static sphere problem.** Kelvin's static problem for a homogeneous incompressible
elastic sphere of radius $a$, density $\rho$, rigidity $\mu$, surface gravity
$g = \frac{4}{3}\pi G\rho a$, forced by $W(x) = P(x)/a^n$. Unknowns: displacement $u$, Eulerian
pressure increment $p_E$, deformation potential $\varphi_i$ inside and $\varphi_o$ outside.
Equations: $\nabla \cdot u = 0$ and $\mu \Delta u - \nabla p_E + \rho \nabla(W + \varphi_i) = 0$
in $|x| < a$; $\varphi_i$ harmonic in $|x| < a$, $\varphi_o$ harmonic in $|x| > a$,
$\varphi_o = O(|x|^{-1})$; on $|x| = a$: $\varphi_i = \varphi_o$,
$\partial_r \varphi_o - \partial_r \varphi_i = -4\pi G\rho u_r$ (surface mass sheet $\rho u_r$),
and zero Lagrangian traction $(-(p_E - \rho g u_r) I + \mu(\nabla u + \nabla u^T)) x/a = 0$,
where $u_r = u \cdot x/a$. -/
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

/-- **Kelvin's radial Love number.** The degree-2 radial Love number $h_2 = (5/2)/(1 + \tilde\mu)$,
where $\tilde\mu = 19\mu/(2\rho g a)$ and $g = \frac{4}{3}\pi G\rho a$. -/
def kelvinH2 (G ρ μ a : ℝ) : ℝ :=
  (5 / 2) / (1 + 19 * μ / (2 * ρ * (4 / 3 * Real.pi * G * ρ * a) * a))

/-- **Kelvin's potential Love number.** The degree-2 potential Love number
$k_2 = (3/2)/(1 + \tilde\mu)$. -/
def kelvinK2 (G ρ μ a : ℝ) : ℝ :=
  (3 / 2) / (1 + 19 * μ / (2 * ρ * (4 / 3 * Real.pi * G * ρ * a) * a))

/-- **Maxwell rigidity.** The Laplace-domain Maxwell rigidity $\mu(s) = \mu s / (s + \mu/\nu)$. -/
def maxwellRigidity (μ ν s : ℝ) : ℝ := μ * s / (s + μ / ν)

/-- **Kelvin–Love tidal Love numbers and Wu–Peltier viscoelastic normal modes.**
1. For any spherically symmetric isotropic linear response to degree-$n$ forcing ($n \ge 2$)
   there are $h_n, k_n, l_n$, independent of the order and the amplitude, with radial
   displacement $h_n W_n Y_n/g$, potential $k_n W_n Y_n$ and horizontal displacement
   $l_n W_n \nabla_1 Y_n/g$ at the surface.
2. Kelvin's homogeneous incompressible sphere ($\mu > 0$): for degree-2 forcing the static
   problem has a solution with $u_r = h_2 W/g$, $\varphi = k_2 W$ on $r = a$, and every solution
   agrees with these up to degree-one (rigid-translation) terms, where
   $h_2 = (5/2)/(1 + \tilde\mu)$, $k_2 = (3/2)/(1 + \tilde\mu) = (3/5) h_2$, with fluid limits
   $5/2$, $3/2$ as $\mu \to 0^+$.
3. Maxwell rheology: replacing $\mu$ by $\mu(s) = \mu s/(s + \mu/\nu)$ gives
   $k_2(s) = (3/2)(s + \mu/\nu)/((1 + \tilde\mu)s + \mu/\nu) = k_2^E + r_1/(s + s_1)$ with one
   mode $s_1 = \mu/(\nu(1 + \tilde\mu))$, $r_1 = (3/2)(\tilde\mu/(1 + \tilde\mu)) s_1$, time
   kernel $k_2^E \delta(t) + r_1 e^{-s_1 t} H(t)$ (the Laplace transform of $r_1 e^{-s_1 t}$ is
   $r_1/(s + s_1)$), and fluid limit $k_2(0^+) = k_2^E + r_1/s_1 = 3/2$. For a finitely layered
   model whose $k_n(s) = N(s)/\prod_j (s + s_j)$ ($\deg N \le J$, distinct $s_j > 0$):
   $k_n(s) = k_n^E + \sum_j r_j/(s + s_j)$, $k_n^E = \lim_{s \to \infty} k_n(s)$,
   $k_n(0) = k_n^E + \sum_j r_j/s_j$, and $\sum_j r_j/(s + s_j)$ is the Laplace transform of
   $\sum_j r_j e^{-s_j t}$.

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

/-- **Torque-free Euler equations.** Torque-free Euler equations of a rigid body with principal
moments $(A, A, C)$: $A\omega_0' + (C - A)\omega_1\omega_2 = 0$,
$A\omega_1' - (C - A)\omega_0\omega_2 = 0$, $C\omega_2' = 0$. -/
def IsEulerFreeRotation (A C : ℝ) (ω : ℝ → Point3) : Prop :=
  ∀ t : ℝ, HasDerivAt (fun s => ω s 0) (-(C - A) / A * ω t 1 * ω t 2) t ∧
    HasDerivAt (fun s => ω s 1) ((C - A) / A * ω t 0 * ω t 2) t ∧
    HasDerivAt (fun s => ω s 2) 0 t

/-- **Linearized Poincaré equations.** Linearized Poincaré equations in the mantle frame, for the
complex equatorial wobble $m = (\omega_0 + i\omega_1)/\Omega$ of the mantle and $m_f$ of the
fluid core relative to the mantle: $A m' + A_f m_f' + i\Omega((A - C) m + A_f m_f) = 0$ (whole
planet, $dH/dt + \omega \times H = 0$) and $A_f(m' + m_f') + i\Omega C_f m_f = 0$ (core,
$dH_f/dt - \omega_f \times H_f = 0$, uniform-vorticity flow). -/
def IsPoincareCoreLinearized (A C Af Cf Ω : ℝ) (m mf : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, DifferentiableAt ℝ m t ∧ DifferentiableAt ℝ mf t ∧
    (A : ℂ) * deriv m t + (Af : ℂ) * deriv mf t +
        Complex.I * (Ω : ℂ) * (((A - C : ℝ) : ℂ) * m t + (Af : ℂ) * mf t) = 0 ∧
    (Af : ℂ) * (deriv m t + deriv mf t) + Complex.I * (Ω : ℂ) * (Cf : ℂ) * mf t = 0

/-- **Poincaré normal-mode frequency.** $\lambda$ is a free normal-mode angular frequency of the
Poincaré system: there is a nonzero solution $(m, m_f)(t) = (\alpha, \beta) e^{i\lambda t}$. -/
def IsPoincareModeFreq (A C Af Cf Ω lam : ℝ) : Prop :=
  ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧
    IsPoincareCoreLinearized A C Af Cf Ω
      (fun t => α * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))
      (fun t => β * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))

/-- **Elastic wobble equation.** Linearized Liouville equation of an elastic planet without fluid
core: $A m' + \kappa m' + i\Omega((A - C) m + \kappa m) = 0$, where the wobble-induced inertia
increment is $c_{13} + i c_{23} = \kappa m$ and $\kappa = k_2 a^5 \Omega^2 / (3G)$. -/
def IsElasticWobble (A C κ Ω : ℝ) (m : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, DifferentiableAt ℝ m t ∧
    ((A + κ : ℝ) : ℂ) * deriv m t +
      Complex.I * (Ω : ℂ) * (((A - C + κ : ℝ) : ℂ) * m t) = 0

/-- **Poincaré–Hough–Love core precession, Chandler wobble and FCN theorem.**
Frequencies are angular, in the planet frame, positive prograde.
1. Euler: a free rigid body with $A = B < C$ spinning about its axis at $\Omega$ wobbles at
   $\sigma_E = ((C - A)/A) \Omega$.
2. Poincaré–Hough: for a rigid mantle (moment $A_m$) with a fluid core ($A_f < C_f$),
   $A = A_m + A_f$, $e = (C - A)/A$, $e_f = (C_f - A_f)/A_f$, the linearized system has exactly
   two normal modes, $\sigma_{\mathrm{CW}} = (A/A_m) e \Omega$ and
   $\sigma_{\mathrm{FCN}} = -\Omega(1 + (A/A_m) e_f)$, up to $O(e^2 + e_f^2)$; in inertial space
   the FCN is retrograde at $-(A/A_m) e_f \Omega$.
3. Love: an elastic planet without fluid core (Love number $k_2$, radius $a$) has Chandler
   frequency $\sigma_C = \sigma_E(1 - k_2/k_s)$ to first order, $k_s = 3G(C - A)/(a^5\Omega^2)$;
   the relative error is at most $e \cdot k_2/k_s$.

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
