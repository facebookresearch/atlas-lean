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

/-!
# Global tides and geophysical wave theory

Formal target statements for six results of wave theory in rotating, stratified planetary
fluids:

1. the Rossby–Haurwitz exact spherical waves of the barotropic vorticity equation;
2. Laplace's tidal equations, the Hough reduction and the Hough spectrum;
3. the Matsuno–Gill steady tropical response to symmetric heating;
4. Taylor's Kelvin-wave reflection and amphidromic points in a rotating channel;
5. Booker–Bretherton critical-level attenuation of internal gravity waves;
6. Bretherton–Garrett conservation of wave action in moving media.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.GlobalTidesGeophysicalWavesWanted

noncomputable section

/-! ## Rossby–Haurwitz waves -/

/-- **Iterated derivative.**
The $n$-th derivative $f^{(n)}$, defined by $f^{(0)} = f$ and $f^{(n+1)} = (f^{(n)})'$. -/
def iterDeriv : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | n + 1, f => deriv (iterDeriv n f)

/-- **Legendre polynomial.**
The Legendre polynomial given by Rodrigues' formula
$P_n(\mu) = \frac{1}{2^n n!} \frac{d^n}{d\mu^n} (\mu^2 - 1)^n$. -/
def legendreP (n : ℕ) (μ : ℝ) : ℝ :=
  (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))) * iterDeriv n (fun s : ℝ => (s ^ 2 - 1) ^ n) μ

/-- **Associated Legendre function.**
The associated Legendre function $P_n^m(\mu) = (1 - \mu^2)^{m/2} \frac{d^m}{d\mu^m} P_n(\mu)$
(without the Condon–Shortley sign). -/
def assocLegendre (n m : ℕ) (μ : ℝ) : ℝ :=
  Real.sqrt (1 - μ ^ 2) ^ m * iterDeriv m (legendreP n) μ

/-- **Real spherical harmonic.**
A real spherical harmonic of degree $n$ in longitude $\lambda$ and $\mu = \sin\phi$:
$Y(\lambda, \mu) = \sum_{m=0}^{n} (A_m \cos(m \lambda) + B_m \sin(m \lambda)) P_n^m(\mu)$. -/
def realSphericalHarmonic (n : ℕ) (A B : ℕ → ℝ) (lam μ : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1),
    (A m * Real.cos ((m : ℝ) * lam) + B m * Real.sin ((m : ℝ) * lam)) * assocLegendre n m μ

/-- **Spherical Laplacian.**
The Laplace–Beltrami operator of the sphere of radius $a$ in coordinates $(\lambda, \mu)$:
$\Delta f = a^{-2} (\partial_\mu ((1 - \mu^2) \partial_\mu f) +
(1 - \mu^2)^{-1} \partial_\lambda^2 f)$. -/
def sphLaplacian (a : ℝ) (f : ℝ → ℝ → ℝ) (lam μ : ℝ) : ℝ :=
  (1 / a ^ 2) * (deriv (fun s => (1 - s ^ 2) * deriv (fun r => f lam r) s) μ +
    deriv (fun l => deriv (fun l' => f l' μ) l) lam / (1 - μ ^ 2))

/-- **Spherical Jacobian.**
The Jacobian
$J(A, B) = a^{-2} (\partial_\lambda A \, \partial_\mu B - \partial_\mu A \, \partial_\lambda B)$
on the sphere of radius $a$. -/
def sphJacobian (a : ℝ) (A B : ℝ → ℝ → ℝ) (lam μ : ℝ) : ℝ :=
  (1 / a ^ 2) * (deriv (fun l => A l μ) lam * deriv (fun r => B lam r) μ -
    deriv (fun r => A lam r) μ * deriv (fun l => B l μ) lam)

/-- **Barotropic vorticity residual.**
The residual $\partial_t \Delta \psi + J(\psi, \Delta \psi + 2 \Omega \mu)$ of the barotropic
vorticity equation for a stream function $\psi(t, \lambda, \mu)$. -/
def barotropicVorticityResidual (a Ω : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (t lam μ : ℝ) : ℝ :=
  deriv (fun s => sphLaplacian a (ψ s) lam μ) t +
    sphJacobian a (ψ t) (fun l r => sphLaplacian a (ψ t) l r + 2 * Ω * r) lam μ

/-- **Rossby–Haurwitz spherical wave theorem.**
For a sphere of radius $a > 0$ rotating at $\Omega > 0$, an integer $n \ge 1$, a real
$\omega_0$, and a real spherical harmonic $Y$ of degree $n$ of arbitrary amplitude:
1. $\Delta Y = -n(n+1) a^{-2} Y$ and $J(Y, \Delta Y) = 0$ on $-1 < \mu < 1$;
2. $\psi = -a^2 \omega_0 \mu + Y(\lambda - \nu t, \mu)$ with
   $\nu = (n(n+1) \omega_0 - 2(\Omega + \omega_0)) / (n(n+1))$ solves the barotropic vorticity
   equation for all $t$;
3. for $\omega_0 = 0$ and $1 \le m \le n$, $P_n^m(\mu) \cos(m \lambda - \omega t)$ with
   $\omega = -2 \Omega m / (n(n+1))$ is an exact solution (westward phase speed
   $2 \Omega / (n(n+1))$, independent of amplitude).

Sources: B. Haurwitz, *The motion of atmospheric disturbances on the spherical earth*, Journal
of Marine Research 3 (1940); C.-G. Rossby et al., Journal of Marine Research 2 (1939);
G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge (2017). -/
public theorem_wanted rossby_haurwitz_spherical_waves
    (a Ω ω₀ : ℝ) (ha : 0 < a) (hΩ : 0 < Ω) (n : ℕ) (hn : 1 ≤ n) (A B : ℕ → ℝ) :
    let Y := realSphericalHarmonic n A B
    let N : ℝ := (n : ℝ) * ((n : ℝ) + 1)
    let ν : ℝ := (N * ω₀ - 2 * (Ω + ω₀)) / N
    (∀ lam μ : ℝ, μ ∈ Ioo (-1 : ℝ) 1 → sphLaplacian a Y lam μ = -N / a ^ 2 * Y lam μ) ∧
    (∀ lam μ : ℝ, μ ∈ Ioo (-1 : ℝ) 1 → sphJacobian a Y (sphLaplacian a Y) lam μ = 0) ∧
    (∀ t lam μ : ℝ, μ ∈ Ioo (-1 : ℝ) 1 →
      barotropicVorticityResidual a Ω
        (fun s l r => -a ^ 2 * ω₀ * r + Y (l - ν * s) r) t lam μ = 0) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ t lam μ : ℝ, μ ∈ Ioo (-1 : ℝ) 1 →
      barotropicVorticityResidual a Ω
        (fun s l r => assocLegendre n m r *
          Real.cos ((m : ℝ) * l - (-(2 * Ω * (m : ℝ)) / N) * s)) t lam μ = 0)

/-! ## Laplace tidal equations and the Hough spectrum -/

/-- **Lamb's parameter.**
Lamb's parameter $\varepsilon = 4 \Omega^2 a^2 / (g H)$. -/
def lambParameter (a Ω g H : ℝ) : ℝ := 4 * Ω ^ 2 * a ^ 2 / (g * H)

/-- **Tidal normal mode.**
A normal mode of Laplace's tidal equations with zonal wavenumber $s$ and frequency
$\sigma \neq 0$: complex latitude amplitudes $U, V, Z$ of
$(u, v, \eta) = \operatorname{Re}((U, V, Z)(\phi) e^{i(s \lambda - \sigma t)})$, of class $C^1$
on $-\pi/2 < \phi < \pi/2$, bounded there (regularity at the poles), with $Z \not\equiv 0$,
satisfying $-i \sigma U - 2 \Omega \sin\phi \, V = -\frac{g}{a \cos\phi} i s Z$,
$-i \sigma V + 2 \Omega \sin\phi \, U = -\frac{g}{a} Z'$, and
$-i \sigma Z + \frac{H}{a \cos\phi} (i s U + (V \cos\phi)') = 0$. -/
def IsTidalNormalMode (a Ω g H : ℝ) (s : ℤ) (σ : ℝ) (U V Z : ℝ → ℂ) : Prop :=
  σ ≠ 0 ∧
  ContDiffOn ℝ 1 U (Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
  ContDiffOn ℝ 1 V (Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
  ContDiffOn ℝ 1 Z (Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
  (∃ M : ℝ, ∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
    ‖U φ‖ ≤ M ∧ ‖V φ‖ ≤ M ∧ ‖Z φ‖ ≤ M) ∧
  (∃ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), Z φ ≠ 0) ∧
  ∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
    -Complex.I * (σ : ℂ) * U φ - ((2 * Ω * Real.sin φ : ℝ) : ℂ) * V φ =
        -((g / (a * Real.cos φ) : ℝ) : ℂ) * (Complex.I * (s : ℂ)) * Z φ ∧
    -Complex.I * (σ : ℂ) * V φ + ((2 * Ω * Real.sin φ : ℝ) : ℂ) * U φ =
        -((g / a : ℝ) : ℂ) * deriv Z φ ∧
    -Complex.I * (σ : ℂ) * Z φ + ((H / (a * Real.cos φ) : ℝ) : ℂ) *
        (Complex.I * (s : ℂ) * U φ + deriv (fun p => V p * ((Real.cos p : ℝ) : ℂ)) φ) = 0

/-- **Laplace tidal residual.**
The residual of Laplace's tidal equation for $Z(\mu)$ with $\nu = \sigma / (2 \Omega)$:
$\frac{d}{d\mu} \left(\frac{1 - \mu^2}{\nu^2 - \mu^2} Z'\right) - \frac{1}{\nu^2 - \mu^2}
\left(-\frac{s}{\nu} \frac{\nu^2 + \mu^2}{\nu^2 - \mu^2} + \frac{s^2}{1 - \mu^2}\right) Z +
\varepsilon Z$. -/
def laplaceTidalResidual (s : ℤ) (ν ε : ℝ) (Z : ℝ → ℂ) (μ : ℝ) : ℂ :=
  deriv (fun x => (((1 - x ^ 2) / (ν ^ 2 - x ^ 2) : ℝ) : ℂ) * deriv Z x) μ -
    (((1 / (ν ^ 2 - μ ^ 2)) * (-((s : ℝ) / ν) * (ν ^ 2 + μ ^ 2) / (ν ^ 2 - μ ^ 2) +
      (s : ℝ) ^ 2 / (1 - μ ^ 2)) : ℝ) : ℂ) * Z μ + (ε : ℂ) * Z μ

/-- **Hough eigenvalue set.**
The set of $\nu = \sigma / (2 \Omega)$ such that a tidal normal mode of frequency $\sigma$
exists. -/
def tidalSpectrum (a Ω g H : ℝ) (s : ℤ) : Set ℝ :=
  {ν | ∃ U V Z : ℝ → ℂ, IsTidalNormalMode a Ω g H s (2 * Ω * ν) U V Z}

/-- **Even part.**
The even part $(f(\phi) + f(-\phi)) / 2$ of a latitude profile $f$. -/
def evenPart (f : ℝ → ℂ) (φ : ℝ) : ℂ := (f φ + f (-φ)) / 2

/-- **Odd part.**
The odd part $(f(\phi) - f(-\phi)) / 2$ of a latitude profile $f$. -/
def oddPart (f : ℝ → ℂ) (φ : ℝ) : ℂ := (f φ - f (-φ)) / 2

/-- **Matsuno equatorial roots.**
For a scaled wavenumber $\hat k > 0$: the roots $\hat\omega \neq 0$ of
$\hat\omega^2 - \hat k^2 - \hat k / \hat\omega = 2n + 1$ ($n \in \mathbb{N}$) other than the
spurious $n = 0$ root $\hat\omega = -\hat k$, together with the Kelvin root
$\hat\omega = \hat k$. -/
def matsunoRoots (kh : ℝ) : Set ℝ :=
  {w | (w ≠ 0 ∧ ∃ n : ℕ, w ^ 2 - kh ^ 2 - kh / w = 2 * (n : ℝ) + 1 ∧ ¬ (n = 0 ∧ w = -kh)) ∨
    w = kh}

/-- **Laplace tidal equations and the Hough spectrum.**
For $a, g, H, \Omega > 0$ and zonal wavenumber $s$:
(i) every normal mode reduces to Laplace's tidal equation for $Z(\arcsin \mu)$ off
$\mu^2 = \nu^2$; conversely a bounded nontrivial $C^1$ solution $Z$ with smooth $U, V$
satisfying the momentum equations is a normal mode; even and odd parts of a mode are modes
(Hough functions are even or odd). (ii) As $\Omega \to 0^+$ ($\varepsilon \to 0$), for
$n \ge |s|$ there are gravity branches
$\sigma = \pm \sqrt{g H n(n+1)} / a - \Omega s / (n(n+1)) + o(\Omega)$ and, for $s \neq 0$,
rotational branches with $\nu \to -s / (n(n+1))$, with Hough functions tending to
$P_n^{|s|}$. (iii) For $s \ge 1$ and $\varepsilon > 0$ the spectrum is unbounded above
(eastward gravity) and below (westward gravity), has negative (planetary) eigenvalues
accumulating at $0$ and no positive ones near $0$; there are a continuous positive Kelvin
branch with $\nu \sqrt{\varepsilon} / s \to 1$ and a continuous negative Yanai branch with
$\nu \varepsilon^{1/4} \to -1$ as $\varepsilon \to \infty$. (iv) Along
$\varepsilon = (s / \hat k)^4$, $s \to \infty$, the scaled frequencies $\nu \varepsilon^{1/4}$
converge exactly to the Matsuno roots, with rescaled Hough functions of
$y = \varepsilon^{1/4} \mu$ converging to Hermite-type modes $p(y) e^{-y^2/2}$,
$\deg p \le n + 1$.

Sources: P.-S. Laplace, *Recherches sur plusieurs points du système du monde* (1775–1776);
S. S. Hough, Phil. Trans. R. Soc. A 189 (1897), 191 (1898); M. S. Longuet-Higgins, Phil. Trans.
R. Soc. A 262 (1968); T. Matsuno, J. Meteor. Soc. Japan 44 (1966); S. Chapman and
R. S. Lindzen, *Atmospheric Tides* (1970). -/
public theorem_wanted laplace_tidal_equations_hough_spectrum
    (a g H : ℝ) (ha : 0 < a) (hg : 0 < g) (hH : 0 < H) :
    -- (i) reduction and parity
    (∀ (Ω : ℝ) (s : ℤ) (σ : ℝ) (U V Z : ℝ → ℂ), 0 < Ω →
      IsTidalNormalMode a Ω g H s σ U V Z →
        (∀ μ ∈ Ioo (-1 : ℝ) 1, μ ^ 2 ≠ (σ / (2 * Ω)) ^ 2 →
          laplaceTidalResidual s (σ / (2 * Ω)) (lambParameter a Ω g H)
            (fun x => Z (Real.arcsin x)) μ = 0) ∧
        ((∃ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), evenPart Z φ ≠ 0) →
          IsTidalNormalMode a Ω g H s σ (evenPart U) (oddPart V) (evenPart Z)) ∧
        ((∃ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), oddPart Z φ ≠ 0) →
          IsTidalNormalMode a Ω g H s σ (oddPart U) (evenPart V) (oddPart Z))) ∧
    (∀ (Ω : ℝ) (s : ℤ) (σ : ℝ) (Zμ : ℝ → ℂ) (U V : ℝ → ℂ), 0 < Ω → σ ≠ 0 →
      ContDiffOn ℝ 2 Zμ (Ioo (-1) 1) →
      (∃ M : ℝ, ∀ μ ∈ Ioo (-1 : ℝ) 1, ‖Zμ μ‖ ≤ M) →
      (∃ μ ∈ Ioo (-1 : ℝ) 1, Zμ μ ≠ 0) →
      (∀ μ ∈ Ioo (-1 : ℝ) 1, μ ^ 2 ≠ (σ / (2 * Ω)) ^ 2 →
        laplaceTidalResidual s (σ / (2 * Ω)) (lambParameter a Ω g H) Zμ μ = 0) →
      ContDiffOn ℝ 1 U (Ioo (-(Real.pi / 2)) (Real.pi / 2)) →
      ContDiffOn ℝ 1 V (Ioo (-(Real.pi / 2)) (Real.pi / 2)) →
      (∃ M : ℝ, ∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ‖U φ‖ ≤ M ∧ ‖V φ‖ ≤ M) →
      (∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
        -Complex.I * (σ : ℂ) * U φ - ((2 * Ω * Real.sin φ : ℝ) : ℂ) * V φ =
          -((g / (a * Real.cos φ) : ℝ) : ℂ) * (Complex.I * (s : ℂ)) * Zμ (Real.sin φ) ∧
        -Complex.I * (σ : ℂ) * V φ + ((2 * Ω * Real.sin φ : ℝ) : ℂ) * U φ =
          -((g / a : ℝ) : ℂ) * deriv (fun p => Zμ (Real.sin p)) φ) →
      IsTidalNormalMode a Ω g H s σ U V (fun φ => Zμ (Real.sin φ))) ∧
    -- (ii) weak-rotation limit
    (∀ (s : ℤ) (n : ℕ), (s.natAbs : ℕ) ≤ n → 1 ≤ n →
      let N : ℝ := (n : ℝ) * ((n : ℝ) + 1)
      (∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        ∃ Ω₀ > 0, ∃ σ : ℝ → ℝ, ∃ Zf : ℝ → ℝ → ℂ, ∃ Uf Vf : ℝ → ℝ → ℂ,
          (∀ Ω ∈ Ioo 0 Ω₀,
            IsTidalNormalMode a Ω g H s (σ Ω) (Uf Ω) (Vf Ω) (fun φ => Zf Ω (Real.sin φ))) ∧
          Asymptotics.IsLittleO (nhdsWithin 0 (Ioi 0))
            (fun Ω => σ Ω - (sgn * Real.sqrt (g * H * N) / a - Ω * (s : ℝ) / N)) (fun Ω => Ω) ∧
          ∀ μ ∈ Ioo (-1 : ℝ) 1, Tendsto (fun Ω => Zf Ω μ) (nhdsWithin 0 (Ioi 0))
            (nhds ((assocLegendre n s.natAbs μ : ℝ) : ℂ))) ∧
      (s ≠ 0 →
        ∃ Ω₀ > 0, ∃ ν : ℝ → ℝ, ∃ Zf : ℝ → ℝ → ℂ, ∃ Uf Vf : ℝ → ℝ → ℂ,
          (∀ Ω ∈ Ioo 0 Ω₀,
            IsTidalNormalMode a Ω g H s (2 * Ω * ν Ω) (Uf Ω) (Vf Ω)
              (fun φ => Zf Ω (Real.sin φ))) ∧
          Tendsto ν (nhdsWithin 0 (Ioi 0)) (nhds (-(s : ℝ) / N)) ∧
          ∀ μ ∈ Ioo (-1 : ℝ) 1, Tendsto (fun Ω => Zf Ω μ) (nhdsWithin 0 (Ioi 0))
            (nhds ((assocLegendre n s.natAbs μ : ℝ) : ℂ)))) ∧
    -- (iii) spectral classification
    (∀ (s : ℕ), 1 ≤ s →
      (∀ Ω > 0,
        (∀ R : ℝ, ∃ ν ∈ tidalSpectrum a Ω g H s, R < ν) ∧
        (∀ R : ℝ, ∃ ν ∈ tidalSpectrum a Ω g H s, ν < R) ∧
        (∀ δ > 0, ∃ ν ∈ tidalSpectrum a Ω g H s, -δ < ν ∧ ν < 0) ∧
        (∃ δ > 0, ∀ ν ∈ tidalSpectrum a Ω g H s, 0 < ν → δ ≤ ν) ∧
        (∀ c : ℝ, c ≠ 0 → ∃ δ > 0, ∀ ν ∈ tidalSpectrum a Ω g H s,
          |ν - c| < δ → ν = c)) ∧
      (∃ νK : ℝ → ℝ, ContinuousOn νK (Ioi 0) ∧
        (∀ Ω > 0, 0 < νK Ω ∧ νK Ω ∈ tidalSpectrum a Ω g H s) ∧
        Tendsto (fun Ω => νK Ω * Real.sqrt (lambParameter a Ω g H) / (s : ℝ)) atTop
          (nhds 1)) ∧
      (∃ νY : ℝ → ℝ, ContinuousOn νY (Ioi 0) ∧
        (∀ Ω > 0, νY Ω < 0 ∧ νY Ω ∈ tidalSpectrum a Ω g H s) ∧
        Tendsto (fun Ω => νY Ω * lambParameter a Ω g H ^ ((1 : ℝ) / 4)) atTop
          (nhds (-1)))) ∧
    -- (iv) equatorial trapping
    (∀ kh : ℝ, 0 < kh →
      let Ωs : ℕ → ℝ := fun s => ((s : ℝ) / kh) ^ 2 * Real.sqrt (g * H) / (2 * a)
      (∀ w ∈ matsunoRoots kh, ∃ n : ℕ, ∃ s₀ : ℕ, ∃ ν : ℕ → ℝ, ∃ U V Z : ℕ → ℝ → ℂ,
        (∀ s : ℕ, s₀ ≤ s →
          IsTidalNormalMode a (Ωs s) g H s (2 * Ωs s * ν s) (U s) (V s) (Z s)) ∧
        Tendsto (fun s : ℕ => ν s * ((s : ℝ) / kh)) atTop (nhds w) ∧
        ∃ c : Fin (n + 2) → ℝ, c ≠ 0 ∧ ∀ y : ℝ,
          Tendsto (fun s : ℕ => Z s (Real.arcsin (y * kh / (s : ℝ)))) atTop
            (nhds (((∑ j : Fin (n + 2), c j * y ^ (j : ℕ)) * Real.exp (-(y ^ 2) / 2) : ℝ) :
              ℂ))) ∧
      (∀ (ν : ℕ → ℝ) (w : ℝ), w ≠ 0 →
        (∀ᶠ s : ℕ in atTop, ν s ∈ tidalSpectrum a (Ωs s) g H s) →
        Tendsto (fun s : ℕ => ν s * ((s : ℝ) / kh)) atTop (nhds w) →
        w ∈ matsunoRoots kh))

/-! ## Matsuno–Gill tropical response -/

/-- **Gill Kelvin amplitude.**
The Kelvin amplitude $q_0(x) = -\int_{-\infty}^{x} e^{-\varepsilon (x - x')} F(x') \, dx'$. -/
def gillKelvinAmp (ε : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  -∫ x' in Iic x, Real.exp (-ε * (x - x')) * F x'

/-- **Gill Rossby amplitude.**
The Rossby amplitude $q_2(x) = -\int_{x}^{\infty} e^{-3 \varepsilon (x' - x)} F(x') \, dx'$. -/
def gillRossbyAmp (ε : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  -∫ x' in Ici x, Real.exp (-3 * ε * (x' - x)) * F x'

/-- **Gill zonal velocity.**
The zonal velocity $u = \frac{1}{2} q_0 e^{-y^2/4} + \frac{1}{2} q_2 (y^2 - 3) e^{-y^2/4}$. -/
def gillU (ε : ℝ) (F : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 / 2) * gillKelvinAmp ε F x * Real.exp (-(y ^ 2) / 4) +
    (1 / 2) * gillRossbyAmp ε F x * (y ^ 2 - 3) * Real.exp (-(y ^ 2) / 4)

/-- **Gill pressure.**
The pressure $p = \frac{1}{2} q_0 e^{-y^2/4} + \frac{1}{2} q_2 (y^2 + 1) e^{-y^2/4}$. -/
def gillP (ε : ℝ) (F : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 / 2) * gillKelvinAmp ε F x * Real.exp (-(y ^ 2) / 4) +
    (1 / 2) * gillRossbyAmp ε F x * (y ^ 2 + 1) * Real.exp (-(y ^ 2) / 4)

/-- **Gill meridional velocity.**
The meridional velocity $v = (F + 4 \varepsilon q_2) y e^{-y^2/4}$. -/
def gillV (ε : ℝ) (F : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (F x + 4 * ε * gillRossbyAmp ε F x) * y * Real.exp (-(y ^ 2) / 4)

/-- **Steady equatorial long-wave system.**
The steady damped long-wave equatorial system with heating $Q = F(x) e^{-y^2/4}$ holds at
$(x, y)$: $\varepsilon u - \frac{1}{2} y v = -\partial_x p$, $\frac{1}{2} y u = -\partial_y p$,
and $\varepsilon p + \partial_x u + \partial_y v = -Q$. -/
def IsGillSolutionAt (ε : ℝ) (F : ℝ → ℝ) (u v p : ℝ → ℝ → ℝ) (x y : ℝ) : Prop :=
  ε * u x y - (1 / 2) * y * v x y = -deriv (fun s => p s y) x ∧
  (1 / 2) * y * u x y = -deriv (fun r => p x r) y ∧
  ε * p x y + deriv (fun s => u s y) x + deriv (fun r => v x r) y =
    -(F x * Real.exp (-(y ^ 2) / 4))

/-- **Matsuno–Gill tropical response theorem.**
For $\varepsilon > 0$ and continuous $F$ supported in $[-L, L]$, Gill's fields solve the steady
long-wave system and are the unique bounded $C^1$ solution decaying as $|x| \to \infty$; the
Kelvin part obeys $\varepsilon q_0 + q_0' = -F$, the gravest Rossby part
$3 \varepsilon q_2 - q_2' = -F$; east of the forcing only the Kelvin wave remains, decaying like
$e^{-\varepsilon x}$, and west only the Rossby wave, decaying like $e^{3 \varepsilon x}$; for
$F \ge 0$, $F \not\equiv 0$, there are easterlies on the equator east of the heating and
westerlies west of it.

Sources: A. E. Gill, *Some simple solutions for heat-induced tropical circulation*,
Q. J. R. Meteorol. Soc. 106 (1980); T. Matsuno, J. Meteor. Soc. Japan 44 (1966);
A. E. Gill, *Atmosphere–Ocean Dynamics* (1982). -/
public theorem_wanted matsuno_gill_tropical_response
    (ε L : ℝ) (F : ℝ → ℝ) (hε : 0 < ε) (hL : 0 < L) (hF : Continuous F)
    (hsupp : ∀ x, x ∉ Icc (-L) L → F x = 0) :
    (∀ x y : ℝ, IsGillSolutionAt ε F (gillU ε F) (gillV ε F) (gillP ε F) x y) ∧
    (∃ M : ℝ, ∀ x y : ℝ, |gillU ε F x y| ≤ M ∧ |gillV ε F x y| ≤ M ∧ |gillP ε F x y| ≤ M) ∧
    (∀ y : ℝ, Tendsto (fun x => gillU ε F x y) (cocompact ℝ) (nhds 0) ∧
      Tendsto (fun x => gillV ε F x y) (cocompact ℝ) (nhds 0) ∧
      Tendsto (fun x => gillP ε F x y) (cocompact ℝ) (nhds 0)) ∧
    (∀ u v p : ℝ → ℝ → ℝ,
      ContDiff ℝ 1 (fun q : ℝ × ℝ => u q.1 q.2) →
      ContDiff ℝ 1 (fun q : ℝ × ℝ => v q.1 q.2) →
      ContDiff ℝ 1 (fun q : ℝ × ℝ => p q.1 q.2) →
      (∀ x y, IsGillSolutionAt ε F u v p x y) →
      (∃ M : ℝ, ∀ x y : ℝ, |u x y| ≤ M ∧ |v x y| ≤ M ∧ |p x y| ≤ M) →
      (∀ y : ℝ, Tendsto (fun x => u x y) (cocompact ℝ) (nhds 0) ∧
        Tendsto (fun x => v x y) (cocompact ℝ) (nhds 0) ∧
        Tendsto (fun x => p x y) (cocompact ℝ) (nhds 0)) →
      u = gillU ε F ∧ v = gillV ε F ∧ p = gillP ε F) ∧
    (∀ x : ℝ, ε * gillKelvinAmp ε F x + deriv (gillKelvinAmp ε F) x = -F x ∧
      3 * ε * gillRossbyAmp ε F x - deriv (gillRossbyAmp ε F) x = -F x) ∧
    (∀ x : ℝ, L < x → gillRossbyAmp ε F x = 0 ∧
      gillKelvinAmp ε F x = gillKelvinAmp ε F L * Real.exp (-ε * (x - L))) ∧
    (∀ x : ℝ, x < -L → gillKelvinAmp ε F x = 0 ∧
      gillRossbyAmp ε F x = gillRossbyAmp ε F (-L) * Real.exp (3 * ε * (x + L))) ∧
    ((∀ x, 0 ≤ F x) → (∃ x, F x ≠ 0) →
      (∀ x : ℝ, L < x → gillU ε F x 0 < 0) ∧ (∀ x : ℝ, x < -L → 0 < gillU ε F x 0))

/-! ## Taylor's Kelvin-wave reflection -/

/-- **Poincaré decay rate.**
The decay rate $\kappa_n = (n^2 \pi^2 / b^2 - (\sigma^2 - f^2) / c^2)^{1/2}$ of the $n$-th
Poincaré channel mode. -/
def poincareDecay (f c b σ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) ^ 2 * Real.pi ^ 2 / b ^ 2 - (σ ^ 2 - f ^ 2) / c ^ 2)

/-- **Evanescent Poincaré channel mode.**
The evanescent Poincaré channel mode, $n \ge 1$:
$\eta_n = e^{-\kappa_n x} (\cos(n \pi y / b) -
i \frac{f \kappa_n b}{\sigma n \pi} \sin(n \pi y / b))$. -/
def poincareChannelMode (f c b σ : ℝ) (n : ℕ) (x y : ℝ) : ℂ :=
  (Real.exp (-poincareDecay f c b σ n * x) : ℂ) *
    ((Real.cos ((n : ℝ) * Real.pi * y / b) : ℂ) -
      Complex.I * ((f * poincareDecay f c b σ n * b / (σ * (n : ℝ) * Real.pi) *
        Real.sin ((n : ℝ) * Real.pi * y / b) : ℝ) : ℂ))

/-- **Two-Kelvin superposition.**
The superposition $A e^{-f(b - y)/c} e^{-ikx} + R A e^{-f y / c} e^{ikx}$ of an incident and a
reflected Kelvin wave, with $k = \sigma / c$. -/
def kelvinPair (f c b σ : ℝ) (A R : ℂ) (x y : ℝ) : ℂ :=
  A * (Real.exp (-f * (b - y) / c) : ℂ) * Complex.exp (-Complex.I * ((σ / c * x : ℝ) : ℂ)) +
    R * A * (Real.exp (-f * y / c) : ℂ) * Complex.exp (Complex.I * ((σ / c * x : ℝ) : ℂ))

/-- **Taylor's channel field.**
Taylor's field $\eta$: the two-Kelvin superposition plus $\sum_{n \ge 1} a_n \eta_n$ (the
coefficient sequence is indexed from zero, so its $m$-th entry multiplies the mode
$\eta_{m+1}$). -/
def taylorField (f c b σ : ℝ) (A R : ℂ) (a : ℕ → ℂ) (x y : ℝ) : ℂ :=
  kelvinPair f c b σ A R x y + ∑' m : ℕ, a m * poincareChannelMode f c b σ (m + 1) x y

/-- **Channel tide.**
$(u, v, \eta)$ is a time-harmonic ($e^{-i \sigma t}$) solution of the linear rotating
shallow-water equations in the channel $x > 0$, $0 < y < b$ with walls $v = 0$ at $y = 0, b$
and $u \to 0$ at the closed end $x = 0$: $-i \sigma u - f v = -g \partial_x \eta$,
$-i \sigma v + f u = -g \partial_y \eta$, and
$-i \sigma \eta + H (\partial_x u + \partial_y v) = 0$. -/
def IsChannelTide (f g H b σ : ℝ) (u v η : ℝ → ℝ → ℂ) : Prop :=
  (∀ x > 0, ∀ y ∈ Ioo 0 b,
    -Complex.I * (σ : ℂ) * u x y - (f : ℂ) * v x y = -(g : ℂ) * deriv (fun s => η s y) x ∧
    -Complex.I * (σ : ℂ) * v x y + (f : ℂ) * u x y = -(g : ℂ) * deriv (fun r => η x r) y ∧
    -Complex.I * (σ : ℂ) * η x y +
      (H : ℂ) * (deriv (fun s => u s y) x + deriv (fun r => v x r) y) = 0) ∧
  (∀ x > 0, ContinuousOn (v x) (Icc 0 b) ∧ v x 0 = 0 ∧ v x b = 0) ∧
  (∀ y ∈ Ioo 0 b, Tendsto (fun x => u x y) (nhdsWithin 0 (Ioi 0)) (nhds 0))

/-- **Jacobian of a complex field.**
The real Jacobian $\operatorname{Im}(\overline{\partial_x \eta} \, \partial_y \eta)$ of a
complex field at a point; a nonzero value means a nondegenerate zero (the phase winds
once). -/
def complexFieldJacobian (η : ℝ → ℝ → ℂ) (x y : ℝ) : ℝ :=
  (starRingEnd ℂ (deriv (fun s => η s y) x) * deriv (fun r => η x r) y).im

/-- **Taylor's Kelvin-wave reflection and amphidromic-point theorem.**
In the semi-infinite rotating channel with $\sigma^2 < f^2 + \pi^2 c^2 / b^2$, $c = \sqrt{g H}$:
(i) there are $R$ and square-summable $(a_n)$ making Taylor's field a channel tide with
$u \to 0$ at the head; for any such solution (ii) $|R| = 1$; (iii) the field equals the
two-Kelvin superposition up to $O(e^{-\kappa_1 x})$; (iv) the superposition vanishes exactly at
$y = b/2$, $x = x_0 + m \pi c / \sigma$, $x_0 = (\pi - \arg R) c / (2 \sigma)$ (with
$\sigma \neq f$), each zero nondegenerate; and the full tide has nondegenerate amphidromic
points exponentially close to these.

Sources: G. I. Taylor, *Tidal oscillations in gulfs and rectangular basins*,
Proc. London Math. Soc. (2) 20 (1922); W. Thomson, Proc. R. Soc. Edinburgh 10 (1879);
A. E. Gill, *Atmosphere–Ocean Dynamics* (1982); J. Pedlosky, *Waves in the Ocean and
Atmosphere* (2003). -/
public theorem_wanted taylor_kelvin_wave_reflection_amphidromic
    (f g H b σ : ℝ) (A : ℂ) (hf : 0 < f) (hg : 0 < g) (hH : 0 < H) (hb : 0 < b)
    (hσ : 0 < σ) (hσf : σ ≠ f) (hA : A ≠ 0)
    (hsub : σ ^ 2 < f ^ 2 + Real.pi ^ 2 * (g * H) / b ^ 2) :
    let c := Real.sqrt (g * H)
    (∃ (R : ℂ) (a : ℕ → ℂ) (u v : ℝ → ℝ → ℂ), Summable (fun m => ‖a m‖ ^ 2) ∧
      IsChannelTide f g H b σ u v (taylorField f c b σ A R a)) ∧
    ∀ (R : ℂ) (a : ℕ → ℂ) (u v : ℝ → ℝ → ℂ), Summable (fun m => ‖a m‖ ^ 2) →
      IsChannelTide f g H b σ u v (taylorField f c b σ A R a) →
      let x₀ := (Real.pi - Complex.arg R) * c / (2 * σ)
      ‖R‖ = 1 ∧
      (∃ C : ℝ, ∀ x ≥ 1, ∀ y ∈ Icc 0 b,
        ‖taylorField f c b σ A R a x y - kelvinPair f c b σ A R x y‖ ≤
          C * Real.exp (-poincareDecay f c b σ 1 * x)) ∧
      (∀ x > 0, ∀ y ∈ Icc 0 b, kelvinPair f c b σ A R x y = 0 ↔
        y = b / 2 ∧ ∃ m : ℤ, x = x₀ + (m : ℝ) * Real.pi * c / σ) ∧
      (∀ m : ℤ, 0 < x₀ + (m : ℝ) * Real.pi * c / σ →
        complexFieldJacobian (kelvinPair f c b σ A R) (x₀ + (m : ℝ) * Real.pi * c / σ)
          (b / 2) ≠ 0) ∧
      (∃ C X : ℝ, ∀ m : ℤ, X < x₀ + (m : ℝ) * Real.pi * c / σ →
        ∃ x y : ℝ, taylorField f c b σ A R a x y = 0 ∧
          complexFieldJacobian (taylorField f c b σ A R a) x y ≠ 0 ∧
          |x - (x₀ + (m : ℝ) * Real.pi * c / σ)| + |y - b / 2| ≤
            C * Real.exp (-poincareDecay f c b σ 1 * (x₀ + (m : ℝ) * Real.pi * c / σ)))

/-! ## Booker–Bretherton critical level -/

/-- **Taylor–Goldstein residual.**
The Taylor–Goldstein residual with complex phase speed $c$:
$\hat w'' + \left(\frac{N^2}{(U - c)^2} - \frac{U''}{U - c} - k^2\right) \hat w$. -/
def taylorGoldsteinResidual (U N2 : ℝ → ℝ) (k : ℝ) (c : ℂ) (w : ℝ → ℂ) (z : ℝ) : ℂ :=
  deriv (deriv w) z +
    ((N2 z : ℂ) / ((U z : ℂ) - c) ^ 2 -
      ((deriv (deriv U) z : ℝ) : ℂ) / ((U z : ℂ) - c) -
      (k : ℂ) ^ 2) * w z

/-- **Wave momentum flux.**
The phase-averaged momentum flux
$\tau = -\frac{\rho_0}{2k} \operatorname{Im}(\overline{\hat w} \, \hat w')$. -/
def momentumFlux (ρ₀ k : ℝ) (w : ℝ → ℂ) (z : ℝ) : ℝ :=
  -(ρ₀ / (2 * k)) * (starRingEnd ℂ (w z) * deriv w z).im

/-- **Booker–Bretherton critical-level attenuation theorem.**
(i) Eliassen–Palm: on an interval with $U \neq c$, $\tau$ is constant for every Taylor–Goldstein
solution. (ii) At a critical level $U(z_c) = c$ with $U'(z_c) \neq 0$,
$\mathrm{Ri}_c = N^2 / U'^2 > 1/4$ and $\mu = \sqrt{\mathrm{Ri}_c - 1/4}$, with $U, N^2$
real-analytic: if $\hat w$ is a single Frobenius branch
$(z - z_c)^{1/2 + i \epsilon \mu} \varphi(z)$ ($\epsilon = \pm 1$, $\varphi$ analytic,
$\varphi(z_c) \neq 0$) continued across $z_c$ as the causal limit $c + i \delta$,
$\delta \to 0^+$, then the energy flux $(c - U) \tau$ has one direction on both sides and the
transmitted $|\tau|$ is $e^{-2 \pi \mu}$ times the incident $|\tau|$, the amplitude ratio
tending to $e^{-\pi \mu}$.

Sources: J. R. Booker and F. P. Bretherton, *The critical layer for internal gravity waves in a
shear flow*, J. Fluid Mech. 27 (1967); A. Eliassen and E. Palm, Geofys. Publ. 22 (1961);
J. W. Miles, J. Fluid Mech. 10 (1961). -/
public theorem_wanted booker_bretherton_critical_level_attenuation
    (U N2 : ℝ → ℝ) (ρ₀ k c : ℝ) (hρ : 0 < ρ₀) (hk : 0 < k) :
    (∀ (a b : ℝ) (w : ℝ → ℂ), (∀ z ∈ Ioo a b, U z ≠ c) →
      ContDiffOn ℝ 2 U (Ioo a b) → ContDiffOn ℝ 2 w (Ioo a b) →
      (∀ z ∈ Ioo a b, taylorGoldsteinResidual U N2 k c w z = 0) →
      ∀ z₁ ∈ Ioo a b, ∀ z₂ ∈ Ioo a b, momentumFlux ρ₀ k w z₁ = momentumFlux ρ₀ k w z₂) ∧
    (∀ (zc r : ℝ) (w : ℝ → ℂ) (φ : ℝ → ℂ) (e : ℝ) (K : ℂ), 0 < r →
      AnalyticOnNhd ℝ U (Ioo (zc - r) (zc + r)) →
      AnalyticOnNhd ℝ N2 (Ioo (zc - r) (zc + r)) →
      U zc = c → deriv U zc ≠ 0 → 1 / 4 < N2 zc / deriv U zc ^ 2 →
      let μ := Real.sqrt (N2 zc / deriv U zc ^ 2 - 1 / 4)
      AnalyticAt ℝ φ zc → φ zc ≠ 0 → (e = 1 ∨ e = -1) →
      (∀ z ∈ Ioo zc (zc + r),
        w z = ((z - zc : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (e * μ : ℝ) * Complex.I) * φ z) →
      (∀ z ∈ Ioo (zc - r) zc,
        w z = K * ((zc - z : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (e * μ : ℝ) * Complex.I) * φ z) →
      (∀ z ∈ Ioo (zc - r) (zc + r), z ≠ zc → taylorGoldsteinResidual U N2 k c w z = 0) →
      (∃ wδ : ℝ → ℝ → ℂ, ∃ δ₀ > 0, (∀ δ ∈ Ioo 0 δ₀,
          ContDiffOn ℝ 2 (wδ δ) (Ioo (zc - r) (zc + r)) ∧
          ∀ z ∈ Ioo (zc - r) (zc + r),
            taylorGoldsteinResidual U N2 k ((c : ℂ) + (δ : ℂ) * Complex.I) (wδ δ) z = 0) ∧
        ∀ z ∈ Ioo (zc - r) (zc + r), z ≠ zc →
          Tendsto (fun δ => wδ δ z) (nhdsWithin 0 (Ioi 0)) (nhds (w z))) →
      ∀ zm ∈ Ioo (zc - r) zc, ∀ zp ∈ Ioo zc (zc + r),
        let Em := (c - U zm) * momentumFlux ρ₀ k w zm
        let Ep := (c - U zp) * momentumFlux ρ₀ k w zp
        (0 < Em ↔ 0 < Ep) ∧ Em ≠ 0 ∧
        (0 < Em → |momentumFlux ρ₀ k w zp| = Real.exp (-2 * Real.pi * μ) *
            |momentumFlux ρ₀ k w zm| ∧
          Tendsto (fun h => ‖w (zc + h)‖ / ‖w (zc - h)‖) (nhdsWithin 0 (Ioi 0))
            (nhds (Real.exp (-Real.pi * μ)))) ∧
        (Em < 0 → |momentumFlux ρ₀ k w zm| = Real.exp (-2 * Real.pi * μ) *
            |momentumFlux ρ₀ k w zp| ∧
          Tendsto (fun h => ‖w (zc - h)‖ / ‖w (zc + h)‖) (nhdsWithin 0 (Ioi 0))
            (nhds (Real.exp (-Real.pi * μ)))))

/-! ## Bretherton–Garrett wave action -/

/-- **Partial derivative.**
The partial derivative $\partial f / \partial x_i$ of $f : \mathbb{R}^d \to \mathbb{R}$. -/
def pderiv {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  deriv (fun s : ℝ => f (Function.update x i s)) (x i)

/-- **Dot product.**
The dot product $k \cdot U = \sum_i k_i U_i$. -/
def dot {d : ℕ} (k U : Fin d → ℝ) : ℝ := ∑ i, k i * U i

/-- **Bretherton–Garrett wave-action conservation theorem.**
Linear waves with averaged Lagrangian $\bar L = \hat G(\omega - k \cdot U, k, x, t) a^2$
(Whitham), phase $\theta$, $k = \nabla \theta$, $\omega = -\partial_t \theta$, on the single
branch $\omega = \Omega = k \cdot U + \hat\omega(k, x, t)$ with $\hat G(\hat\omega, k, x, t) = 0$,
$\partial_{\hat\omega} \hat G \neq 0$, $\hat\omega \neq 0$ (no critical levels), solving the
averaged Euler–Lagrange equation
$\partial_t (\partial \bar L / \partial \omega) - \nabla \cdot (\partial \bar L / \partial k) = 0$.
With $\mathcal{A} = \partial \bar L / \partial \omega$,
$\hat E = \hat\omega \, \partial \bar L / \partial \hat\omega - \bar L$ and
$c_g = \nabla_k \Omega = U + \nabla_k \hat\omega$: $\mathcal{A} = \hat E / \hat\omega$,
$\partial_t k + \nabla \omega = 0$, $\partial_t \mathcal{A} + \nabla \cdot (c_g \mathcal{A}) = 0$,
and along rays $dx/dt = c_g$, $dk/dt = -\nabla_x \Omega$, $d\omega/dt = \partial_t \Omega$ (so
$\omega$ is constant along rays in a steady medium). This is the leading-order (slow-variable)
form of the theorem.

Sources: F. P. Bretherton and C. J. R. Garrett, *Wavetrains in inhomogeneous moving media*,
Proc. R. Soc. Lond. A 302 (1968); G. B. Whitham, J. Fluid Mech. 22 (1965) and *Linear and
Nonlinear Waves* (1974); O. Bühler, *Waves and Mean Flows* (2009). -/
public theorem_wanted bretherton_garrett_wave_action_conservation
    {d : ℕ} (θ : ℝ → (Fin d → ℝ) → ℝ) (amp : ℝ → (Fin d → ℝ) → ℝ)
    (Ghat : ℝ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ)
    (What : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ) (Umean : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (hθ : ContDiff ℝ 2 (fun p : ℝ × (Fin d → ℝ) => θ p.1 p.2))
    (hamp : ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) => amp p.1 p.2))
    (hG : ContDiff ℝ 2
      (fun p : ℝ × (Fin d → ℝ) × (Fin d → ℝ) × ℝ => Ghat p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hW : ContDiff ℝ 2 (fun p : (Fin d → ℝ) × (Fin d → ℝ) × ℝ => What p.1 p.2.1 p.2.2))
    (hU : ∀ i, ContDiff ℝ 2 (fun p : (Fin d → ℝ) × ℝ => Umean p.1 p.2 i))
    (hbranch : ∀ k x t, Ghat (What k x t) k x t = 0)
    (hGω : ∀ k x t, deriv (fun w => Ghat w k x t) (What k x t) ≠ 0)
    (hWne : ∀ k x t, What k x t ≠ 0) :
    let kf : ℝ → (Fin d → ℝ) → Fin d → ℝ := fun t x i => pderiv (θ t) x i
    let ωf : ℝ → (Fin d → ℝ) → ℝ := fun t x => -deriv (fun s => θ s x) t
    let Ω : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ := fun k x t => dot k (Umean x t) + What k x t
    let cg : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → Fin d → ℝ :=
      fun k x t i => pderiv (fun k' => Ω k' x t) k i
    let Gω : ℝ → (Fin d → ℝ) → ℝ := fun t x =>
      deriv (fun w => Ghat w (kf t x) x t) (ωf t x - dot (kf t x) (Umean x t))
    let Gk : ℝ → (Fin d → ℝ) → Fin d → ℝ := fun t x i =>
      pderiv (fun k' => Ghat (ωf t x - dot (kf t x) (Umean x t)) k' x t) (kf t x) i
    let 𝒜 : ℝ → (Fin d → ℝ) → ℝ := fun t x => Gω t x * amp t x ^ 2
    (∀ t x, ωf t x = Ω (kf t x) x t) →
    (∀ t x, deriv (fun s => 𝒜 s x) t -
        ∑ i, pderiv (fun y => (-(Umean y t i) * Gω t y + Gk t y i) * amp t y ^ 2) x i = 0) →
    (∀ t x, 𝒜 t x =
        ((ωf t x - dot (kf t x) (Umean x t)) * Gω t x * amp t x ^ 2 -
          Ghat (ωf t x - dot (kf t x) (Umean x t)) (kf t x) x t * amp t x ^ 2) /
        (ωf t x - dot (kf t x) (Umean x t))) ∧
    (∀ t x i, deriv (fun s => kf s x i) t + pderiv (ωf t) x i = 0) ∧
    (∀ t x, deriv (fun s => 𝒜 s x) t +
        ∑ i, pderiv (fun y => cg (kf t y) y t i * 𝒜 t y) x i = 0) ∧
    (∀ X : ℝ → Fin d → ℝ, (∀ i, Differentiable ℝ (fun t => X t i)) →
      (∀ t i, deriv (fun s => X s i) t = cg (kf t (X t)) (X t) t i) →
      (∀ t i, deriv (fun s => kf s (X s) i) t = -pderiv (fun y => Ω (kf t (X t)) y t) (X t) i) ∧
      (∀ t, deriv (fun s => ωf s (X s)) t = deriv (fun s => Ω (kf t (X t)) (X t) s) t) ∧
      ((∀ k x t t', What k x t = What k x t' ∧ Umean x t = Umean x t') →
        ∀ t t', ωf t (X t) = ωf t' (X t')))

end

end WantedExt.EarthScience.GlobalTidesGeophysicalWavesWanted
