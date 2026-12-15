/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Protoplanetary disk stability and migration

Formal target statements for four theorems on rotating disks:

1. **Toomre–Safronov**: a thin gas disk is locally axisymmetrically stable iff
   `Q = c_s κ/(πGΣ) > 1`; the stellar analogue with constant `≈ 3.36`.
2. **Balbus–Hawley**: magnetorotational instability iff `k_z² v_A² < -dΩ²/d ln R`, with
   maximal growth rate `(1/2)|dΩ/d ln R|` (`3Ω/4` for Keplerian rotation).
3. **Goldreich–Tremaine**: the Lindblad resonant torque formula and its Keplerian signs.
4. **Lynden-Bell–Pringle**: the self-similar viscous spreading solution.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set

namespace WantedExt.EarthScience.ProtoplanetaryDiskStabilityMigrationWanted

noncomputable section

/-- **Squared epicyclic frequency.** $\kappa^2(R) = R\,d\Omega^2/dR + 4\Omega^2$. -/
def epicyclicSq (Ω : ℝ → ℝ) (R : ℝ) : ℝ :=
  R * deriv (fun r => Ω r ^ 2) R + 4 * Ω R ^ 2

/-! ## Toomre–Safronov -/

/-- **Gas-disk dispersion relation.** Local axisymmetric WKB dispersion relation of a
razor-thin barotropic gas disk: $\omega^2(k) = \kappa^2 - 2\pi G\Sigma|k| + c_s^2 k^2$. -/
def gasDiskOmegaSq (κsq G Sd cs k : ℝ) : ℝ :=
  κsq - 2 * Real.pi * G * Sd * |k| + cs ^ 2 * k ^ 2

/-- **Toomre parameter.** $Q = c_s\kappa/(\pi G\Sigma)$. -/
def toomreQ (cs κ G Sd : ℝ) : ℝ := cs * κ / (Real.pi * G * Sd)

/-- **Modified Bessel function of order zero.**
$I_0(\chi) = \frac{1}{\pi}\int_0^\pi e^{\chi\cos\tau}\,d\tau$. -/
def besselI0 (χ : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ τ in (0 : ℝ)..Real.pi, Real.exp (χ * Real.cos τ)

/-- **Stellar reduction factor.** Axisymmetric marginal reduction factor of a stellar
disk with Schwarzschild distribution, $F(0, \chi) = (1 - e^{-\chi} I_0(\chi))/\chi$, where
$\chi = k^2\sigma_R^2/\kappa^2$. -/
def stellarReduction (χ : ℝ) : ℝ := (1 - Real.exp (-χ) * besselI0 χ) / χ

/-- **Toomre–Safronov disk gravitational instability criterion.**
For a disk with $\Sigma, c_s, G > 0$ and $\kappa^2 = R\,d\Omega^2/dR + 4\Omega^2 > 0$ at
radius $R > 0$ (with $\kappa = \sqrt{\kappa^2}$): $\omega^2(k) > 0$ for every $k$ iff $Q > 1$;
if $Q < 1$, then $\omega^2(k) < 0$ exactly for $|k|$ strictly between
$\left(\pi G\Sigma \mp \sqrt{(\pi G\Sigma)^2 - c_s^2\kappa^2}\right)/c_s^2$; $\omega^2$ is
minimal (fastest growth) at $|k| = \pi G\Sigma/c_s^2$ with
$\omega^2 = \kappa^2 - (\pi G\Sigma/c_s)^2$. For a stellar disk with radial dispersion
$\sigma_R > 0$, local axisymmetric stability
($\kappa^2 > 2\pi G\Sigma|k|\,F(0, k^2\sigma_R^2/\kappa^2)$ for all $k \ne 0$) holds iff
$\sigma_R\kappa/(Q_0 G\Sigma) > 1$ for a constant $Q_0 \approx 3.36$.

Sources: V. S. Safronov, Annales d'Astrophysique (1960); A. Toomre, *On the
gravitational stability of a disk of stars*, The Astrophysical Journal (1964);
J. Binney and S. Tremaine, *Galactic Dynamics*, 2nd ed., Princeton University Press
(2008); P. J. Armitage, *Astrophysics of Planet Formation*, 2nd ed., Cambridge
University Press (2020). -/
public theorem_wanted toomre_safronov_disk_gravitational_instability
    (Ω : ℝ → ℝ) (R G Sd cs : ℝ) (hR : 0 < R) (hG : 0 < G) (hSd : 0 < Sd) (hcs : 0 < cs)
    (hκ : 0 < epicyclicSq Ω R) :
    ((∀ k : ℝ, 0 < gasDiskOmegaSq (epicyclicSq Ω R) G Sd cs k) ↔
      1 < toomreQ cs (Real.sqrt (epicyclicSq Ω R)) G Sd) ∧
    (toomreQ cs (Real.sqrt (epicyclicSq Ω R)) G Sd < 1 →
      ∀ k : ℝ, gasDiskOmegaSq (epicyclicSq Ω R) G Sd cs k < 0 ↔
        (Real.pi * G * Sd -
            Real.sqrt ((Real.pi * G * Sd) ^ 2 - cs ^ 2 * epicyclicSq Ω R)) / cs ^ 2 < |k| ∧
        |k| < (Real.pi * G * Sd +
            Real.sqrt ((Real.pi * G * Sd) ^ 2 - cs ^ 2 * epicyclicSq Ω R)) / cs ^ 2) ∧
    (∀ k : ℝ, gasDiskOmegaSq (epicyclicSq Ω R) G Sd cs (Real.pi * G * Sd / cs ^ 2) ≤
      gasDiskOmegaSq (epicyclicSq Ω R) G Sd cs k) ∧
    gasDiskOmegaSq (epicyclicSq Ω R) G Sd cs (Real.pi * G * Sd / cs ^ 2) =
      epicyclicSq Ω R - (Real.pi * G * Sd / cs) ^ 2 ∧
    ∃ Q₀ : ℝ, 3.35 < Q₀ ∧ Q₀ < 3.37 ∧
      ∀ σR : ℝ, 0 < σR →
        ((∀ k : ℝ, k ≠ 0 →
            2 * Real.pi * G * Sd * |k| *
                stellarReduction (k ^ 2 * σR ^ 2 / epicyclicSq Ω R) < epicyclicSq Ω R) ↔
          1 < σR * Real.sqrt (epicyclicSq Ω R) / (Q₀ * G * Sd))

/-! ## Balbus–Hawley -/

/-- **Magnetorotational dispersion relation.** Local axisymmetric ideal-MHD dispersion
relation in $x = \omega^2$, with $K = k_z^2 v_A^2$, shear $S = d\Omega^2/d\ln R$ and
$\kappa^2 = S + 4\Omega^2$: $x^2 - x(\kappa^2 + 2K) + K(K + S)$. -/
def mriDispersion (K S Ωsq x : ℝ) : ℝ :=
  x ^ 2 - x * (S + 4 * Ωsq + 2 * K) + K * (K + S)

/-- **Alfvén speed.** $v_A = B_0/\sqrt{4\pi\rho}$. -/
def alfvenSpeed (B₀ ρ : ℝ) : ℝ := B₀ / Real.sqrt (4 * Real.pi * ρ)

/-- **Balbus–Hawley magnetorotational instability theorem.**
Let $\Omega$ be differentiable at $R > 0$ with $\Omega(R) > 0$, density $\rho > 0$, and
$S = d\Omega^2/d\ln R = R\,d\Omega^2/dR$ (so $\kappa^2 = S + 4\Omega^2$). For $k_z \ne 0$ and
$B_0 \ne 0$:
1. a mode with $\omega^2 < 0$ exists iff $k_z^2 v_A^2 < -S$; hence if $d\Omega^2/dR < 0$ the
   flow is unstable for every $B_0 \ne 0$, whatever the sign of $\kappa^2$;
2. every growth rate obeys $\sqrt{-\omega^2} \le \frac{1}{2}|d\Omega/d\ln R|$, attained for
   some $k_z$ when $-8\Omega^2 < S < 0$; for Keplerian $\Omega \propto R^{-3/2}$ the maximum
   is $\frac{3}{4}\Omega$ at $k_z^2 v_A^2 = \frac{15}{16}\Omega^2$;
3. as $B_0 \to 0$ the unstable band reaches arbitrarily large $k_z$, while the bound and
   its attainment in 2 do not depend on $B_0$.

Sources: S. A. Balbus and J. F. Hawley, *A powerful local shear instability in weakly
magnetized disks. I. Linear analysis*, The Astrophysical Journal (1991);
P. J. Armitage, *Astrophysics of Planet Formation*, 2nd ed. (2020). -/
public theorem_wanted balbus_hawley_magnetorotational_instability
    (Ω : ℝ → ℝ) (R ρ : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hΩ : 0 < Ω R)
    (hdiff : DifferentiableAt ℝ Ω R) :
    (∀ kz B₀ : ℝ, kz ≠ 0 → B₀ ≠ 0 →
      ((∃ x < 0, mriDispersion (kz ^ 2 * alfvenSpeed B₀ ρ ^ 2)
          (R * deriv (fun r => Ω r ^ 2) R) (Ω R ^ 2) x = 0) ↔
        kz ^ 2 * alfvenSpeed B₀ ρ ^ 2 < -(R * deriv (fun r => Ω r ^ 2) R))) ∧
    (deriv (fun r => Ω r ^ 2) R < 0 → ∀ B₀ : ℝ, B₀ ≠ 0 →
      ∃ kz : ℝ, ∃ x < 0, mriDispersion (kz ^ 2 * alfvenSpeed B₀ ρ ^ 2)
        (R * deriv (fun r => Ω r ^ 2) R) (Ω R ^ 2) x = 0) ∧
    (∀ kz B₀ x : ℝ, x < 0 →
      mriDispersion (kz ^ 2 * alfvenSpeed B₀ ρ ^ 2)
        (R * deriv (fun r => Ω r ^ 2) R) (Ω R ^ 2) x = 0 →
      Real.sqrt (-x) ≤ (1 / 2) * |R * deriv Ω R|) ∧
    (-8 * Ω R ^ 2 < R * deriv (fun r => Ω r ^ 2) R → R * deriv (fun r => Ω r ^ 2) R < 0 →
      ∀ B₀ : ℝ, B₀ ≠ 0 → ∃ kz x : ℝ, x < 0 ∧
        mriDispersion (kz ^ 2 * alfvenSpeed B₀ ρ ^ 2)
          (R * deriv (fun r => Ω r ^ 2) R) (Ω R ^ 2) x = 0 ∧
        Real.sqrt (-x) = (1 / 2) * |R * deriv Ω R|) ∧
    (∀ Ω₁ R₁ : ℝ, 0 < Ω₁ → 0 < R₁ → (∀ r > 0, Ω r = Ω₁ * (r / R₁) ^ (-(3 : ℝ) / 2)) →
      (1 / 2) * |R * deriv Ω R| = 3 / 4 * Ω R ∧
      ∀ B₀ : ℝ, B₀ ≠ 0 → ∃ kz x : ℝ, kz ^ 2 * alfvenSpeed B₀ ρ ^ 2 = 15 / 16 * Ω R ^ 2 ∧
        x < 0 ∧
        mriDispersion (kz ^ 2 * alfvenSpeed B₀ ρ ^ 2)
          (R * deriv (fun r => Ω r ^ 2) R) (Ω R ^ 2) x = 0 ∧
        Real.sqrt (-x) = 3 / 4 * Ω R) ∧
    (deriv (fun r => Ω r ^ 2) R < 0 → ∀ M : ℝ, ∃ b > 0, ∀ B₀ : ℝ, 0 < |B₀| → |B₀| < b →
      ∃ kz : ℝ, M < kz ∧ ∃ x < 0, mriDispersion (kz ^ 2 * alfvenSpeed B₀ ρ ^ 2)
        (R * deriv (fun r => Ω r ^ 2) R) (Ω R ^ 2) x = 0)

/-! ## Goldreich–Tremaine -/

/-- **Lindblad discriminant.** $D(r) = \kappa^2 - m^2(\Omega - \Omega_p)^2$. -/
def lindbladD (Ω κ : ℝ → ℝ) (Ωp : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  κ r ^ 2 - (m : ℝ) ^ 2 * (Ω r - Ωp) ^ 2

/-- **Lindblad forcing amplitude.**
$\Psi(r) = r\,d\Phi_m/dr + \frac{2\Omega}{\Omega - \Omega_p}\Phi_m$. -/
def lindbladForcing (Ω Φm : ℝ → ℝ) (Ωp r : ℝ) : ℝ :=
  r * deriv Φm r + 2 * Ω r / (Ω r - Ωp) * Φm r

/-- **Lindblad resonant torque.** Goldreich–Tremaine torque on the disk at a Lindblad
resonance $r_L$: $T_m = -\frac{m\pi^2\Sigma}{r\,dD/dr}\Psi^2$ evaluated at $r = r_L$. -/
def lindbladTorque (Sd Ω κ Φm : ℝ → ℝ) (Ωp : ℝ) (m : ℕ) (rL : ℝ) : ℝ :=
  -((m : ℝ) * Real.pi ^ 2 * Sd rL / (rL * deriv (lindbladD Ω κ Ωp m) rL)) *
    lindbladForcing Ω Φm Ωp rL ^ 2

/-- **Goldreich–Tremaine Lindblad resonant torque theorem.**
For a disk $(\Sigma, \Omega, \kappa)$ forced by the $m$-th component $\Phi_m$ of a potential
rotating at $\Omega_p$, at a Lindblad resonance $r_L > 0$ ($D(r_L) = 0$, $D'(r_L) \ne 0$):
1. the torque absorbed with weak local (Lorentzian) damping of strength $\epsilon$,
   $\int w\,dr$ with
   $w = -\operatorname{sgn}(D'(r_L))\frac{m\pi\Sigma\Psi^2}{r}\frac{\epsilon}{D^2 + \epsilon^2}$
   over a neighborhood of $r_L$ free of other zeros of $D$, tends as $\epsilon \to 0^+$
   to $T_m$, independently of the damping;
2. for a Keplerian disk ($\kappa = \Omega = \sqrt{GM/r^3}$) perturbed at
   $\Omega_p = \Omega(r_p)$ and $m \ge 2$, the inner ($m(\Omega - \Omega_p) = \kappa$) and
   outer ($m(\Omega - \Omega_p) = -\kappa$) resonances satisfy $r_I < r_p < r_O$, are
   nondegenerate, and $T_m \le 0$ at $r_I$, $T_m \ge 0$ at $r_O$ (strictly when
   $\Psi \ne 0$): the perturber loses angular momentum to the outer disk and gains it
   from the inner disk.

Sources: P. Goldreich and S. Tremaine, *The excitation of density waves at the Lindblad
and corotation resonances by an external potential*, The Astrophysical Journal (1979);
J. Binney and S. Tremaine, *Galactic Dynamics*, 2nd ed. (2008); P. J. Armitage,
*Astrophysics of Planet Formation*, 2nd ed. (2020). -/
public theorem_wanted goldreich_tremaine_lindblad_resonant_torque :
    (∀ (Sd Ω κ Φm : ℝ → ℝ) (Ωp : ℝ) (m : ℕ) (rL δ : ℝ), 1 ≤ m → 0 < δ → δ < rL →
      ContDiffOn ℝ 1 (lindbladD Ω κ Ωp m) (Icc (rL - δ) (rL + δ)) →
      ContinuousOn Sd (Icc (rL - δ) (rL + δ)) →
      ContinuousOn (lindbladForcing Ω Φm Ωp) (Icc (rL - δ) (rL + δ)) →
      lindbladD Ω κ Ωp m rL = 0 → deriv (lindbladD Ω κ Ωp m) rL ≠ 0 →
      (∀ r ∈ Icc (rL - δ) (rL + δ), r ≠ rL → lindbladD Ω κ Ωp m r ≠ 0) →
      Tendsto (fun ε => ∫ r in (rL - δ)..(rL + δ),
          -((m : ℝ) * Real.pi * Sd r * lindbladForcing Ω Φm Ωp r ^ 2 / r) *
            (|deriv (lindbladD Ω κ Ωp m) rL| / deriv (lindbladD Ω κ Ωp m) rL) *
            (ε / (lindbladD Ω κ Ωp m r ^ 2 + ε ^ 2)))
        (nhdsWithin 0 (Ioi 0)) (nhds (lindbladTorque Sd Ω κ Φm Ωp m rL))) ∧
    (∀ (GM rp : ℝ) (Sd Φm : ℝ → ℝ) (m : ℕ), 0 < GM → 0 < rp → 2 ≤ m →
      ∀ rI rO : ℝ, 0 < rI → 0 < rO →
        (m : ℝ) * (Real.sqrt (GM / rI ^ 3) - Real.sqrt (GM / rp ^ 3)) =
          Real.sqrt (GM / rI ^ 3) →
        (m : ℝ) * (Real.sqrt (GM / rO ^ 3) - Real.sqrt (GM / rp ^ 3)) =
          -Real.sqrt (GM / rO ^ 3) →
        rI < rp ∧ rp < rO ∧
        lindbladD (fun r => Real.sqrt (GM / r ^ 3)) (fun r => Real.sqrt (GM / r ^ 3))
          (Real.sqrt (GM / rp ^ 3)) m rI = 0 ∧
        deriv (lindbladD (fun r => Real.sqrt (GM / r ^ 3)) (fun r => Real.sqrt (GM / r ^ 3))
          (Real.sqrt (GM / rp ^ 3)) m) rI ≠ 0 ∧
        lindbladD (fun r => Real.sqrt (GM / r ^ 3)) (fun r => Real.sqrt (GM / r ^ 3))
          (Real.sqrt (GM / rp ^ 3)) m rO = 0 ∧
        deriv (lindbladD (fun r => Real.sqrt (GM / r ^ 3)) (fun r => Real.sqrt (GM / r ^ 3))
          (Real.sqrt (GM / rp ^ 3)) m) rO ≠ 0 ∧
        (0 < Sd rI → lindbladTorque Sd (fun r => Real.sqrt (GM / r ^ 3))
            (fun r => Real.sqrt (GM / r ^ 3)) Φm (Real.sqrt (GM / rp ^ 3)) m rI ≤ 0 ∧
          (lindbladForcing (fun r => Real.sqrt (GM / r ^ 3)) Φm
              (Real.sqrt (GM / rp ^ 3)) rI ≠ 0 →
            lindbladTorque Sd (fun r => Real.sqrt (GM / r ^ 3))
              (fun r => Real.sqrt (GM / r ^ 3)) Φm (Real.sqrt (GM / rp ^ 3)) m rI < 0)) ∧
        (0 < Sd rO → 0 ≤ lindbladTorque Sd (fun r => Real.sqrt (GM / r ^ 3))
            (fun r => Real.sqrt (GM / r ^ 3)) Φm (Real.sqrt (GM / rp ^ 3)) m rO ∧
          (lindbladForcing (fun r => Real.sqrt (GM / r ^ 3)) Φm
              (Real.sqrt (GM / rp ^ 3)) rO ≠ 0 →
            0 < lindbladTorque Sd (fun r => Real.sqrt (GM / r ^ 3))
              (fun r => Real.sqrt (GM / r ^ 3)) Φm (Real.sqrt (GM / rp ^ 3)) m rO)))

/-! ## Lynden-Bell–Pringle -/

/-- **Power-law viscosity.** $\nu(R) = \nu_1(R/R_1)^\gamma$. -/
def lbpViscosity (ν₁ R₁ γ R : ℝ) : ℝ := ν₁ * (R / R₁) ^ γ

/-- **Viscous time.** $t_\nu = R_1^2/(3(2 - \gamma)^2\nu_1)$. -/
def lbpViscousTime (ν₁ R₁ γ : ℝ) : ℝ := R₁ ^ 2 / (3 * (2 - γ) ^ 2 * ν₁)

/-- **Self-similar surface density.** With $r = R/R_1$ and $T = 1 + t/t_\nu$:
$\Sigma = \frac{C}{3\pi\nu_1 r^\gamma}\,T^{-(5/2 - \gamma)/(2 - \gamma)}\exp(-r^{2-\gamma}/T)$. -/
def lbpSigma (C ν₁ R₁ γ R t : ℝ) : ℝ :=
  C / (3 * Real.pi * ν₁ * (R / R₁) ^ γ) *
    (1 + t / lbpViscousTime ν₁ R₁ γ) ^ (-((5 / 2 - γ) / (2 - γ))) *
    Real.exp (-((R / R₁) ^ (2 - γ) / (1 + t / lbpViscousTime ν₁ R₁ γ)))

/-- **Radial velocity.** $v_R = -\frac{3}{\Sigma R^{1/2}}\,\partial_R(\nu\Sigma R^{1/2})$. -/
def lbpRadialVelocity (C ν₁ R₁ γ R t : ℝ) : ℝ :=
  -(3 / (lbpSigma C ν₁ R₁ γ R t * Real.sqrt R)) *
    deriv (fun r => lbpViscosity ν₁ R₁ γ r * lbpSigma C ν₁ R₁ γ r t * Real.sqrt r) R

/-- **Transition radius.**
$R_t(t) = R_1\left(\frac{T}{2(2 - \gamma)}\right)^{1/(2-\gamma)}$, where $T = 1 + t/t_\nu$. -/
def lbpTransitionRadius (ν₁ R₁ γ t : ℝ) : ℝ :=
  R₁ * ((1 + t / lbpViscousTime ν₁ R₁ γ) / (2 * (2 - γ))) ^ (1 / (2 - γ))

/-- **Lynden-Bell–Pringle self-similar viscous disk spreading theorem.**
For a thin Keplerian disk about mass $M$ ($\Omega = \sqrt{GM/R^3}$, $GM > 0$) with
viscosity $\nu = \nu_1(R/R_1)^\gamma$, $R_1, \nu_1 > 0$, $\gamma < 2$, and every $C > 0$, the
profile $\Sigma$ is an exact solution of
$\partial_t\Sigma = \frac{3}{R}\partial_R\left[R^{1/2}\partial_R(\nu\Sigma R^{1/2})\right]$
for $t \ge 0$, and:
1. the disk mass $M_d(t) = \int_0^\infty 2\pi R\Sigma\,dR$ equals
   $M_d(0)\,T^{-1/(2(2-\gamma))}$;
2. the angular momentum $\int_0^\infty 2\pi R^3\Omega\Sigma\,dR$ is independent of $t$;
3. $v_R < 0$ for $R < R_t(t)$ and $v_R > 0$ for $R > R_t(t)$, with $R_t(t) \to \infty$:
   the mass is accreted while the angular momentum is carried to arbitrarily large radii.

Sources: D. Lynden-Bell and J. E. Pringle, *The evolution of viscous discs and the origin
of the nebular variables*, Monthly Notices of the Royal Astronomical Society (1974);
P. J. Armitage, *Astrophysics of Planet Formation*, 2nd ed. (2020). -/
public theorem_wanted lynden_bell_pringle_viscous_disk_spreading
    (GM C ν₁ R₁ γ : ℝ) (hGM : 0 < GM) (hC : 0 < C) (hν : 0 < ν₁) (hR₁ : 0 < R₁)
    (hγ : γ < 2) :
    (∀ R > 0, ∀ t ≥ 0,
      deriv (fun s => lbpSigma C ν₁ R₁ γ R s) t =
        3 / R * deriv (fun r => Real.sqrt r *
          deriv (fun r' => lbpViscosity ν₁ R₁ γ r' * lbpSigma C ν₁ R₁ γ r' t * Real.sqrt r') r)
          R) ∧
    (∃ Md₀ > 0, ∀ t ≥ 0,
      Tendsto (fun X => ∫ R in (0 : ℝ)..X, 2 * Real.pi * R * lbpSigma C ν₁ R₁ γ R t) atTop
        (nhds (Md₀ * (1 + t / lbpViscousTime ν₁ R₁ γ) ^ (-(1 / (2 * (2 - γ))))))) ∧
    (∃ J₀ : ℝ, ∀ t ≥ 0,
      Tendsto (fun X => ∫ R in (0 : ℝ)..X,
          2 * Real.pi * R ^ 3 * Real.sqrt (GM / R ^ 3) * lbpSigma C ν₁ R₁ γ R t) atTop
        (nhds J₀)) ∧
    (∀ t ≥ 0, ∀ R > 0,
      (R < lbpTransitionRadius ν₁ R₁ γ t → lbpRadialVelocity C ν₁ R₁ γ R t < 0) ∧
      (lbpTransitionRadius ν₁ R₁ γ t < R → 0 < lbpRadialVelocity C ν₁ R₁ γ R t)) ∧
    Tendsto (lbpTransitionRadius ν₁ R₁ γ) atTop atTop

end

end WantedExt.EarthScience.ProtoplanetaryDiskStabilityMigrationWanted
