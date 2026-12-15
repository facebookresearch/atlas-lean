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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Paleoclimate, ice caps and radiative scattering

Formal target statements for three results behind ice-age climate theory and planetary
reflectivity:

1. **North's small ice-cap instability** (North 1984) in the diffusive Budyko–Sellers
   energy-balance model with a step ice albedo.
2. **Milankovitch–Berger insolation theorem** (Milankovitch 1941; Berger 1978): annual
   mean insolation, equal energy over equal arcs of true longitude, and caloric
   half-years on a Keplerian orbit.
3. **Chandrasekhar's `H`-function and Ambartsumian's invariance principle**
   (Ambartsumian 1943; Chandrasekhar 1950) for a semi-infinite isotropically scattering
   atmosphere.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.PaleoclimateIceCapsRadiativeScatteringWanted

noncomputable section

/-! ## North small ice-cap instability -/

/-- **Step co-albedo.** The co-albedo with ice edge $x_s$: $a(x; x_s) = a_0$ for
$x < x_s$ (ice free) and $a(x; x_s) = a_1$ for $x \ge x_s$ (ice covered). -/
def northCoalbedo (a0 a1 xs x : ℝ) : ℝ := if x < xs then a0 else a1

/-- **Green response of the diffusive energy-balance operator.** The predicate that $w$ is
the response $\mathcal{G}[q]$ to a source $q$ of the operator
$B - \frac{d}{dx} D (1 - x^2) \frac{d}{dx}$ on $x = \sin(\text{latitude}) \in [0, 1)$: $w$ is
$C^1$ on $[0, 1)$, $w'(0) = 0$, $w$ is bounded (bounded at the pole $x = 1$), and
$-(D (1 - x^2) w')' + B w = q$ at every $x \in (0, 1)$ other than the albedo jump $x_s$. -/
def IsNorthGreenResponse (D B : ℝ) (src : ℝ → ℝ) (xs : ℝ) (w : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 w (Ico 0 1) ∧
  derivWithin w (Ico 0 1) 0 = 0 ∧
  (∃ C : ℝ, ∀ x ∈ Ico (0 : ℝ) 1, |w x| ≤ C) ∧
  (∀ x ∈ Ioo (0 : ℝ) 1, x ≠ xs →
    -deriv (fun y => D * (1 - y ^ 2) * deriv w y) x + B * w x = src x)

/-- **North small ice-cap instability.**
In the diffusive Budyko–Sellers model $-(D (1 - x^2) T')' + A + B T = Q S(x) a(x; x_s)$
with $B, D > 0$, a smooth positive normalized insolation distribution $S$, co-albedos
$0 < a_1 < a_0$, ice-edge temperature $T_s$, $T(x_s) = T_s$, $T'(0) = 0$ and $T$ bounded
at the pole, let $Q(x_s) = (T_s + A/B) / \mathcal{G}[S a(\cdot; x_s)](x_s)$ be the
equilibrium solar constant as a function of ice-edge position. Then:
0. For each $x_s \in (0, 1)$ the response $\mathcal{G}[S a(\cdot; x_s)]$ exists, is unique
   on $[0, 1)$ and is positive at $x_s$ (positivity preservation).
1. (Small ice-cap instability.) There is $x_c \in (0, 1)$ such that $Q$ is strictly
   decreasing on $(x_c, 1)$; by the slope-stability theorem every such small-cap
   equilibrium (with $dQ/dx_s < 0$) is unstable.
2. $Q(x_s)$ tends, as $x_s \to 1^-$, to the ice-free threshold
   $Q(1) = (T_s + A/B) / \mathcal{G}[a_0 S](1)$ at which the ice-free polar temperature
   equals $T_s$. If moreover $Q$ has a branch with $dQ/dx_s > 0$ (small enough $D/B$),
   then its largest local maximum point $x_c \in (0, 1)$ exists, $Q$ is strictly
   decreasing on $(x_c, 1)$, and $Q_c = Q(x_c) > Q(1)$: the climate jumps discontinuously
   at both ends of a hysteresis loop of positive width $Q_c - Q(1)$.

The logarithmic edge-response mechanism and the vanishing of the hysteresis width in
the non-diffusive limit $D \to 0$ are explanatory remarks in the roadmap page and are not
part of this target statement.

Sources: G. R. North, *The small ice cap instability in diffusive climate models*,
Journal of the Atmospheric Sciences 41 (1984); R. T. Pierrehumbert, *Principles of
Planetary Climate*, Cambridge University Press (2010). -/
public theorem_wanted north_small_ice_cap_instability
    (A B D Ts a0 a1 : ℝ) (S Q : ℝ → ℝ)
    (hB : 0 < B) (hD : 0 < D) (ha1 : 0 < a1) (ha10 : a1 < a0) (hTA : 0 < Ts + A / B)
    (hS : ∀ n : ℕ, ContDiff ℝ n S) (hSpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < S x)
    (hSnorm : ∫ x in (0 : ℝ)..1, S x = 1)
    (hQ : ∀ xs ∈ Ioo (0 : ℝ) 1, ∀ w : ℝ → ℝ,
      IsNorthGreenResponse D B (fun x => S x * northCoalbedo a0 a1 xs x) xs w →
      Q xs = (Ts + A / B) / w xs) :
    (∀ xs ∈ Ioo (0 : ℝ) 1, ∃ w : ℝ → ℝ,
      IsNorthGreenResponse D B (fun x => S x * northCoalbedo a0 a1 xs x) xs w ∧
      0 < w xs ∧
      ∀ w' : ℝ → ℝ,
        IsNorthGreenResponse D B (fun x => S x * northCoalbedo a0 a1 xs x) xs w' →
        EqOn w w' (Ico 0 1)) ∧
    (∃ xc ∈ Ioo (0 : ℝ) 1, StrictAntiOn Q (Ioo xc 1)) ∧
    (∃ Q1 : ℝ,
      Tendsto Q (nhdsWithin 1 (Iio 1)) (nhds Q1) ∧
      (∀ wfree : ℝ → ℝ, IsNorthGreenResponse D B (fun x => a0 * S x) 1 wfree →
        Tendsto (fun x => (Ts + A / B) / wfree x) (nhdsWithin 1 (Iio 1)) (nhds Q1)) ∧
      ((∃ x ∈ Ioo (0 : ℝ) 1, 0 < deriv Q x) →
        ∃ xc ∈ Ioo (0 : ℝ) 1, IsLocalMax Q xc ∧
          (∀ y ∈ Ioo xc 1, ¬ IsLocalMax Q y) ∧
          StrictAntiOn Q (Ioo xc 1) ∧
          Q1 < Q xc))

/-! ## Milankovitch–Berger insolation -/

/-- **Keplerian star–planet distance.** At true longitude $\lambda$,
$r = a (1 - e^2) / (1 + e \cos(\lambda - \varpi))$. -/
def mbDistance (a e varpi lon : ℝ) : ℝ :=
  a * (1 - e ^ 2) / (1 + e * Real.cos (lon - varpi))

/-- **Solar declination.** The declination $\delta$ with
$\sin \delta = \sin \varepsilon \sin \lambda$. -/
def mbDeclination (eps lon : ℝ) : ℝ :=
  Real.arcsin (Real.sin eps * Real.sin lon)

/-- **Sunset hour angle.** The angle $h_0 \in [0, \pi]$ with
$\cos h_0 = -\tan \varphi \tan \delta$, clipped to $0$ in polar night and to $\pi$ in polar
day. -/
def mbSunsetHourAngle (phi δ : ℝ) : ℝ :=
  Real.arccos (max (-1) (min 1 (-(Real.tan phi * Real.tan δ))))

/-- **Daily insolation geometry factor.**
$\Psi(\varphi, \lambda) = h_0 \sin \varphi \sin \delta + \cos \varphi \cos \delta \sin h_0$,
with $\delta = \delta(\lambda)$ and $h_0 = h_0(\varphi, \delta)$. -/
def mbPsi (eps phi lon : ℝ) : ℝ :=
  mbSunsetHourAngle phi (mbDeclination eps lon) * Real.sin phi *
      Real.sin (mbDeclination eps lon) +
    Real.cos phi * Real.cos (mbDeclination eps lon) *
      Real.sin (mbSunsetHourAngle phi (mbDeclination eps lon))

/-- **Daily-mean top-of-atmosphere insolation.**
$Q_{\mathrm{day}}(\varphi, \lambda) = (S_0 / \pi) (a / r)^2 \Psi(\varphi, \lambda)$. -/
def mbDailyInsolation (S0 a e varpi eps phi lon : ℝ) : ℝ :=
  S0 / Real.pi * (a / mbDistance a e varpi lon) ^ 2 * mbPsi eps phi lon

/-- **Kepler's second law for the true longitude.** The true longitude $\lambda(t)$
satisfies $r^2 \, d\lambda/dt = 2\pi a^2 \sqrt{1 - e^2} / T_{\mathrm{yr}}$. -/
def IsKeplerLongitude (a e varpi Tyr : ℝ) (lon : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt lon
    (2 * Real.pi * a ^ 2 * Real.sqrt (1 - e ^ 2) /
      (Tyr * mbDistance a e varpi (lon t) ^ 2)) t

/-- **Milankovitch–Berger insolation theorem.**
For a spherical planet of radius $R > 0$ on a Keplerian orbit with semimajor axis
$a > 0$, eccentricity $e \in [0, 1)$, period $T_{\mathrm{yr}} > 0$, stellar flux $S_0 > 0$
at distance $a$, obliquity $\varepsilon \in [0, \pi/2)$, longitude of perihelion $\varpi$,
and true longitude $\lambda(t)$ obeying Kepler's second law:
1. (Annual mean.) For every latitude $\varphi \in (-\pi/2, \pi/2)$ and every starting
   time, the annual mean $T_{\mathrm{yr}}^{-1} \int Q_{\mathrm{day}} \, dt$ equals
   $S_0 / (2\pi^2 \sqrt{1 - e^2}) \int_0^{2\pi} \Psi(\varphi, \lambda) \, d\lambda$, which
   depends on the orbit only through $(1 - e^2)^{-1/2}$ and $\varepsilon$, not on $\varpi$.
2. (Equal energy over equal arcs.) The energy intercepted between times $t_1$ and $t_2$
   is $\pi R^2 S_0 T_{\mathrm{yr}} / (2\pi \sqrt{1 - e^2}) \, (\lambda(t_2) - \lambda(t_1))$;
   in particular the astronomical summer and winter half-years deliver equal totals,
   although their durations agree iff $e \sin \varpi = 0$.
3. (Caloric half-years.) The insolation received at latitude $\varphi$ during the summer
   half-year $0 \le \lambda \le \pi$ is
   $S_0 T_{\mathrm{yr}} / (2\pi^2 \sqrt{1 - e^2}) \int_0^\pi \Psi(\varphi, \lambda) \, d\lambda$,
   independent of $\varpi$; $\Psi(\varphi, \lambda + \pi) = \Psi(-\varphi, \lambda)$, so it
   equals the winter total of latitude $-\varphi$.

Sources: M. Milankovitch, *Kanon der Erdbestrahlung und seine Anwendung auf das
Eiszeitenproblem*, Royal Serbian Academy, Belgrade (1941); A. L. Berger, *Long-term
variations of daily insolation and Quaternary climatic changes*, Journal of the
Atmospheric Sciences 35 (1978); R. T. Pierrehumbert, *Principles of Planetary Climate*,
Cambridge University Press (2010). -/
public theorem_wanted milankovitch_berger_planetary_insolation
    (R a e Tyr S0 eps varpi : ℝ) (lon : ℝ → ℝ)
    (hR : 0 < R) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) (hT : 0 < Tyr)
    (hS0 : 0 < S0) (heps0 : 0 ≤ eps) (heps1 : eps < Real.pi / 2)
    (hlon : IsKeplerLongitude a e varpi Tyr lon) :
    (∀ phi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ∀ t0 : ℝ,
      1 / Tyr * ∫ t in t0..(t0 + Tyr), mbDailyInsolation S0 a e varpi eps phi (lon t) =
        S0 / (2 * Real.pi ^ 2 * Real.sqrt (1 - e ^ 2)) *
          ∫ l in (0 : ℝ)..(2 * Real.pi), mbPsi eps phi l) ∧
    (∀ t1 t2 : ℝ,
      ∫ t in t1..t2, Real.pi * R ^ 2 * S0 * (a / mbDistance a e varpi (lon t)) ^ 2 =
        Real.pi * R ^ 2 * S0 * Tyr / (2 * Real.pi * Real.sqrt (1 - e ^ 2)) *
          (lon t2 - lon t1)) ∧
    (∀ t0 t1 t2 : ℝ, lon t0 = 0 → lon t1 = Real.pi → lon t2 = 2 * Real.pi →
      (t1 - t0 = t2 - t1 ↔ e * Real.sin varpi = 0)) ∧
    (∀ phi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ∀ t0 t1 : ℝ,
      lon t0 = 0 → lon t1 = Real.pi →
      ∫ t in t0..t1, mbDailyInsolation S0 a e varpi eps phi (lon t) =
        S0 * Tyr / (2 * Real.pi ^ 2 * Real.sqrt (1 - e ^ 2)) *
          ∫ l in (0 : ℝ)..Real.pi, mbPsi eps phi l) ∧
    (∀ phi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ∀ l : ℝ,
      mbPsi eps phi (l + Real.pi) = mbPsi eps (-phi) l) ∧
    (∀ phi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ∫ l in (0 : ℝ)..Real.pi, mbPsi eps phi l =
        ∫ l in Real.pi..(2 * Real.pi), mbPsi eps (-phi) l)

/-! ## Chandrasekhar `H`-function and Ambartsumian invariance -/

/-- **Chandrasekhar's $H$-equation.** The predicate that $H$ is a continuous solution on
$[0, 1]$ of $H(\mu) = 1 + (\varpi_0 / 2) \, \mu H(\mu) \int_0^1 H(\mu') / (\mu + \mu') \, d\mu'$. -/
def IsChandrasekharH (ϖ0 : ℝ) (H : ℝ → ℝ) : Prop :=
  ContinuousOn H (Icc 0 1) ∧
  ∀ μ ∈ Icc (0 : ℝ) 1,
    H μ = 1 + ϖ0 / 2 * μ * H μ * ∫ μ' in (0 : ℝ)..1, H μ' / (μ + μ')

/-- **Ambartsumian's invariance relation.** For a scattering function $S(\mu, \mu_0)$ and
all $\mu, \mu_0 \in (0, 1]$,
$(1/\mu + 1/\mu_0) \, S(\mu, \mu_0) = \varpi_0 \, K_1(\mu) \, K_2(\mu_0)$, where
$K_1(\mu) = 1 + \tfrac{1}{2} \int_0^1 S(\mu, \mu') \, d\mu'/\mu'$ and
$K_2(\mu_0) = 1 + \tfrac{1}{2} \int_0^1 S(\mu'', \mu_0) \, d\mu''/\mu''$. -/
def IsAmbartsumianInvariant (ϖ0 : ℝ) (S : ℝ → ℝ → ℝ) : Prop :=
  ∀ μ ∈ Ioc (0 : ℝ) 1, ∀ μ0 ∈ Ioc (0 : ℝ) 1,
    (1 / μ + 1 / μ0) * S μ μ0 =
      ϖ0 * (1 + 1 / 2 * ∫ μ' in (0 : ℝ)..1, S μ μ' / μ') *
        (1 + 1 / 2 * ∫ μ'' in (0 : ℝ)..1, S μ'' μ0 / μ'')

/-- **Diffusely reflected intensity.**
$I(\mu; \mu_0) = (F / 4) \, \varpi_0 \mu_0 / (\mu + \mu_0) \, H(\mu) H(\mu_0)$, that is,
$F S(\mu, \mu_0) / (4 \mu)$. -/
def chReflectedIntensity (ϖ0 F : ℝ) (H : ℝ → ℝ) (μ μ0 : ℝ) : ℝ :=
  F / 4 * ϖ0 * μ0 / (μ + μ0) * H μ * H μ0

/-- **Plane albedo.** The reflected flux $2\pi \int_0^1 I(\mu; \mu_0) \, \mu \, d\mu$
divided by the incident flux $\pi F \mu_0$, that is,
$A_p(\mu_0) = (2 / (F \mu_0)) \int_0^1 I(\mu; \mu_0) \, \mu \, d\mu$. -/
def chPlaneAlbedo (ϖ0 F : ℝ) (H : ℝ → ℝ) (μ0 : ℝ) : ℝ :=
  2 / (F * μ0) * ∫ μ in (0 : ℝ)..1, chReflectedIntensity ϖ0 F H μ μ0 * μ

/-- **Chandrasekhar $H$-function and Ambartsumian invariance.**
For a semi-infinite homogeneous plane-parallel atmosphere with isotropic scattering and
single-scattering albedo $\varpi_0 \in (0, 1]$, illuminated with net flux $\pi F$
($F > 0$):
1. (Ambartsumian invariance implies the $H$-equation.) If a reciprocal (symmetric)
   scattering function $S$ satisfies Ambartsumian's invariance relation, then with
   $H(\mu) = 1 + \tfrac{1}{2} \int_0^1 S(\mu, \mu') \, d\mu'/\mu'$ one has
   $S(\mu, \mu_0) = \varpi_0 \mu \mu_0 / (\mu + \mu_0) \, H(\mu) H(\mu_0)$, and $H$ solves
   Chandrasekhar's equation on $(0, 1]$.
2. (Physical solution.) There is a unique continuous solution
   $H : [0, 1] \to [1, \infty)$ of Chandrasekhar's equation with
   $\int_0^1 H = (2 / \varpi_0)(1 - \sqrt{1 - \varpi_0})$; it is positive and increasing,
   and
   $\ln H(\mu) = -(\mu/\pi) \int_0^\infty \ln(1 - \varpi_0 \arctan t / t) \, dt / (1 + \mu^2 t^2)$.
3. (Albedos.) With
   $I(\mu; \mu_0) = (F/4) \, \varpi_0 \mu_0 / (\mu + \mu_0) \, H(\mu) H(\mu_0)$, the plane
   albedo is $A_p(\mu_0) = 1 - \sqrt{1 - \varpi_0} \, H(\mu_0)$ and the spherical (Bond)
   albedo is $A_B = 2 \int_0^1 A_p(\mu_0) \mu_0 \, d\mu_0$, which equals
   $1 - 2 \sqrt{1 - \varpi_0} \int_0^1 H(\mu) \mu \, d\mu$; in the conservative case
   $\varpi_0 = 1$, $A_p \equiv 1$ and $A_B = 1$.

Sources: V. A. Ambartsumian, *Diffuse reflection of light by a foggy medium*, Comptes
Rendus (Doklady) de l'Académie des Sciences de l'URSS 38 (1943); S. Chandrasekhar,
*Radiative Transfer*, Clarendon Press, Oxford (1950); R. T. Pierrehumbert, *Principles
of Planetary Climate*, Cambridge University Press (2010). -/
public theorem_wanted chandrasekhar_h_function_ambartsumian_invariance
    (ϖ0 F : ℝ) (hϖ0 : 0 < ϖ0) (hϖ1 : ϖ0 ≤ 1) (hF : 0 < F) :
    (∀ S : ℝ → ℝ → ℝ, (∀ μ μ0 : ℝ, S μ μ0 = S μ0 μ) → IsAmbartsumianInvariant ϖ0 S →
      (∀ μ ∈ Ioc (0 : ℝ) 1, ∀ μ0 ∈ Ioc (0 : ℝ) 1,
        S μ μ0 = ϖ0 * (μ * μ0 / (μ + μ0)) *
          (1 + 1 / 2 * ∫ μ' in (0 : ℝ)..1, S μ μ' / μ') *
          (1 + 1 / 2 * ∫ μ' in (0 : ℝ)..1, S μ0 μ' / μ')) ∧
      (∀ μ ∈ Ioc (0 : ℝ) 1,
        (1 + 1 / 2 * ∫ μ' in (0 : ℝ)..1, S μ μ' / μ') =
          1 + ϖ0 / 2 * μ * (1 + 1 / 2 * ∫ μ' in (0 : ℝ)..1, S μ μ' / μ') *
            ∫ ν in (0 : ℝ)..1, (1 + 1 / 2 * ∫ μ' in (0 : ℝ)..1, S ν μ' / μ') / (μ + ν))) ∧
    (∃ H : ℝ → ℝ,
      IsChandrasekharH ϖ0 H ∧
      ∫ μ in (0 : ℝ)..1, H μ = 2 / ϖ0 * (1 - Real.sqrt (1 - ϖ0)) ∧
      (∀ H' : ℝ → ℝ, IsChandrasekharH ϖ0 H' →
        ∫ μ in (0 : ℝ)..1, H' μ = 2 / ϖ0 * (1 - Real.sqrt (1 - ϖ0)) →
        EqOn H H' (Icc 0 1)) ∧
      (∀ μ ∈ Icc (0 : ℝ) 1, 1 ≤ H μ) ∧
      StrictMonoOn H (Icc 0 1) ∧
      (∀ μ ∈ Ioc (0 : ℝ) 1,
        Real.log (H μ) =
          -(μ / Real.pi) *
            ∫ t in Ioi (0 : ℝ),
              Real.log (1 - ϖ0 * Real.arctan t / t) / (1 + μ ^ 2 * t ^ 2)) ∧
      (∀ μ0 ∈ Ioc (0 : ℝ) 1,
        chPlaneAlbedo ϖ0 F H μ0 = 1 - Real.sqrt (1 - ϖ0) * H μ0) ∧
      2 * ∫ μ0 in (0 : ℝ)..1, chPlaneAlbedo ϖ0 F H μ0 * μ0 =
        1 - 2 * Real.sqrt (1 - ϖ0) * ∫ μ in (0 : ℝ)..1, H μ * μ ∧
      (ϖ0 = 1 →
        (∀ μ0 ∈ Ioc (0 : ℝ) 1, chPlaneAlbedo ϖ0 F H μ0 = 1) ∧
        2 * ∫ μ0 in (0 : ℝ)..1, chPlaneAlbedo ϖ0 F H μ0 * μ0 = 1))

end

end WantedExt.EarthScience.PaleoclimateIceCapsRadiativeScatteringWanted
