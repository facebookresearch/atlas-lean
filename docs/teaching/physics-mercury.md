# Mercury's perihelion and the bending of light

This page follows two classic tests of general relativity through the graph: the relativistic advance of Mercury's perihelion and the deflection of starlight by the Sun. All five pages are planned (no Lean declaration yet); two still need prerequisite pages and are marked as such.

## Pages

| Page | Kind | Status |
|---|---|---|
| [Orbit equation for timelike geodesics in the Schwarzschild exterior](../../blueprint/roadmap/Physics/physical-cosmology/relativistic-orbits/timelike-orbit-equation-in-the-schwarzschild-field.md) | theorem | planned, still to expand |
| [Apsidal advance of a bound Schwarzschild orbit](../../blueprint/roadmap/Physics/physical-cosmology/relativistic-orbits/leading-order-relativistic-apsidal-advance.md) | theorem | planned |
| [Relativistic perihelion advance of Mercury: 42.98″ per Julian century](../../blueprint/roadmap/Physics/physical-cosmology/relativistic-orbits/relativistic-perihelion-advance-of-mercury.md) | lemma | planned |
| [Deflection of light by a spherical mass](../../blueprint/roadmap/Physics/physical-cosmology/relativistic-orbits/light-deflection-by-a-spherical-mass.md) | theorem | planned, still to expand |
| [Einstein's 1911 and 1915 values for light deflection at the solar limb](../../blueprint/roadmap/Physics/physical-cosmology/relativistic-orbits/einstein-1911-and-1915-solar-light-deflection-values.md) | lemma | planned |

They build on the [Schwarzschild metric](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/schwarzschild-metric.md) and on [proper time and freely falling test particles](../../blueprint/roadmap/Physics/physical-cosmology/general-relativity-foundations/geodesic-motion-proper-time.md).

## Mercury

The orbit equation $u''+u = M/L^2+3Mu^2$ ($u = 1/r$, $G = c = 1$) adds one term to the Newtonian conic. For a bound, noncircular Schwarzschild orbit with semi-latus rectum $p$, eccentricity $0<e<1$ and $2(M/p)(3+e)<1$, the angle swept in the direction of motion between successive perihelia is exactly $\Phi = 2\int_0^\pi(1-2\mu(3+e\cos\chi))^{-1/2}d\chi$ with $\mu = M/p$, which gives the leading advance $6\pi GM/(c^2a(1-e^2))$ per orbit.

| Input or result | Value | Source |
|---|---|---|
| $GM_\odot$ | $1.32712440041279419\times10^{20}$ m³ s⁻² | [JPL astrodynamic parameters](https://ssd.jpl.nasa.gov/astro_par.html) |
| $a$, $e$ (Mercury) | $0.38709927$ au, $0.20563593$ | [JPL approximate elements, Table 1](https://ssd.jpl.nasa.gov/planets/approx_pos.html) |
| advance per orbit | $5.01866\times10^{-7}$ rad $= 0.10352''$ | computed |
| orbits per Julian century | $415.2009$ | computed (period $87.9695$ d) |
| advance per Julian century | $42.98''$ | computed |

This is the relativistic part only. Measured from the moving equinox, Mercury's perihelion advances by about $5600''$ per century: about $5025''$ is the precession of the equinoxes and about $532''$ comes from the other planets, leaving about $43''$ ([Clemence 1947](https://doi.org/10.1103/RevModPhys.19.361); [Will 2014](https://doi.org/10.12942/lrr-2014-4)). The agreement is evidence, not a theorem, and the leading-order value is a model prediction (a test particle, a spherical Sun and JPL’s fitted J2000 Keplerian elements), not an exact one.

## Light bending

A light ray obeys $u''+u = 3Mu^2$ and is deflected by $\alpha = 4GM/(c^2b)$ at first order in $GM/(c^2b)$. In the parametrized post-Newtonian form $\alpha = 2(1+\gamma)GM/(c^2b)$ with $\gamma = 1$ in general relativity: half comes from the time part of the metric, which is all that Einstein's 1911 equivalence-principle argument used, and half from spatial curvature. That split depends on the coordinates; the total does not.

| | Formula | Printed by Einstein | Modern value, $b = R_\odot$ |
|---|---|---|---|
| 1911 estimate | $2GM/(c^2b)$ | $0.83''$ ([1911](https://doi.org/10.1002/andp.19113401005)) | $0.8756''$ |
| 1915 general relativity | $4GM/(c^2b)$ | $1.7''$ ([1915 perihelion paper, p. 834](https://archive.org/details/sitzungsberichte1915deut/page/834)) | $1.7512''$ |

The modern values use the IAU 2015 nominal radius $R_\odot = 6.957\times10^8$ m ([Prša et al. 2016](https://doi.org/10.3847/0004-6256/152/2/41)) and a ray passing outside the Sun. The 1919 eclipse results ([Dyson, Eddington and Davidson 1920](https://doi.org/10.1098/rsta.1920.0009)) favoured the full value but carried large uncertainties ([Earman and Glymour 1980](https://doi.org/10.2307/27757471)); like later radio measurements, they are evidence for the formula, not part of it. Solar deflection is a different statement from galaxy and cluster lensing, which integrates the same first-order law over an extended mass.

## Reproducing the numbers

```python
import math
GM, c, au = 1.32712440041279419e20, 299792458.0, 149597870700.0
a, e = 0.38709927 * au, 0.20563593
m = GM / c**2                                  # 1476.625 m
dphi = 6 * math.pi * m / (a * (1 - e**2))      # rad per orbit
T = 2 * math.pi * math.sqrt(a**3 / GM)         # s
arcsec = math.pi / 648000
print(dphi * 36525 * 86400 / T / arcsec)       # 42.98
R = 6.957e8
print(2 * m / R / arcsec, 4 * m / R / arcsec)  # 0.8756, 1.7512
```

Independent checks: eliminating $GM_\odot$ with Kepler’s third law gives $24\pi^3a^2/(T^2c^2(1-e^2))$, the same per-orbit angle; the exact apsidal integral agrees with direct quadrature of the orbit equation to better than $10^{-8}$; and quadrature of the exact deflection integral confirms the second-order coefficient $15\pi/4$.

## Related existing material

Newtonian orbits are covered by [two-body orbits and the vis-viva equation](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/README.md), [Kepler's third law for circular orbits](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/kepler-s-third-law-for-circular-orbits/kepler-third-law.md), Physlib's [vis-viva equation](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/OrbitalMechanics/VisViva.lean) and the [Kepler-equation module](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/Hohmann/Dynamics/KeplerClock.lean). Physlib's [Schwarzschild interior of an incompressible sphere](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/Relativity/General/Schwarzschild/IncompressibleSphere.lean) concerns the stellar interior, not orbits. The [point-mass lens](../../blueprint/roadmap/Physics/astrophysics/gravitational-lensing/point-mass-lens.md) uses the weak-field deflection to locate and magnify images. The solar calculation here asks a different question: how far does a single ray turn at a specified impact parameter?
