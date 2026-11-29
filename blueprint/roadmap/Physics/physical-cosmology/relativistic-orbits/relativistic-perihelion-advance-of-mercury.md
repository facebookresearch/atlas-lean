# Relativistic perihelion advance of Mercury: 42.98″ per Julian century

With JPL's solar gravitational parameter, Mercury's mean elements and the exact speed of light, the leading Schwarzschild term $6\pi GM_\odot/(c^2a(1-e^2))$ is $5.0187\times10^{-7}$ rad ($0.10352''$) per orbit and $42.98''$ per Julian century; this is the relativistic part of Mercury's perihelion advance, not the total.

**Inputs.** $GM_\odot = 1.32712440041279419\times10^{20}\ \mathrm{m^3\,s^{-2}}$; $c = 299\,792\,458$ m/s; $1\ \mathrm{au} = 149\,597\,870\,700$ m; Mercury's mean elements $a = 0.38709927$ au and $e = 0.20563593$; one Julian century is $36525$ days of $86400$ s.

**Computation.** With [the apsidal advance](leading-order-relativistic-apsidal-advance.md):

| Quantity | Value |
|---|---|
| $GM_\odot/c^2$ | $1476.625$ m |
| $a$ | $5.790923\times10^{10}$ m |
| $p = a(1-e^2)$ | $5.546047\times10^{10}$ m |
| $\mu = GM_\odot/(c^2p)$ | $2.6625\times10^{-8}$ |
| $6\pi\mu$ per orbit | $5.01866\times10^{-7}$ rad $= 0.103517''$ |
| period $2\pi\sqrt{a^3/GM_\odot}$ | $87.9695$ d |
| orbits per Julian century | $415.2009$ |
| advance per Julian century | $42.9805''$ |

The second-order term $\tfrac{3\pi}{2}(18+e^2)\mu^2$ adds about $5\times10^{-6}{}''$ per century, so the stated figure is limited by the model and the inputs, not by truncation. The value is a model prediction, not an exact one: it treats Mercury as a test particle in the Schwarzschild field of a spherical Sun and uses mean elements.

**Observed context.** Mercury's perihelion longitude, measured from the moving equinox, advances by about $5600''$ per century. About $5025''$ of this is the general precession of the equinoxes (a motion of the reference frame), and about $532''$ comes from Newtonian perturbations by the other planets, leaving a residual of about $43''$ per century; it is this residual that the computation above is compared with. The comparison is observational evidence, not part of the theorem.

## Depends on

- [Apsidal advance of a bound Schwarzschild orbit](leading-order-relativistic-apsidal-advance.md)

## Proof depends on

- [Apsidal advance of a bound Schwarzschild orbit](leading-order-relativistic-apsidal-advance.md)

## Expansion

Every entry is arithmetic on the inputs. Two cross-checks agree: Einstein's 1915 form $24\pi^3a^2/(T^2c^2(1-e^2))$ with $T$ from Kepler's third law equals $6\pi\mu$ to rounding, and the computed period matches the tabulated sidereal period $87.969$ d. The exact integral of the apsidal page, evaluated by quadrature at Mercury's $\mu$ and $e$, differs from the leading term by about $5\times10^{-6}{}''$ per century.

## Sources

- NASA Jet Propulsion Laboratory, Solar System Dynamics, Astrodynamic Parameters (heliocentric gravitational constant, astronomical unit, Julian century): [ssd.jpl.nasa.gov/astro_par.html](https://ssd.jpl.nasa.gov/astro_par.html).
- NASA Jet Propulsion Laboratory, Solar System Dynamics, Approximate Positions of the Planets, Table 1 (mean elements valid 1800–2050): [ssd.jpl.nasa.gov/planets/approx_pos.html](https://ssd.jpl.nasa.gov/planets/approx_pos.html).
- G. M. Clemence, The Relativity Effect in Planetary Motions, *Reviews of Modern Physics* 19 (1947) 361–364, [doi:10.1103/RevModPhys.19.361](https://doi.org/10.1103/RevModPhys.19.361).
- C. M. Will, The Confrontation between General Relativity and Experiment, *Living Reviews in Relativity* 17 (2014) 4, [doi:10.12942/lrr-2014-4](https://doi.org/10.12942/lrr-2014-4).
- A. Einstein, Erklärung der Perihelbewegung des Merkur aus der allgemeinen Relativitätstheorie, *Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften* (Berlin), 1915, 831–839.
