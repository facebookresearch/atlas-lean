# Levi-Civita existence and Stokes expansion of small-amplitude periodic waves

For every wavenumber $k > 0$ in infinite depth, a unique local real-analytic branch of small-amplitude symmetric periodic Stokes waves bifurcates from the flat surface at the linear phase speed $c_0 = \sqrt{g/k}$, with phase speed increasing quadratically in the first-harmonic steepness.

**Theorem (Levi-Civita).** Let $g > 0$ and $k > 0$ in infinite depth ($h = +\infty$), and set $c_0 := \sqrt{g/k}$ and $\omega_0 := \sqrt{gk}$. There exist $\varepsilon_0 > 0$ and a locally unique real-analytic one-parameter family of $2\pi/k$-periodic symmetric Stokes waves $(\eta_\varepsilon, \psi_\varepsilon, c_\varepsilon)$ parameterized by the first-harmonic steepness $\varepsilon = k a \in (-\varepsilon_0, \varepsilon_0)$ solving the steady infinite-depth gravity water-wave equations, with $\eta_0 \equiv 0$, $\psi_0 \equiv 0$, $c_0 = \sqrt{g/k}$, and shift symmetry $\eta_{-\varepsilon}(\xi) = \eta_\varepsilon(\xi + \pi/k)$.

The convergent Stokes series in $\varepsilon = k a$ takes the exact form

$$
k \eta_\varepsilon(\xi) = \varepsilon \cos(k\xi) + \frac{1}{2}\varepsilon^2 \cos(2k\xi) + \frac{3}{8}\varepsilon^3 \cos(3k\xi) + O(\varepsilon^4),
$$

$$
c_\varepsilon = c_0 \left( 1 + \frac{1}{2}\varepsilon^2 + O(\varepsilon^4) \right), \qquad \omega_\varepsilon = k c_\varepsilon = \omega_0 \left( 1 + \frac{1}{2} \varepsilon^2 + O(\varepsilon^4) \right).
$$

In particular, finite-amplitude deep-water gravity waves travel strictly faster than infinitesimal waves of the same wavenumber, with positive Stokes frequency-shift coefficient $\frac{1}{2}\omega_0 k^2$.

## Depends on

- [Periodic traveling Stokes waves](periodic-traveling-stokes-waves.md)
- [Dispersion relation from the linearized free-surface conditions](../../../EarthScience/geophysical-fluid-dynamics/dispersion-of-surface-gravity-waves/dispersion-from-surface-conditions.md)

## Proof depends on

- [Periodic traveling Stokes waves](periodic-traveling-stokes-waves.md)
- [Dispersion relation from the linearized free-surface conditions](../../../EarthScience/geophysical-fluid-dynamics/dispersion-of-surface-gravity-waves/dispersion-from-surface-conditions.md)

## Sources

- T. Levi-Civita, *Détermination rigoureuse des ondes permanentes d'ampleur finie*, Math. Ann. 93 (1925), 264–314, [DOI:10.1007/bf01449965](https://doi.org/10.1007/bf01449965).
- G. B. Whitham, *Linear and Nonlinear Waves*, Wiley-Interscience (1974; repr. 1999), Chapter 13, Section 13.13, [DOI:10.1002/9781118032954](https://doi.org/10.1002/9781118032954).
