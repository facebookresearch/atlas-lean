# Reduced-mass isotope shift of hydrogenic lines

In a Coulomb-model hydrogenic atom every line's frequency is proportional to the reduced mass, so a deuterium line is blue-shifted from the hydrogen line by the ratio of reduced masses, and the measured shift determines the deuteron-to-proton mass ratio.

Let $m_e > 0$ be the electron mass and $M_H, M_D > 0$ the masses of two nuclei of equal charge. The reduced masses are $\mu_X = m_eM_X/(m_e + M_X)$. Model each atom by the [Rydberg formula for inverse transition wavelengths](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/wavelength-inv-eq-rydberg-wavenumber.md) with the particle mass $m$ replaced by $\mu_X$ and the same coupling $k \ne 0$, and let $\lambda_H$, $\lambda_D$ be the wavelengths of the same transition $n_2 \to n_1$ with $n_1 < n_2$.

**Theorem.**

1. $\dfrac{\lambda_D}{\lambda_H} = \dfrac{\mu_H}{\mu_D} = \dfrac{1 + m_e/M_D}{1 + m_e/M_H}$, independent of the transition.
2. If $M_D > M_H$ then $\lambda_D < \lambda_H$, and the fractional shift $\delta = (\lambda_H - \lambda_D)/\lambda_H$ satisfies $0 < \delta < \varepsilon/(1 + \varepsilon)$, where $\varepsilon = m_e/M_H$.
3. Conversely, given $\varepsilon > 0$ and a fractional shift $\delta$ with $0 < \delta < \varepsilon/(1 + \varepsilon)$, the unique $M_D > 0$ consistent with part 1 is

$$
\frac{M_D}{M_H} = \frac{\varepsilon}{\varepsilon - \delta(1 + \varepsilon)},
$$

which exceeds $1$.

The model keeps only the reduced-mass effect: fine structure, hyperfine structure and nuclear-size effects shift the lines too, but by much less. For the Balmer-alpha line, $\delta \approx 2.7 \times 10^{-4}$, a shift of about 0.18 nm.

## Expansion

The Rydberg frequency $R_\nu = m k^2/(2\hbar^2 h)$ is linear in the mass, so $1/\lambda_X$ is $\mu_X$ times a factor common to both atoms and nonzero for $n_1 \ne n_2$; dividing gives part 1, and $\mu_H/\mu_D$ simplifies to the displayed ratio. The function $M \mapsto 1 + m_e/M$ is strictly decreasing, giving part 2, with the bound the limit $M_D \to \infty$. Part 3 solves $1 - \delta = (1 + m_e/M_D)/(1 + \varepsilon)$ for $m_e/M_D = \varepsilon - \delta(1 + \varepsilon)$, positive exactly under the stated bound.

Statement prerequisites:

- [Rydberg formula for inverse transition wavelengths](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/wavelength-inv-eq-rydberg-wavenumber.md)

Proof prerequisites:

- [Rydberg formula for inverse transition wavelengths](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/wavelength-inv-eq-rydberg-wavenumber.md)

## Sources

- MIT Department of Physics, *Optical Spectroscopy of Hydrogenic Atoms* (Junior Lab lab guide), MIT OpenCourseWare 8.13–8.14, Fall 2016–Spring 2017, [course resource](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/resources/mit8_13-14f16-s17exp17/): the hydrogen–deuterium isotope shift of the Balmer lines and the deuteron-to-proton mass ratio derived from it.
- University of Oxford, Department of Physics, Physics Practical Course, *Lab Scripts* listing, [practical course page](https://www-teaching.physics.ox.ac.uk/practical_course/scripts/): OP32, isotope shift and fine structure in hydrogen.
- H. C. Urey, F. G. Brickwedde and G. M. Murphy, *A hydrogen isotope of mass 2 and its concentration*, Physical Review 40(1), 1–15 (1932), [doi:10.1103/PhysRev.40.1](https://doi.org/10.1103/PhysRev.40.1).
