# Doppler-broadened line profile

If the line-of-sight velocities of emitting or absorbing atoms are Maxwell–Boltzmann distributed, the first-order Doppler shift spreads a sharp line at $\nu_0$ into a Gaussian profile with full width at half maximum $(\nu_0/c)\sqrt{8k_BT\ln 2/M}$.

Let atoms of mass $M > 0$ in a gas at temperature $T > 0$ have line-of-sight velocity component $v$ distributed as the centred normal law with variance $k_BT/M$ (the one-dimensional Maxwell–Boltzmann law). An atom with velocity component $v$ interacts with light of frequency $\nu = \nu_0(1 + v/c)$ (first-order Doppler shift, $|v| \ll c$), where $\nu_0 > 0$ is the rest-frame transition frequency and $c > 0$ the speed of light.

**Theorem.** Under these hypotheses $\nu$ is normally distributed with mean $\nu_0$ and standard deviation

$$
\sigma_\nu = \frac{\nu_0}{c}\sqrt{\frac{k_BT}{M}},
$$

so the line profile is proportional to $\exp\!\big(-(\nu - \nu_0)^2/(2\sigma_\nu^2)\big)$ and its full width at half maximum is

$$
\Delta\nu_D = 2\sqrt{2\ln 2}\,\sigma_\nu = \frac{\nu_0}{c}\sqrt{\frac{8k_BT\ln 2}{M}}.
$$

With $M = A\,m_u$ for atomic mass $A$ in unified atomic mass units, $\Delta\nu_D \approx 7.16 \times 10^{-7}\,\nu_0\sqrt{T/A}$ with $T$ in kelvin. The width scales as $\sqrt{T/M}$ and linearly in $\nu_0$; natural, pressure and transit-time broadening, and the second-order Doppler shift, are neglected.

## Depends on

None.

## Proof depends on

None.

## Expansion

$\nu$ is an affine image $\nu_0 + (\nu_0/c)v$ of a centred normal variable, hence normal with the stated mean and standard deviation. A Gaussian falls to half its peak at $|\nu - \nu_0| = \sigma_\nu\sqrt{2\ln 2}$, which gives the width. The numerical coefficient is $\sqrt{8k_B\ln 2/(m_uc^2)} \approx 7.16 \times 10^{-7}\,\mathrm{K}^{-1/2}$. The velocity-component law is the marginal of the Maxwell–Boltzmann distribution, whose speed density is [the Maxwell–Boltzmann speed distribution](../../../Chemistry/chemical-thermodynamics/kinetic-theory-of-gases/mb-speed.md).

## Sources

- MIT Department of Physics, *Doppler-Free Spectroscopy* (Junior Lab lab guide), MIT OpenCourseWare 8.13–8.14, Fall 2016–Spring 2017, [course resource](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/resources/mit8_13-14f16-s17exp48/), Eq. (1) and the worked rubidium example.
- University of Oxford, Department of Physics, Physics Practical Course, *Lab Scripts* listing, [practical course page](https://www-teaching.physics.ox.ac.uk/practical_course/scripts/): OP30, laser spectroscopy of rubidium.
