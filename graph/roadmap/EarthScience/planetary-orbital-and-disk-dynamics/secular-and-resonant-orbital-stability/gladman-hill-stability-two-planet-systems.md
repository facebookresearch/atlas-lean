# Gladman's Hill-stability theorem for two-planet systems

Two planets on initially circular coplanar orbits can never undergo a close encounter if their separation exceeds about $2\sqrt{3}$ mutual Hill radii.

Consider the three-body problem with a star of mass $m_0$ and planets of masses $m_1,m_2$, with total barycentric energy $h<0$ and total angular momentum of magnitude $c>0$. Let $M=m_0+m_1+m_2$.

1. (Marchal–Bozis) The product $c^2h$ is conserved, and the set of configurations accessible to the motion is contained in the region allowed by the Sundman inequality for this value of $c^2h$. Let $(c^2h)_{\mathrm{crit}}$ be the value of $c^2h$ at the collinear Euler relative equilibrium in which $m_1$ lies between $m_0$ and $m_2$. If $c^2h<(c^2h)_{\mathrm{crit}}$, this region is disconnected, and a motion starting in the component in which $m_2$ is the outermost body remains there forever. The system is then Hill stable: $m_1$ and $m_2$ never undergo a close encounter and the ordering of their distances from the star never changes.

2. (Gladman) Let $\mu_i=m_i/m_0$, and suppose the planets start on circular coplanar orbits of radii $a_1$ and $a_2=a_1+\Delta$ with $\Delta>0$. Define the mutual Hill radius

    $$
    R_{H,m}=\left(\frac{m_1+m_2}{3m_0}\right)^{1/3}\frac{a_1+a_2}{2}.
    $$

    The Hill-stability condition of part 1 is satisfied if and only if $\Delta$ exceeds a critical separation $\Delta_{\mathrm{crit}}$ with

    $$
    \frac{\Delta_{\mathrm{crit}}}{a_1}=2\cdot3^{1/6}(\mu_1+\mu_2)^{1/3}+O\left((\mu_1+\mu_2)^{2/3}\right)\quad\text{as}\quad\mu_1+\mu_2\to0
    $$

    with the ratio $\mu_1/\mu_2$ fixed. To leading order the criterion is $\Delta>2\sqrt{3}\,R_{H,m}\approx3.46\,R_{H,m}$.

## Depends on

- [Vis-viva equation](../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md)
- [Jacobi constant of the rotating equations](../../../Physics/classical-mechanics/gravitation-and-orbits/restricted-three-body-problem-and-thrust-only-re/jacobi-constant-eq-of-rotating-equations.md)

## Proof depends on

- [Vis-viva equation](../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md)

## Sources

- C. Marchal and G. Bozis, Hill stability and distance curves for the general three-body problem, *Celestial Mechanics* 26 (1982), no. 3, pp. 311-333, [DOI:10.1007/bf01230725](https://doi.org/10.1007/bf01230725), credited for the Hill-stability criterion of part 1, as presented in S. Tremaine, *Dynamics of Planetary Systems*, Princeton Series in Astrophysics, Princeton University Press (2023), Section 3.5 (Stability of two-planet systems), pp. 197-204 (not read; unverified).
- B. Gladman, Dynamics of systems of two close planets, *Icarus* 106 (1993), no. 1, pp. 247-263, [DOI:10.1006/icar.1993.1169](https://doi.org/10.1006/icar.1993.1169), credited for the critical separation of part 2, as presented in S. Tremaine, *Dynamics of Planetary Systems*, Princeton Series in Astrophysics, Princeton University Press (2023), Section 3.5 (Stability of two-planet systems), pp. 197-204 (not read; unverified).
