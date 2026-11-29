# Quadrupole luminosity of a circular binary

Two point masses on a circular Newtonian orbit radiate gravitational waves at twice the orbital frequency. By the quadrupole formula their luminosity is $\tfrac{32}{5}\, G^4 \mu^2 M^3/(c^5 a^5)$, and they lose angular momentum at the rate $L/\Omega$.

Let $G, c > 0$, $m_1, m_2 > 0$, $M = m_1 + m_2$, $\mu = m_1 m_2/M$, and let the [chirp mass](chirp-mass-of-a-binary.md) be $\mathcal{M}$. Consider the relative orbit $x(t) = a(\cos\Omega t, \sin\Omega t, 0)$ with separation $a > 0$ and Kepler frequency $\Omega = \sqrt{GM/a^3}$, and its mass quadrupole $I_{ij}(t) = \mu\, x_i(t) x_j(t)$, with trace-free part $I^{\mathrm{TF}}_{ij} = I_{ij} - \tfrac13 \delta_{ij} I_{kk}$. Assume the quadrupole formula of linearized gravity for a slowly moving, weakly gravitating source,

$$
L = \frac{G}{5c^5} \Big\langle \dddot{I}^{\mathrm{TF}}_{ij}\, \dddot{I}^{\mathrm{TF}}_{ij} \Big\rangle, \qquad \frac{dJ_i}{dt} = -\frac{2G}{5c^5}\, \epsilon_{ijk} \Big\langle \ddot{I}^{\mathrm{TF}}_{jl}\, \dddot{I}^{\mathrm{TF}}_{kl} \Big\rangle ,
$$

where $\langle\cdot\rangle$ is the average over an orbital period. Then:

1. $I^{\mathrm{TF}}_{ij}(t)$ is a constant plus a term oscillating at angular frequency $2\Omega$ only, so the waves have angular frequency $\omega_{\mathrm{gw}} = 2\Omega$.
2. The luminosity is

    $$
    L = \frac{32}{5} \frac{G^4 \mu^2 M^3}{c^5 a^5} = \frac{32}{5} \frac{c^5}{G} \Big(\frac{G \mathcal{M}\, \Omega}{c^3}\Big)^{10/3} .
    $$

3. The angular momentum is lost along the orbital axis at the rate $|dJ/dt| = L/\Omega$.

## Depends on

- [Chirp mass of a binary](chirp-mass-of-a-binary.md): the mass combination in the second form of the luminosity
- [Plane gravitational waves in linearized gravity](../plane-gravitational-waves-in-linearized-gravity.md): the linearized theory whose quadrupole formula is assumed

## Proof depends on

- [Chirp mass of a binary](chirp-mass-of-a-binary.md): the identity $\mathcal{M}^{10/3} = \mu^2 M^{4/3}$

## Expansion

This node is to be broken down. Given the quadrupole formula, the computation is elementary: $I_{xx} = \tfrac12 \mu a^2(1 + \cos 2\Omega t)$, $I_{yy} = \tfrac12 \mu a^2(1 - \cos 2\Omega t)$, $I_{xy} = \tfrac12 \mu a^2 \sin 2\Omega t$, whose third derivatives give $\dddot{I}_{ij}\dddot{I}_{ij} = 32 \mu^2 a^4 \Omega^6$; the trace part is constant. Substituting $\Omega^2 = GM/a^3$ gives the first form and $a^5 = (GM)^{5/3}\Omega^{-10/3}$ the second. Part 3 follows the same way, and $L = \Omega\, |dJ/dt|$ holds for any rigidly rotating source. The prerequisites a good expansion adds as pages are the derivation of the quadrupole formula itself: the retarded solution of the linearized field equations in Lorenz gauge, the slow-motion expansion of the source integral, the transverse-traceless projection at large distance, and the Isaacson effective stress–energy of the radiation, whose flux through a large sphere is $L$.

## Sources

- P. C. Peters and J. Mathews, "Gravitational Radiation from Point Masses in a Keplerian Orbit", *Physical Review* 131 (1963), 435–440. [doi:10.1103/PhysRev.131.435](https://doi.org/10.1103/PhysRev.131.435)
- P. C. Peters, "Gravitational Radiation and the Motion of Two Point Masses", *Physical Review* 136 (1964), B1224–B1232. [doi:10.1103/PhysRev.136.B1224](https://doi.org/10.1103/PhysRev.136.B1224)
- R. A. Isaacson, "Gravitational Radiation in the Limit of High Frequency. I. The Linear Approximation and Geometrical Optics", *Physical Review* 166 (1968), 1263–1271. [doi:10.1103/PhysRev.166.1263](https://doi.org/10.1103/PhysRev.166.1263)
- K. S. Thorne, "Multipole expansions of gravitational radiation", *Reviews of Modern Physics* 52 (1980), 299–339. [doi:10.1103/RevModPhys.52.299](https://doi.org/10.1103/RevModPhys.52.299)
