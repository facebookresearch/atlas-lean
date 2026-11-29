# Gravitational radiation from an eccentric Keplerian binary

Averaged over one orbit, two point masses on a Keplerian ellipse of semimajor axis $a$ and eccentricity $e$ radiate energy and angular momentum at the circular-orbit rates multiplied by the Peters–Mathews enhancement factors $f(e) = (1 + \tfrac{73}{24}e^2 + \tfrac{37}{96}e^4)(1 - e^2)^{-7/2}$ and $g(e) = (1 + \tfrac78 e^2)(1 - e^2)^{-2}$.

Let $G, c > 0$, $m_1, m_2 > 0$, $M = m_1 + m_2$, $\mu = m_1 m_2 / M$, $a > 0$ and $0 \le e < 1$. Let $x(t)$ be the relative position on the Keplerian ellipse of semimajor axis $a$ and eccentricity $e$ in the plane $x_3 = 0$, with mean motion $n = \sqrt{GM/a^3}$ and period $P_b = 2\pi/n$, and let $I_{ij} = \mu\, x_i x_j$, with trace-free part $I^{\mathrm{TF}}_{ij}$. Assume the quadrupole formulas of linearized gravity for a slowly moving, weakly gravitating source,

$$
\frac{dE}{dt} = -\frac{G}{5c^5} \dddot{I}^{\mathrm{TF}}_{ij}\, \dddot{I}^{\mathrm{TF}}_{ij}, \qquad \frac{dL_i}{dt} = -\frac{2G}{5c^5}\, \epsilon_{ijk}\, \ddot{I}^{\mathrm{TF}}_{jl}\, \dddot{I}^{\mathrm{TF}}_{kl} ,
$$

and write $\langle\cdot\rangle$ for the time average over one period. Then:

1. The orbit-averaged luminosity is

    $$
    \Big\langle \frac{dE}{dt} \Big\rangle = -\frac{32}{5} \frac{G^4 \mu^2 M^3}{c^5 a^5}\, f(e), \qquad f(e) = \frac{1 + \frac{73}{24} e^2 + \frac{37}{96} e^4}{(1 - e^2)^{7/2}} .
    $$

2. *(Leading-order angular-momentum clause, pending source review.)* The target for the orbit-averaged angular-momentum loss is a vector along the orbital normal, with magnitude

    $$
    \Big| \Big\langle \frac{d\vec L}{dt} \Big\rangle \Big| = \frac{32}{5} \frac{G^{7/2} \mu^2 M^{5/2}}{c^5 a^{7/2}}\, g(e), \qquad g(e) = \frac{1 + \frac78 e^2}{(1 - e^2)^2} ,
    $$

    directed opposite to the orbital angular momentum.

3. $f(0) = g(0) = 1$, so at $e = 0$ both reduce to the [quadrupole luminosity of a circular binary](../binary-black-hole-coalescence/quadrupole-luminosity-of-a-circular-binary.md) and its angular-momentum loss. Both $f$ and $g$ are strictly increasing on $[0, 1)$ and tend to $\infty$ as $e \to 1$.

Since $\mu^2 M^3 = m_1^2 m_2^2 M$, part 1 is the formula $\tfrac{32}{5} G^4 m_1^2 m_2^2 (m_1 + m_2)\, f(e) / (c^5 a^5)$ of Peters and Mathews. For PSR B1913+16, $e \approx 0.617$ gives $f(e) \approx 11.86$.

## Depends on

- [Plane gravitational waves in linearized gravity](../plane-gravitational-waves-in-linearized-gravity.md): the linearized theory whose quadrupole formulas are assumed
- [Quadrupole luminosity of a circular binary](../binary-black-hole-coalescence/quadrupole-luminosity-of-a-circular-binary.md): the circular-orbit rates that part 3 identifies as the case $e = 0$

## Proof depends on

- [Quadrupole luminosity of a circular binary](../binary-black-hole-coalescence/quadrupole-luminosity-of-a-circular-binary.md): the circular luminosity and angular-momentum loss compared in part 3

## Expansion

This node is to be broken down, for the same reason as the circular case: the quadrupole formulas are hypotheses whose derivation needs linearized-gravity pages (the retarded solution in Lorenz gauge, the slow-motion expansion, the transverse-traceless projection and the Isaacson stress–energy). Given them, the proof is a computation: write $r = a(1 - e^2)/(1 + e\cos\varphi)$ and $\dot\varphi = \sqrt{GMa(1 - e^2)}/r^2$, differentiate $I_{ij}$ three times along the orbit as functions of $\varphi$, and average with $dt = d\varphi / \dot\varphi$; the averages reduce to integrals of polynomials in $\cos\varphi$ over $(1 + e\cos\varphi)^{k}$, which give the factors. Part 3 is immediate from the closed forms. For the leading angular-momentum flux, Arun et al. use $(4/5)c^2 M\nu^2 x^{7/2} H_N$ with $H_N=(8+7e_t^2)/(1-e_t^2)^2$. At Newtonian order set $e_t=e$, $x=GM/(c^2a)$ and $\nu=\mu/M$: this gives exactly the prefactor and $g(e)$ of part 2. Their flux is carried away by the radiation, so the orbital change has the opposite sign. Peters' thesis, Chapter V.B, Eqs. (5.32)–(5.33), gives the same factor as $k(e)$ with $c=1$. The energy enhancement in part 1 is from Peters and Mathews. As a consistency check only, not as a source, a direct numerical orbit average of the two quadrupole expressions at $e = 0$, $0.3$ and $0.617$ agrees with $f(e)$ and $g(e)$ to within $2 \times 10^{-4}$ relative error.

## Sources

- K. G. Arun, L. Blanchet, B. R. Iyer and S. Sinha, “Third post-Newtonian angular momentum flux and the secular evolution of orbital elements for inspiralling compact binaries in quasi-elliptical orbits”, *Physical Review D* 80 (2009), 124018. [doi:10.1103/PhysRevD.80.124018](https://doi.org/10.1103/PhysRevD.80.124018); [author version, arXiv:0908.3854v2](https://arxiv.org/abs/0908.3854v2), Eq. (2.1) and §IV, Eqs. (4.9)–(4.11a), p. 17, for the orbit-averaged radiated angular momentum at Newtonian order.
- P. C. Peters and J. Mathews, "Gravitational Radiation from Point Masses in a Keplerian Orbit", *Physical Review* 131 (1963), 435–440. [doi:10.1103/PhysRev.131.435](https://doi.org/10.1103/PhysRev.131.435)
- P. C. Peters, "Gravitational Radiation and the Motion of Two Point Masses", *Physical Review* 136 (1964), B1224–B1232. [doi:10.1103/PhysRev.136.B1224](https://doi.org/10.1103/PhysRev.136.B1224)
- P. C. Peters, *Gravitational Radiation and the Motion of Two Point Masses*, PhD thesis, California Institute of Technology, 1964, Chapter V.B ("Angular Momentum Radiation"), thesis page 99, eqs. (5.32) and (5.33) (the orbit-averaged angular-momentum loss and its enhancement factor). [doi:10.7907/RRA4-1W07](https://doi.org/10.7907/RRA4-1W07)
- K. S. Thorne, "Multipole expansions of gravitational radiation", *Reviews of Modern Physics* 52 (1980), 299–339. [doi:10.1103/RevModPhys.52.299](https://doi.org/10.1103/RevModPhys.52.299)
