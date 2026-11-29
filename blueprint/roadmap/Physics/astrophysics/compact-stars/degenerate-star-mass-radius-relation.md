# Mass–radius relation of non-relativistic degenerate stars

A star supported by a zero-temperature, non-relativistic degenerate Fermi gas is an $n = 3/2$ polytrope, so in this model its radius shrinks as $M^{-1/3}$ and $MR^3$ is fixed by fundamental constants and the composition.

Let fermions of mass $m_f > 0$ with spin degeneracy $2$ form a zero-temperature ideal gas of number density $n_f = \rho/m_\rho$, where $m_\rho > 0$ is the mass carried per fermion ($m_\rho = \mu_em_u$ for electrons in a white dwarf; $m_\rho = m_f = m_n$ for a pure neutron gas). In the non-relativistic limit the pressure is

$$
P = \frac{(3\pi^2)^{2/3}\hbar^2}{5m_f}\,n_f^{5/3} = K_{\mathrm{NR}}\,\rho^{5/3}, \qquad K_{\mathrm{NR}} = \frac{(3\pi^2)^{2/3}\hbar^2}{5m_f\,m_\rho^{5/3}}.
$$

**Theorem.** A Newtonian hydrostatic star with this equation of state is the polytrope of index $3/2$, and by the [polytropic mass–radius relation](../stellar-structure/polytrope-mass-radius-relation.md)

$$
R = \frac{K_{\mathrm{NR}}}{N_{3/2}\,G}\,M^{-1/3}, \qquad MR^3 = \Big(\frac{K_{\mathrm{NR}}}{N_{3/2}\,G}\Big)^3,
$$

where $N_{3/2} = \frac{(4\pi)^{2/3}}{5/2}\,\omega_{3/2}^{-1/3}\,\xi_1^{-1}$ is built from the $n = 3/2$ Lane–Emden constants ($\xi_1 \approx 3.65375$, $\omega_{3/2} \approx 2.71406$, $N_{3/2} \approx 0.42422$).

With $\mu_e = 2$ this gives about $10\,500$ km for $0.6\,M_\odot$ and $8\,900$ km for $1.0\,M_\odot$. The model fails as the mass grows: the central Fermi momentum rises with $M$, the electrons become relativistic, and the relation turns over to the [Chandrasekhar mass](chandrasekhar-mass.md). The same formula with neutrons gives about $13.5$ km at $1.4\,M_\odot$, a Newtonian estimate only.

## Depends on

- [Mass–radius relation of polytropes](../stellar-structure/polytrope-mass-radius-relation.md)

## Proof depends on

- [Mass–radius relation of polytropes](../stellar-structure/polytrope-mass-radius-relation.md)

## Expansion

The non-relativistic pressure is $P = \frac13\int_0^{p_F}(p/m_f)\,p\,\frac{8\pi p^2}{h^3}\,dp = \frac{8\pi p_F^5}{15m_fh^3}$ with $p_F = \hbar(3\pi^2n_f)^{1/3}$, which gives $K_{\mathrm{NR}}$. Then $P = K\rho^{1 + 1/n}$ with $n = 3/2$, and the mass–radius relation with $(n - 1)/n = 1/3$ and $(3 - n)/n = 1$ reads $K = N_{3/2}GM^{1/3}R$.

## Sources

- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 1–4](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf), Eq. (3.35), Eq. (4.20) and Table 4.1.
- MIT OpenCourseWare, 8.284 *Modern Astrophysics*, Spring 2006, [course page](https://ocw.mit.edu/courses/8-284-modern-astrophysics-spring-2006/pages/syllabus/): collapsed stars (white dwarfs, neutron stars) in the course description.
