# Saddle-node bifurcation in the allelopathic phytoplankton model

This page concerns a planar competition model of a toxin-producing and a non-toxic phytoplankton species with a fear effect. It asks how two coexistence equilibria appear or disappear as the toxin release rate varies.

**Model.** A toxin-producing phytoplankton species $x$ competes with a non-toxic species $y$. The non-toxic species' growth is reduced by fear of the toxic one (factor $1/(1+kx)$) and by allelopathic toxin release (term $mxy$). In nondimensional form, with all parameters positive,

$$\frac{dx}{dt} = bx(1 - x - cy), \qquad \frac{dy}{dt} = y\Big(\frac{1}{1+kx} - y - ax - mxy\Big),$$

where $c$ and $a$ are interspecific competition coefficients, $k$ the fear level and $m$ the toxin release rate. Boundary equilibria are $E_0 = (0,0)$, $E_1 = (1,0)$ and $E_2 = (0,1)$. Let $k^* = 1/a - 1$ (so $y$ can invade $E_1$ iff $k < k^*$, i.e. $\frac{1}{1+k} > a$) and note $x$ can invade $E_2$ iff $c < 1$.

**Interior equilibria.** The positive equilibria are the points $(x, (1-x)/c)$ with $x \in (0,1)$ a root of the cubic

$$P(x) = (1+kx)\big(1 - x + acx + mx(1-x)\big) - c.$$

**Theorem.** Let $E \in (0,1)$, $0 < k < k^*$, $c > 1$ and $c \ne \dfrac{E^3k^3 + 3E^2k^2 + 3Ek + 1}{3E^2k^2 + 3Ek + 1}$, and set

$$m_{SN} = \frac{-E^2k^2 + 2Eck - 2Ek + c - 1}{E^2(E^2k^2 + 2Ek + 1)},$$

$$a_1 = \frac{E^4k^2 - 2E^3k^2 + 2E^3k + 3E^2ck + E^2k^2 - 4E^2k - 2Eck + E^2 + 2Ec + 2Ek - 2E - c + 1}{cE^2(E^2k^2 + 2Ek + 1)},$$

the values at which $P$ and $P'$ both vanish at $x = E$. If $a = a_1$ and $m_{SN} > m_1 = 1 - ac - k$, then, with $m$ as parameter, the system undergoes a saddle-node bifurcation of interior equilibria at $E_{3*} = (E, (1-E)/c)$ when $m = m_{SN}$.

## Depends on

- [Positive equilibria of the allelopathic phytoplankton model](positive-equilibria-of-the-allelopathic-phytoplankton-model.md)

## Proof depends on

- [Positive equilibria of the allelopathic phytoplankton model](positive-equilibria-of-the-allelopathic-phytoplankton-model.md)

## Sources

- Shangming Chen, Fengde Chen, Vaibhava Srivastava and Rana D. Parshad, "Dynamical Analysis of an Allelopathic Phytoplankton Model with Fear Effect", Qualitative Theory of Dynamical Systems 23 (2024), 189, <https://doi.org/10.1007/s12346-024-01047-3>; numbering as in arXiv:2309.08383: the nondimensional model (6), the cubic (20) and Theorem 10 (Section 6).
