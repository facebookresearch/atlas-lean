# Positive equilibria of allelopathic fear model

This page concerns the coexistence equilibria of an allelopathic phytoplankton competition model with a fear effect: where they lie and how many there are when each species can invade the other's single-species equilibrium.

**Model.** A toxin-producing phytoplankton species $x$ competes with a non-toxic species $y$. The non-toxic species' growth is reduced by fear of the toxic one (factor $1/(1+kx)$) and by allelopathic toxin release (term $mxy$). In nondimensional form, with all parameters positive,

$$\frac{dx}{dt} = bx(1 - x - cy), \qquad \frac{dy}{dt} = y\Big(\frac{1}{1+kx} - y - ax - mxy\Big),$$

where $b$ is the ratio of the intrinsic growth rate of $x$ to that of $y$, $c$ and $a$ are interspecific competition coefficients, $k$ the fear level and $m$ the toxin release rate. A positive equilibrium is an equilibrium with $x > 0$ and $y > 0$. Let $k^* = 1/a - 1$ (so $y$ can invade the equilibrium $(1,0)$ iff $k < k^*$, i.e. $\frac{1}{1+k} > a$) and note $x$ can invade the equilibrium $(0,1)$ iff $c < 1$. In the case $0 < c < 1$ and $0 < k < k^*$, the symbol $E_{2*}$ denotes the positive equilibrium of the system, the source's name for its stable coexistence equilibrium.

**Theorem.** The positive equilibria are the points $(x, (1-x)/c)$ with $x \in (0,1)$ a root of the cubic $P(x) = (1+kx)\big(1 - x + acx + mx(1-x)\big) - c$; for $0 < c < 1$ and $0 < k < k^*$ there is exactly one, $E_{2*}$.

## Expansion

The interior nullcline intersection reduces to a cubic-type equation in $x$. The source also tabulates, with $m_1 = 1 - ac - k$ and $m_2 = (2ack + ac - k - 1)/(1+k)$, when there are zero, one or two positive equilibria ($E_{1*}$ a saddle and $E_{2*}$ a stable node, merging into a saddle-node $E_{3*}$). This is not part of this statement.

## Sources

- Shangming Chen, Fengde Chen, Vaibhava Srivastava and Rana D. Parshad, "Dynamical Analysis of an Allelopathic Phytoplankton Model with Fear Effect", Qualitative Theory of Dynamical Systems 23 (2024), 189, <https://doi.org/10.1007/s12346-024-01047-3>; numbering as in arXiv:2309.08383: Theorem 5 (Section 4).
