# Global stability of coexistence with fear

This page concerns the long-term outcome of an allelopathic phytoplankton competition model with a fear effect when each species can invade the other's single-species equilibrium: whether all solutions with both species present approach the coexistence state.

**Model.** A toxin-producing phytoplankton species $x$ competes with a non-toxic species $y$. The non-toxic species' growth is reduced by fear of the toxic one (factor $1/(1+kx)$) and by allelopathic toxin release (term $mxy$). In nondimensional form, with all parameters positive,

$$\frac{dx}{dt} = bx(1 - x - cy), \qquad \frac{dy}{dt} = y\Big(\frac{1}{1+kx} - y - ax - mxy\Big),$$

where $b$ is the ratio of the intrinsic growth rate of $x$ to that of $y$, $c$ and $a$ are interspecific competition coefficients, $k$ the fear level and $m$ the toxin release rate. Let $k^* = 1/a - 1$ (so $y$ can invade the equilibrium $(1,0)$ iff $k < k^*$, i.e. $\frac{1}{1+k} > a$) and note $x$ can invade the equilibrium $(0,1)$ iff $c < 1$. For $0 < c < 1$ and $0 < k < k^*$, $E_{2*}$ denotes the positive equilibrium, the point $(x, (1-x)/c)$ with $x \in (0,1)$ the root of $P(x) = (1+kx)\big(1 - x + acx + mx(1-x)\big) - c$ (see [Positive equilibria of allelopathic fear model](positive-equilibria-of-allelopathic-fear-model.md)).

**Theorem.** For the system above, the positive equilibrium $E_{2*}$ is globally asymptotically stable when $0 < c < 1$ and $0 < k < k^*$.

## Expansion

The Dulac function $1/(xy)$ excludes periodic orbits, so permanence plus a unique locally stable interior equilibrium gives global stability.

## Proof depends on

- [No limit cycles in allelopathic fear model](no-limit-cycles-in-allelopathic-fear-model.md), for the absence of limit cycles in the open positive quadrant
- [Positive equilibria of allelopathic fear model](positive-equilibria-of-allelopathic-fear-model.md), for the unique positive equilibrium $E_{2*}$ when $0 < c < 1$ and $0 < k < k^*$
- [Boundary equilibria of allelopathic fear model](boundary-equilibria-of-allelopathic-fear-model.md), for the instability of the boundary equilibria when $0 < c < 1$ and $0 < k < k^*$

## Sources

- Shangming Chen, Fengde Chen, Vaibhava Srivastava and Rana D. Parshad, "Dynamical Analysis of an Allelopathic Phytoplankton Model with Fear Effect", Qualitative Theory of Dynamical Systems 23 (2024), 189, <https://doi.org/10.1007/s12346-024-01047-3>; numbering as in arXiv:2309.08383: Theorem 7 (Section 5).
