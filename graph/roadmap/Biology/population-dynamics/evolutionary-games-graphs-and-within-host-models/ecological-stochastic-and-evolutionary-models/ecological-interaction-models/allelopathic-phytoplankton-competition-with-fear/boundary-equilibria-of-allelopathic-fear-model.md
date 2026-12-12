# Boundary equilibria of allelopathic fear model

This page concerns the equilibria on the boundary of the state space of an allelopathic phytoplankton competition model with a fear effect: the empty state and the two single-species states. It asks how each behaves locally, depending on the fear level and the competition coefficient.

**Model.** A toxin-producing phytoplankton species $x$ competes with a non-toxic species $y$. The non-toxic species' growth is reduced by fear of the toxic one (factor $1/(1+kx)$) and by allelopathic toxin release (term $mxy$). In nondimensional form, with all parameters positive,

$$\frac{dx}{dt} = bx(1 - x - cy), \qquad \frac{dy}{dt} = y\Big(\frac{1}{1+kx} - y - ax - mxy\Big),$$

where $b$ is the ratio of the intrinsic growth rate of $x$ to that of $y$, $c$ and $a$ are interspecific competition coefficients, $k$ the fear level and $m$ the toxin release rate. Boundary equilibria are $E_0 = (0,0)$, $E_1 = (1,0)$ and $E_2 = (0,1)$. Let $k^* = 1/a - 1$ (so $y$ can invade $E_1$ iff $k < k^*$, i.e. $\frac{1}{1+k} > a$) and note $x$ can invade $E_2$ iff $c < 1$. An equilibrium is hyperbolic when no eigenvalue of the Jacobian matrix of the system there has zero real part.

**Theorem.** $E_0$ is always a source. $E_1$ is a hyperbolic stable node when $k > k^*$ and a hyperbolic saddle when $0 < k < k^*$. $E_2$ is a hyperbolic stable node when $c > 1$ and a hyperbolic saddle if $0 < c < 1$.

## Expansion

The invasion criteria at the single-species equilibria determine the boundary dynamics: fear lowers the intrinsic growth of the non-toxic species from $1$ to $1/(1+kx)$, so strong fear ($k > k^*$) alone lets the toxic species exclude it, whereas the toxin term $mxy$ vanishes at $E_1$.

The source classifies more than this page states. At $k = k^*$ and at $c = 1$ the boundary equilibria are nonhyperbolic, attracting saddle-nodes or a nonhyperbolic saddle depending on $m$ relative to thresholds $m^*$ and $m^{**} = 1 - a - k$, and $E_2$ is a degenerate stable node at $c = 1$, $m = m^{**}$. None of these is part of this statement.

## Sources

- Shangming Chen, Fengde Chen, Vaibhava Srivastava and Rana D. Parshad, "Dynamical Analysis of an Allelopathic Phytoplankton Model with Fear Effect", Qualitative Theory of Dynamical Systems 23 (2024), 189, <https://doi.org/10.1007/s12346-024-01047-3>; numbering as in arXiv:2309.08383: Theorem 4, items 1, 2(a), 2(c), 3(a) and 3(c) (Section 3).
