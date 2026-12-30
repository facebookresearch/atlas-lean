# Boundary equilibria of the allelopathic phytoplankton model

This page concerns the equilibria with at most one surviving species in a planar competition model of a toxin-producing and a non-toxic phytoplankton species with a fear effect. It asks which of them attract and which repel.

**Model.** A toxin-producing phytoplankton species $x$ competes with a non-toxic species $y$. The non-toxic species' growth is reduced by fear of the toxic one (factor $1/(1+kx)$) and by allelopathic toxin release (term $mxy$). In nondimensional form, with all parameters positive,

$$\frac{dx}{dt} = bx(1 - x - cy), \qquad \frac{dy}{dt} = y\Big(\frac{1}{1+kx} - y - ax - mxy\Big),$$

where $c$ and $a$ are interspecific competition coefficients, $k$ the fear level and $m$ the toxin release rate. Boundary equilibria are $E_0 = (0,0)$, $E_1 = (1,0)$ and $E_2 = (0,1)$. Let $k^* = 1/a - 1$ (so $y$ can invade $E_1$ iff $k < k^*$, i.e. $\frac{1}{1+k} > a$) and note $x$ can invade $E_2$ iff $c < 1$.

**Theorem.** $E_0$ is a source. $E_1$ is a hyperbolic stable node for $k > k^*$ and a hyperbolic saddle for $0 < k < k^*$; $E_2$ is a hyperbolic stable node for $c > 1$ and a hyperbolic saddle for $0 < c < 1$.

Here an equilibrium is *hyperbolic* if no eigenvalue of the Jacobian matrix of the system there has real part $0$. It is a *source* if both eigenvalues have positive real part, a *stable node* if both are real and negative, and a *saddle* if they are real of opposite signs.

## Remarks

The source classifies more than this page states. At $k = k^*$ and at $c = 1$ the boundary equilibria are nonhyperbolic, attracting saddle-nodes or a nonhyperbolic saddle depending on $m$ relative to thresholds $m^*$ and $m^{**} = 1 - a - k$, and $E_2$ is a degenerate stable node at $c = 1$, $m = m^{**}$. It proves transcritical bifurcations at $E_1$ as $k$ crosses $k^*$ and at $E_2$ as $c$ crosses $1$ under conditions stated through an auxiliary function $u$ of its proofs, and shows numerically that at $m = m^{**}$ the bifurcation at $E_2$ becomes a pitchfork. None of these is part of this statement.

## Sources

- Shangming Chen, Fengde Chen, Vaibhava Srivastava and Rana D. Parshad, "Dynamical Analysis of an Allelopathic Phytoplankton Model with Fear Effect", Qualitative Theory of Dynamical Systems 23 (2024), 189, <https://doi.org/10.1007/s12346-024-01047-3>; numbering as in arXiv:2309.08383: the nondimensional model (6) and Theorem 4 (Section 3), and Theorems 8–9 and the pitchfork discussion (Section 6).
