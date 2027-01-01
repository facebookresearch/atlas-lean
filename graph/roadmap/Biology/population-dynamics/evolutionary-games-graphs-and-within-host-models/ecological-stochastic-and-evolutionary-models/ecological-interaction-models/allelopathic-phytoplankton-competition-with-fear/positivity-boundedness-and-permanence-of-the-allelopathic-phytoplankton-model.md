# Positivity, boundedness and permanence of the allelopathic phytoplankton model

This page concerns a planar competition model of a toxin-producing and a non-toxic phytoplankton species, in which the non-toxic species fears the toxic one. It asks whether solutions stay positive and bounded, and when both species persist.

**Model.** A toxin-producing phytoplankton species $x$ competes with a non-toxic species $y$. The non-toxic species' growth is reduced by fear of the toxic one (factor $1/(1+kx)$) and by allelopathic toxin release (term $mxy$). In nondimensional form, with all parameters positive,

$$\frac{dx}{dt} = bx(1 - x - cy), \qquad \frac{dy}{dt} = y\Big(\frac{1}{1+kx} - y - ax - mxy\Big),$$

where $c$ and $a$ are interspecific competition coefficients, $k$ the fear level and $m$ the toxin release rate. Boundary equilibria are $E_0 = (0,0)$, $E_1 = (1,0)$ and $E_2 = (0,1)$. Let $k^* = 1/a - 1$ (so $y$ can invade $E_1$ iff $k < k^*$, i.e. $\frac{1}{1+k} > a$) and note $x$ can invade $E_2$ iff $c < 1$.

**Theorem.** Solutions with positive initial data stay positive and bounded; the system is permanent if $0 < k < k^*$ and $0 < c < 1$.

Here solutions are defined for all $t \ge 0$, and one starts from every state with $x, y > 0$. With positive initial data, $0 < x(t) \le \max(x(0), 1)$ and $0 < y(t) \le \max(y(0), 1)$ for all $t \ge 0$. The system is *permanent* if there are constants $m_0, M_0 > 0$ such that every solution with positive initial data satisfies, for every $\varepsilon > 0$, $m_0 - \varepsilon \le x(t), y(t) \le M_0 + \varepsilon$ for all large enough $t$. The existence of these solutions and the explicit bounds are derived here, not stated in the source.

## Sources

- Shangming Chen, Fengde Chen, Vaibhava Srivastava and Rana D. Parshad, "Dynamical Analysis of an Allelopathic Phytoplankton Model with Fear Effect", Qualitative Theory of Dynamical Systems 23 (2024), 189, <https://doi.org/10.1007/s12346-024-01047-3>; numbering as in arXiv:2309.08383: the nondimensional model (6) and Theorems 1–3 (Section 2).
