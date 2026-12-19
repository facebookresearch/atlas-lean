# Permanence of the allelopathic fear model

This page concerns a two-species phytoplankton competition model in which a toxin-producing species both poisons and frightens a non-toxic competitor. It asks under which conditions on the fear level and the competition coefficients both species persist, their densities eventually staying between fixed positive bounds.

**Model.** A toxin-producing phytoplankton species $x$ competes with a non-toxic species $y$. The non-toxic species' growth is reduced by fear of the toxic one (factor $1/(1+kx)$) and by allelopathic toxin release (term $mxy$). In nondimensional form, with all parameters positive,

$$\frac{dx}{dt} = bx(1 - x - cy), \qquad \frac{dy}{dt} = y\Big(\frac{1}{1+kx} - y - ax - mxy\Big),$$

where $b$ is the ratio of the intrinsic growth rate of $x$ to that of $y$, $c$ and $a$ are interspecific competition coefficients, $k$ the fear level and $m$ the toxin release rate. Let $k^* = 1/a - 1$ (so $y$ can invade the equilibrium $(1,0)$ iff $k < k^*$, i.e. $\frac{1}{1+k} > a$) and note $x$ can invade the equilibrium $(0,1)$ iff $c < 1$. Positive initial data means $x(0) > 0$ and $y(0) > 0$. Positivity and boundedness of such solutions are the results of [Positivity of solutions in the fear model](positivity-of-solutions-in-the-fear-model.md) and [Boundedness of solutions in the fear model](boundedness-of-solutions-in-the-fear-model.md); this page states only permanence. The system is *permanent* if there are constants $0 < \delta \le M$, independent of the solution, such that every solution with positive initial data satisfies $\delta \le \liminf_{t\to\infty} x(t) \le \limsup_{t\to\infty} x(t) \le M$ and $\delta \le \liminf_{t\to\infty} y(t) \le \limsup_{t\to\infty} y(t) \le M$.

**Theorem.** As solutions with positive initial data stay positive and bounded, the system is permanent if $0 < k < k^*$ and $0 < c < 1$.

## Sources

- Shangming Chen, Fengde Chen, Vaibhava Srivastava and Rana D. Parshad, "Dynamical Analysis of an Allelopathic Phytoplankton Model with Fear Effect", Qualitative Theory of Dynamical Systems 23 (2024), 189, <https://doi.org/10.1007/s12346-024-01047-3>; numbering as in arXiv:2309.08383: Theorem 3, the permanence theorem (Section 2.2).
