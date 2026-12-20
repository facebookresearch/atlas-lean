# Boundedness of solutions in the fear model

This page concerns a two-species phytoplankton competition model in which a toxin-producing species both poisons and frightens a non-toxic competitor. It asks whether solutions that start with both species present stay within bounds, and how large their densities can eventually become.

**Model.** A toxin-producing phytoplankton species $x$ competes with a non-toxic species $y$. The non-toxic species' growth is reduced by fear of the toxic one (factor $1/(1+kx)$) and by allelopathic toxin release (term $mxy$). In nondimensional form, with all parameters positive,

$$\frac{dx}{dt} = bx(1 - x - cy), \qquad \frac{dy}{dt} = y\Big(\frac{1}{1+kx} - y - ax - mxy\Big),$$

where $b$ is the ratio of the intrinsic growth rate of $x$ to that of $y$, $c$ and $a$ are interspecific competition coefficients, $k$ the fear level and $m$ the toxin release rate. Positive initial data means $x(0) > 0$ and $y(0) > 0$. Positivity of such solutions is shown in [Positivity of solutions in the fear model](positivity-of-solutions-in-the-fear-model.md).

**Theorem.** Solutions with positive initial data are bounded: every such solution satisfies $\limsup_{t\to\infty} x(t) \le 1$ and $\limsup_{t\to\infty} y(t) \le 1$.

## Sources

- Shangming Chen, Fengde Chen, Vaibhava Srivastava and Rana D. Parshad, "Dynamical Analysis of an Allelopathic Phytoplankton Model with Fear Effect", Qualitative Theory of Dynamical Systems 23 (2024), 189, <https://doi.org/10.1007/s12346-024-01047-3>; numbering as in arXiv:2309.08383: Theorem 2, boundedness of solutions, with the bounds (8)–(9) of its proof (Section 2.1).
