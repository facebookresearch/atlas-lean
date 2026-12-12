# Gurtin–MacCamy nonlinear age-structured population PDE theorem

This node covers M. E. Gurtin and R. C. MacCamy's theorem (1974) on global well-posedness and linearized stability of the nonlinear McKendrick–von Foerster age-structured population PDE with density-dependent mortality and fertility. Let $\rho(a, t) \ge 0$ be the age density at age $a \ge 0$ and time $t \ge 0$, with total population size $P(t) = \int_0^\infty \rho(a, t)\,da$, governed by

$$
\partial_t \rho + \partial_a \rho + \mu(a, P(t))\,\rho = 0, \qquad \rho(0, t) = \int_0^\infty \beta(a, P(t))\,\rho(a, t)\,da.
$$

Gurtin and MacCamy reduced the PDE along characteristics to a coupled pair of nonlinear Volterra integral equations for $(P(t), B(t))$ (total population and birth rate $B(t) = \rho(0, t)$), proved global existence and uniqueness of nonnegative solutions under regularity and boundedness assumptions on $\mu, \beta$, characterized nontrivial steady age distributions via the density-dependent net reproductive number $R(P^*) = \int_0^\infty \beta(a, P^*) e^{-\int_0^a \mu(\alpha, P^*)\,d\alpha}\,da = 1$, and established the linearized stability principle via the roots of the Gurtin–MacCamy characteristic equation.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Characteristic-line reduction of the nonlinear McKendrick–von Foerster PDE to the Gurtin–MacCamy coupled Volterra integral system for $(P(t), B(t))$.
2. Contraction-mapping proof of local and global existence and uniqueness of mild/classical nonnegative solutions.
3. Equilibrium characterization $R(P^*) = 1$ and derivation of the exact linearized characteristic equation governing local asymptotic stability vs. Hopf bifurcation.

## Sources

- M. E. Gurtin and R. C. MacCamy, "Non-linear age-dependent population dynamics", *Archive for Rational Mechanics and Analysis* 54 (1974), 281–300.
- G. F. Webb, *Theory of Nonlinear Age-Dependent Population Dynamics*, Marcel Dekker, New York, 1985.
