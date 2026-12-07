# GMA complex balancing equilibria are log-linear

This page describes the whole set of complex balancing equilibria of a generalized mass action system once one such equilibrium is known. The description uses the kinetic-order subspace of the system.

**Setting.** A *generalized mass action system* $(\mathscr{S},\mathscr{C},\tilde{\mathscr{C}},\mathscr{R},k)$ has species $\mathscr{S}=\{1,\dots,n\}$, a reaction graph $\mathscr{R}$ on stoichiometric complexes $y\in\mathscr{C}\subset\mathbb{R}^n_{\ge0}$, a *kinetic-order complex* $\tilde y\in\mathbb{R}^n$ attached to each source complex $y$, and rate constants $k_{y\to y'}>0$. The dynamics is

$$\dot c=\sum_{y\to y'\in\mathscr{R}}k_{y\to y'}\,c^{\tilde y}\,(y'-y),\qquad c\in\mathbb{R}^n_{>0},$$

with $c^{\tilde y}=\prod_ic_i^{\tilde y_i}$. Classical mass action is $\tilde y=y$. The *kinetic-order subspace* is $\tilde S=\mathrm{span}\{\tilde y'-\tilde y:y\to y'\in\mathscr{R}\}$, and $\tilde S^\perp$ is its orthogonal complement. A *complex balancing equilibrium* $c$ balances inflow and outflow at every complex. That is, $c\in\mathbb{R}^n_{>0}$ and $\sum_{y\to y'\in\mathscr{R}}k_{y\to y'}\,c^{\tilde y}\,(\omega_{y'}-\omega_y)=0$, where $\omega_y$ is the unit vector of $\mathbb{R}^{\mathscr{C}}$ that belongs to the complex $y$. For $c,c^*\in\mathbb{R}^n_{>0}$ and $\tilde v\in\mathbb{R}^n$, $\ln c$ is the componentwise logarithm and $e^{\tilde v}$ is the componentwise exponential. The vector $c^*\circ e^{\tilde v}$ is the componentwise product, with components $c^*_ie^{\tilde v_i}$.

**Proposition.** If the set $\tilde Z$ of complex balancing equilibria is nonempty, then $\tilde Z=\{c\in\mathbb{R}^n_{>0}:\ln c-\ln c^*\in\tilde S^{\perp}\}=\{c^*\circ e^{\tilde v}:\tilde v\in\tilde S^\perp\}$ for any $c^*\in\tilde Z$.

## Depends on

None.

## Proof depends on

None.

## Expansion

This is the usual log-linear description of complex balanced equilibria, now with exponents taken from the kinetic-order complexes.

## Sources

- Stefan Müller and Georg Regensburger, "Generalized Mass Action Systems: Complex Balancing Equilibria and Sign Vectors of the Stoichiometric and Kinetic-Order Subspaces", SIAM Journal on Applied Mathematics 72 (2012), 1926–1947, <https://doi.org/10.1137/110847056>; numbering as in arXiv:1209.6488: Proposition proZ' (Section 2).
