# Shared sign vectors allow multiple equilibria

This page asks whether a weakly reversible generalized mass action network can have several complex balancing equilibria in one stoichiometric compatibility class for suitable rate constants. The answer depends on the sign vectors of its stoichiometric and kinetic-order subspaces.

**Setting.** A *generalized mass action system* $(\mathscr{S},\mathscr{C},\tilde{\mathscr{C}},\mathscr{R},k)$ has species $\mathscr{S}=\{1,\dots,n\}$, a reaction graph $\mathscr{R}$ on stoichiometric complexes $y\in\mathscr{C}\subset\mathbb{R}^n_{\ge0}$, a *kinetic-order complex* $\tilde y\in\mathbb{R}^n$ attached to each source complex $y$, and rate constants $k_{y\to y'}>0$. The dynamics is

$$\dot c=\sum_{y\to y'\in\mathscr{R}}k_{y\to y'}\,c^{\tilde y}\,(y'-y),\qquad c\in\mathbb{R}^n_{>0},$$

with $c^{\tilde y}=\prod_ic_i^{\tilde y_i}$. The *stoichiometric subspace* is $S=\mathrm{span}\{y'-y:y\to y'\in\mathscr{R}\}$ and the *kinetic-order subspace* is $\tilde S=\mathrm{span}\{\tilde y'-\tilde y:y\to y'\in\mathscr{R}\}$, with orthogonal complement $\tilde S^\perp$. For $c'\in\mathbb{R}^n_{>0}$, the stoichiometric compatibility class of $c'$ is $(c'+S)_{\ge}=(c'+S)\cap\mathbb{R}^n_{\ge0}$. The *linkage classes* are the connected components of the reaction graph. The network is *weakly reversible* when every linkage class is strongly connected.

A *complex balancing equilibrium* $c$ balances inflow and outflow at every complex. That is, $c\in\mathbb{R}^n_{>0}$ and $\sum_{y\to y'\in\mathscr{R}}k_{y\to y'}\,c^{\tilde y}\,(\omega_{y'}-\omega_y)=0$, where $\omega_y$ is the unit vector of $\mathbb{R}^{\mathscr{C}}$ that belongs to $y$. For $u\in\mathbb{R}^n$, $\mathrm{sign}(u)\in\{-,0,+\}^n$ is taken componentwise. For a subspace $U$, $\sigma(U)=\{\mathrm{sign}(u):u\in U\}\subseteq\{-,0,+\}^n$ is its set of sign vectors, and $0$ is the zero sign vector.

**Proposition.** In the setting above, for a weakly reversible network with $\sigma(S)\cap\sigma(\tilde S^\perp)\neq\{0\}$, some rate constants give more than one complex balancing equilibrium in some stoichiometric compatibility class.

## Depends on

- [Weakly reversible reaction network](../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Proof depends on

- [Sign-vector criterion for coset uniqueness](sign-vector-criterion-for-coset-uniqueness.md)
- [GMA complex balancing equilibria are log-linear](gma-complex-balancing-equilibria-are-log-linear.md)
- [Weakly reversible reaction network](../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Expansion

A nonzero common sign vector of $S$ and $\tilde S^\perp$ gives two solutions $c_1\neq c_2$ in one class with $c_1-c_2\in S$ and $\ln c_1-\ln c_2\in\tilde S^\perp$. By choosing rates, both become complex balancing equilibria, and this shows that the injectivity criterion is sharp.

## Sources

- Stefan Müller and Georg Regensburger, "Generalized Mass Action Systems: Complex Balancing Equilibria and Sign Vectors of the Stoichiometric and Kinetic-Order Subspaces", SIAM Journal on Applied Mathematics 72 (2012), 1926–1947, <https://doi.org/10.1137/110847056>; numbering as in arXiv:1209.6488: Proposition notunique (Section 3).
