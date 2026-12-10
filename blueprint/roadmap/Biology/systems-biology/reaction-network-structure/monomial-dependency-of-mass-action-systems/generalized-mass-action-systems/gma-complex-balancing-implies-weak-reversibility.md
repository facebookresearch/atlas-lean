# GMA complex balancing implies weak reversibility

This page asks what the existence of a complex balancing equilibrium for some generalized mass action system says about the shape of the underlying reaction graph. In such a system, the rates are power laws whose exponents come from kinetic-order complexes.

**Setting.** A *generalized mass action system* $(\mathscr{S},\mathscr{C},\tilde{\mathscr{C}},\mathscr{R},k)$ has species $\mathscr{S}=\{1,\dots,n\}$, a reaction graph $\mathscr{R}$ on stoichiometric complexes $y\in\mathscr{C}\subset\mathbb{R}^n_{\ge0}$, a *kinetic-order complex* $\tilde y\in\mathbb{R}^n$ attached to each source complex $y$, and rate constants $k_{y\to y'}>0$. The dynamics is

$$\dot c=\sum_{y\to y'\in\mathscr{R}}k_{y\to y'}\,c^{\tilde y}\,(y'-y),\qquad c\in\mathbb{R}^n_{>0},$$

with $c^{\tilde y}=\prod_ic_i^{\tilde y_i}$. Classical mass action is $\tilde y=y$. The *linkage classes* are the connected components of the reaction graph. The network is *weakly reversible* when every linkage class is strongly connected. A *complex balancing equilibrium* $c$ balances inflow and outflow at every complex. That is, $c\in\mathbb{R}^n_{>0}$ and $\sum_{y\to y'\in\mathscr{R}}k_{y\to y'}\,c^{\tilde y}\,(\omega_{y'}-\omega_y)=0$, where $\omega_y$ is the unit vector of $\mathbb{R}^{\mathscr{C}}$ that belongs to the complex $y$.

**Proposition.** Let $(\mathscr{S},\mathscr{C},\mathscr{R})$ be a reaction network. If some generalized mass action system on the network has a complex balancing equilibrium, the network is weakly reversible.

## Depends on

- [Weakly reversible reaction network](../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Proof depends on

- [Weakly reversible reaction network](../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Sources

- Stefan Müller and Georg Regensburger, "Generalized Mass Action Systems: Complex Balancing Equilibria and Sign Vectors of the Stoichiometric and Kinetic-Order Subspaces", SIAM Journal on Applied Mathematics 72 (2012), 1926–1947, <https://doi.org/10.1137/110847056>; numbering as in arXiv:1209.6488: Section 2, unnumbered proposition before Proposition prodef' (analogue of Corollary cor).
