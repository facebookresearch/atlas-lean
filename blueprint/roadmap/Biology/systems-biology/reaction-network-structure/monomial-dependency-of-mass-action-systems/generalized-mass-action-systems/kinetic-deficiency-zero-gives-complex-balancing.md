# Kinetic deficiency zero gives complex balancing

This page asks when a weakly reversible generalized mass action network has a complex balancing equilibrium for every choice of rate constants. The question is answered in terms of the kinetic deficiency of the network.

**Setting.** A *generalized mass action system* $(\mathscr{S},\mathscr{C},\tilde{\mathscr{C}},\mathscr{R},k)$ has species $\mathscr{S}=\{1,\dots,n\}$, a reaction graph $\mathscr{R}$ on stoichiometric complexes $y\in\mathscr{C}\subset\mathbb{R}^n_{\ge0}$, a *kinetic-order complex* $\tilde y\in\mathbb{R}^n$ attached to each source complex $y$, and rate constants $k_{y\to y'}>0$. The dynamics is

$$\dot c=\sum_{y\to y'\in\mathscr{R}}k_{y\to y'}\,c^{\tilde y}\,(y'-y),\qquad c\in\mathbb{R}^n_{>0},$$

with $c^{\tilde y}=\prod_ic_i^{\tilde y_i}$. The *linkage classes* are the connected components of the reaction graph. The network is *weakly reversible* when every linkage class is strongly connected.

Let $\omega_y$ be the unit vector of $\mathbb{R}^{\mathscr{C}}$ that belongs to $y\in\mathscr{C}$. Define linear maps $\tilde Y:\mathbb{R}^{\mathscr{C}}\to\mathbb{R}^n$ by $\tilde Y\omega_y=\tilde y$ and $A:\mathbb{R}^{\mathscr{C}}\to\mathbb{R}^{\mathscr{C}}$ by $Ax=\sum_{y\to y'\in\mathscr{R}}k_{y\to y'}\,x_y\,(\omega_{y'}-\omega_y)$. The *kinetic deficiency* is $\tilde\delta=\dim(\ker\tilde Y\cap\operatorname{im}A)$. A *complex balancing equilibrium* $c$ balances inflow and outflow at every complex. That is, $c\in\mathbb{R}^n_{>0}$ and $\sum_{y\to y'\in\mathscr{R}}k_{y\to y'}\,c^{\tilde y}\,(\omega_{y'}-\omega_y)=0$.

**Proposition.** For a weakly reversible network, if $\tilde\delta=0$ every choice of rate constants admits a complex balancing equilibrium.

## Depends on

- [Weakly reversible reaction network](../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Proof depends on

- [Weakly reversible reaction network](../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Sources

- Stefan Müller and Georg Regensburger, "Generalized Mass Action Systems: Complex Balancing Equilibria and Sign Vectors of the Stoichiometric and Kinetic-Order Subspaces", SIAM Journal on Applied Mathematics 72 (2012), 1926–1947, <https://doi.org/10.1137/110847056>; numbering as in arXiv:1209.6488: Proposition prodefzero' (Section 2).
