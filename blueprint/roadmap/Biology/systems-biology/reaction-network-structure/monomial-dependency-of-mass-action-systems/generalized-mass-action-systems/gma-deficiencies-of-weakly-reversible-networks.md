# GMA deficiencies of weakly reversible networks

This page expresses the deficiency and the kinetic deficiency of a generalized mass action system through simple counts of its reaction network, when that network is weakly reversible.

**Setting.** A *generalized mass action system* $(\mathscr{S},\mathscr{C},\tilde{\mathscr{C}},\mathscr{R},k)$ has species $\mathscr{S}=\{1,\dots,n\}$, a reaction graph $\mathscr{R}$ on stoichiometric complexes $y\in\mathscr{C}\subset\mathbb{R}^n_{\ge0}$, a *kinetic-order complex* $\tilde y\in\mathbb{R}^n$ attached to each source complex $y$, and rate constants $k_{y\to y'}>0$. The *stoichiometric subspace* is $S=\mathrm{span}\{y'-y:y\to y'\in\mathscr{R}\}$ and the *kinetic-order subspace* is $\tilde S=\mathrm{span}\{\tilde y'-\tilde y:y\to y'\in\mathscr{R}\}$. The *linkage classes* are the connected components of the reaction graph. The network is *weakly reversible* when every linkage class is strongly connected.

Let $\omega_y$ be the unit vector of $\mathbb{R}^{\mathscr{C}}$ that belongs to $y\in\mathscr{C}$. Define linear maps $Y,\tilde Y:\mathbb{R}^{\mathscr{C}}\to\mathbb{R}^n$ by $Y\omega_y=y$ and $\tilde Y\omega_y=\tilde y$. Define $A:\mathbb{R}^{\mathscr{C}}\to\mathbb{R}^{\mathscr{C}}$ by $Ax=\sum_{y\to y'\in\mathscr{R}}k_{y\to y'}\,x_y\,(\omega_{y'}-\omega_y)$. The *deficiency* is $\delta=\dim(\ker Y\cap\operatorname{im}A)$ and the *kinetic deficiency* is $\tilde\delta=\dim(\ker\tilde Y\cap\operatorname{im}A)$.

**Proposition.** For weakly reversible networks the two deficiencies are $\delta=m-l-s$ and $\tilde\delta=m-l-\tilde s$, where $m$ is the number of complexes, $l$ is the number of linkage classes, $s=\dim S$ and $\tilde s=\dim\tilde S$.

## Depends on

- [Weakly reversible reaction network](../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Proof depends on

- [Weakly reversible reaction network](../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Sources

- Stefan Müller and Georg Regensburger, "Generalized Mass Action Systems: Complex Balancing Equilibria and Sign Vectors of the Stoichiometric and Kinetic-Order Subspaces", SIAM Journal on Applied Mathematics 72 (2012), 1926–1947, <https://doi.org/10.1137/110847056>; numbering as in arXiv:1209.6488: Proposition prodef' (Section 2).
