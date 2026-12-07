# Minimal-deficiency MILP for linear conjugacy

This page asks how to search for a network of lowest deficiency with a mixed-integer linear program. The search runs over the weakly reversible networks that are linearly conjugate to a given mass-action system and are built from a finite set of candidate complexes.

**Setting.** A mass-action network has species $X_1, \dots, X_n$, with concentrations $\mathbf x \in \mathbb R^n_{>0}$. It has complexes $C_1, \dots, C_m$, and the stoichiometric matrix $Y \in \mathbb R^{n \times m}$ has as entry $[Y]_{ij}$ the coefficient of $X_i$ in $C_j$. The reactions $C_i \to C_j$ have rate constants $k(i,j) > 0$, and $k(i,j) = 0$ when $C_i \to C_j$ is not a reaction. The kinetics (weighted Laplacian) matrix $A_k \in \mathbb R^{m \times m}$ has entries $[A_k]_{ii} = -\sum_{l \neq i} k(i,l)$ and $[A_k]_{ij} = k(j,i)$ for $i \neq j$. The mass-action ODE is $\dot{\mathbf x} = Y A_k \mathbf x^{Y}$, where $(\mathbf x^{Y})_j = \prod_{i=1}^n x_i^{[Y]_{ij}}$.

The stoichiometric subspace is the span of the reaction vectors $[Y]_{\cdot,j} - [Y]_{\cdot,i}$ for the reactions $C_i \to C_j$, and $s$ is its dimension. A **linkage class** is a maximal set of complexes connected by reactions of either direction, and $\ell$ is the number of linkage classes. The **linkage-class support** of the $k$th linkage class is the set of indices $i$ such that $C_i$ belongs to it. The network is **weakly reversible** if, whenever $C_i \to C_j$ is a reaction, a sequence of reactions leads from $C_j$ back to $C_i$.

**Definitions.** For a mass-action network with $m$ stoichiometrically distinct complexes, $\ell$ linkage classes and stoichiometric subspace of dimension $s$, the **deficiency** is $\delta = m - \ell - s$. Let $\Phi(\mathbf x_0, t)$ and $\Psi(\mathbf x_0, t)$ be the solutions at time $t$, from the initial concentration $\mathbf x_0$, of the mass-action ODEs of two networks $\mathcal N$ and $\mathcal N'$ (their flows). Then $\mathcal N, \mathcal N'$ are **linearly conjugate** if there is a bijective linear map $h : \mathbb R^n_{>0} \to \mathbb R^n_{>0}$ (necessarily a positive rescaling and reindexing of coordinates) with $h(\Phi(x_0, t)) = \Psi(h(x_0), t)$ for all $x_0$ and $t$. Dynamical equivalence (alternative realizations of the same ODE) is the case $h = \mathrm{id}$, the identity map.

The **candidate complexes** are the columns of $Y$. They are fixed before the optimization, and the network $\mathcal N'$ is taken to contain all of them. A candidate complex that is not the reactant or the product of any reaction of $\mathcal N'$ is an unused complex, which is an isolated vertex of its reaction graph.

**Theorem (mixed-integer linear program).** Given a mass-action system and a finite set of candidate complexes, the linear constraints describing all linearly conjugate realizations, the kernel characterization of weak reversibility, and binary variables that assign each candidate complex to one of at most $m - s$ linkage-class supports, with indicators recording which supports are non-empty, can be combined into a mixed-integer linear program whose optimum is a weakly reversible linearly conjugate network of **minimal deficiency** (when one exists). Every candidate complex is counted, an unused complex forming its own (trivially strongly connected) linkage class, so the number $m$ of complexes is fixed and minimizing the deficiency amounts to maximizing the number $\ell$ of linkage classes.

The Deficiency Zero and Deficiency One theorems transfer through linear conjugacy. The source motivates the minimal-deficiency choice only by noting that a lower deficiency "is more likely to be related to regular dynamics".

## Depends on

- [Kernel characterization of weak reversibility](kernel-characterization-of-weak-reversibility.md)
- [Weak reversibility is equivalent to strongly connected linkage classes](../../complex-balancing-and-the-deficiency-zero-theore/is-weakly-reversible-iff-reachable.md)
- [Deficiency-zero theorem, weakly reversible case](../../complex-balancing-and-the-deficiency-zero-theore/exists-unique-equilibrium.md)

## Proof depends on

- [Kernel characterization of weak reversibility](kernel-characterization-of-weak-reversibility.md)
- [Weak reversibility is equivalent to strongly connected linkage classes](../../complex-balancing-and-the-deficiency-zero-theore/is-weakly-reversible-iff-reachable.md)

## Proof sketch

Linear conjugacy preserves the qualitative dynamics (equilibria, their stability, compatibility-class structure) up to a diagonal rescaling, so properties certified for any conjugate network hold for the original. The deficiency is linear in the numbers of complexes and linkage classes once $s$ is fixed by the dynamics, and the kernel characterization turns "weakly reversible" into linear sign constraints on a basis of $\ker A_k$; binary variables assign the complexes to linkage-class supports that partition the candidate set, and further indicators record which supports are non-empty. With $m$ (all candidate complexes) and $s$ fixed, maximizing the number $\ell$ of non-empty supports minimizes $\delta = m - \ell - s$; this is a standard MILP, solvable for networks of practical size.

## Sources

- Matthew D. Johnston, David Siegel and Gábor Szederkényi, "Computing weakly reversible linearly conjugate chemical reaction networks with minimal deficiency", *Mathematical Biosciences* 241 (2013), 88–98, <https://doi.org/10.1016/j.mbs.2012.09.008>. Preprint version: arXiv:1203.5140 (2012), the mixed-integer linear programming procedure (Section 3), <https://doi.org/10.48550/arXiv.1203.5140>.
