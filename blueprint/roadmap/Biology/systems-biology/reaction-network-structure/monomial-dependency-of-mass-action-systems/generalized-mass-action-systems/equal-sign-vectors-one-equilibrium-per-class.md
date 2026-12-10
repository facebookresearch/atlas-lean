# Equal sign vectors: one equilibrium per class

This page asks how the complex balancing equilibria of a generalized mass action system meet the stoichiometric compatibility classes. This is the Horn-Jackson question for classical mass action, and here it is answered with the sign vectors of the stoichiometric and kinetic-order subspaces.

**Setting.** A *generalized mass action system* $(\mathscr{S},\mathscr{C},\tilde{\mathscr{C}},\mathscr{R},k)$ has species $\mathscr{S}=\{1,\dots,n\}$, a reaction graph $\mathscr{R}$ on stoichiometric complexes $y\in\mathscr{C}\subset\mathbb{R}^n_{\ge0}$, a *kinetic-order complex* $\tilde y\in\mathbb{R}^n$ attached to each source complex $y$, and rate constants $k_{y\to y'}>0$. The dynamics is

$$\dot c=\sum_{y\to y'\in\mathscr{R}}k_{y\to y'}\,c^{\tilde y}\,(y'-y),\qquad c\in\mathbb{R}^n_{>0},$$

with $c^{\tilde y}=\prod_ic_i^{\tilde y_i}$. Classical mass action is $\tilde y=y$. The *stoichiometric subspace* is $S=\mathrm{span}\{y'-y:y\to y'\in\mathscr{R}\}$, with orthogonal complement $S^\perp$. The *kinetic-order subspace* is $\tilde S=\mathrm{span}\{\tilde y'-\tilde y:y\to y'\in\mathscr{R}\}$, with orthogonal complement $\tilde S^\perp$. For $c'\in\mathbb{R}^n_{>0}$, the stoichiometric compatibility class of $c'$ is $(c'+S)\cap\mathbb{R}^n_{>0}$.

A *complex balancing equilibrium* $c$ balances inflow and outflow at every complex. That is, $c\in\mathbb{R}^n_{>0}$ and $\sum_{y\to y'\in\mathscr{R}}k_{y\to y'}\,c^{\tilde y}\,(\omega_{y'}-\omega_y)=0$, where $\omega_y$ is the unit vector of $\mathbb{R}^{\mathscr{C}}$ that belongs to $y$. The set of these equilibria is $\tilde Z$. For $u\in\mathbb{R}^n$, $\mathrm{sign}(u)\in\{-,0,+\}^n$ is taken componentwise. For a subspace $U$, $\sigma(U)=\{\mathrm{sign}(u):u\in U\}\subseteq\{-,0,+\}^n$ is its set of sign vectors. The sign vector $(+,\dots,+)$ has all components $+$, so $(+,\dots,+)\in\sigma(S^\perp)$ means that $S^\perp$ contains a vector with all components positive.

**Theorem.** If $\tilde Z\neq\emptyset$, $\sigma(S)=\sigma(\tilde S)$ and $(+,\dots,+)\in\sigma(S^\perp)$, then $\tilde Z$ meets every stoichiometric compatibility class $(c'+S)\cap\mathbb{R}^n_{>0}$ in exactly one point.

For classical mass action ($S=\tilde S$), this recovers the Horn-Jackson theorem.

## Depends on

- [Horn–Jackson: one equilibrium per compatibility class](../../complex-balancing-and-the-deficiency-zero-theore/exists-unique-equilibrium-of-is-complex.md)

## Proof depends on

- [GMA complex balancing equilibria are log-linear](gma-complex-balancing-equilibria-are-log-linear.md)
- [Sign-vector criterion for coset uniqueness](sign-vector-criterion-for-coset-uniqueness.md)

## Expansion

Intersecting the toric set $c^*\circ e^{\tilde S^\perp}$ with a compatibility class reduces to the map $F(\lambda)=\sum_kc^*_ke^{\langle\lambda,\tilde w^k\rangle}w^k$. This map is built from bases of $S^\perp$ and $\tilde S^\perp$: here $w^k$ and $\tilde w^k$ are the $k$-th rows of matrices whose columns form bases of $S^\perp$ and $\tilde S^\perp$. Surjectivity uses a lattice isomorphism between the face lattices of the sign-vector sets. When $\sigma(S)=\sigma(\tilde S)$ and a positive conservation law exists, $F$ is a real-analytic isomorphism onto the interior of the polyhedral cone. This generalizes Fulton's lemma behind Horn-Jackson.

## Sources

- Stefan Müller and Georg Regensburger, "Generalized Mass Action Systems: Complex Balancing Equilibria and Sign Vectors of the Stoichiometric and Kinetic-Order Subspaces", SIAM Journal on Applied Mathematics 72 (2012), 1926–1947, <https://doi.org/10.1137/110847056>; numbering as in arXiv:1209.6488: Theorem genthm (Section 3).
