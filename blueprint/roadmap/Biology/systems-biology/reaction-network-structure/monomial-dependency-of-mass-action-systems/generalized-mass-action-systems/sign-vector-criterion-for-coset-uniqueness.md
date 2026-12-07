# Sign-vector criterion for coset uniqueness

This page considers two linear subspaces of $\mathbb{R}^n$. It asks when every positive coset of the first subspace meets every exponential family of positive vectors built from the orthogonal complement of the second in at most one point.

**Setting.** Let $S$ and $\tilde S$ be subspaces of $\mathbb{R}^n$, and let $\tilde S^\perp$ be the orthogonal complement of $\tilde S$. In the application, $S$ is the stoichiometric subspace and $\tilde S$ is the kinetic-order subspace of a generalized mass action system. For $c'\in\mathbb{R}^n_{>0}$, the positive coset of $S$ through $c'$ is $(c'+S)_{\ge}=(c'+S)\cap\mathbb{R}^n_{\ge0}$. For $c^*\in\mathbb{R}^n_{>0}$ and $\tilde v\in\mathbb{R}^n$, the vector $c^*\circ e^{\tilde v}$ has components $c^*_ie^{\tilde v_i}$. For $u\in\mathbb{R}^n$, $\mathrm{sign}(u)\in\{-,0,+\}^n$ is taken componentwise. For a subspace $U$, $\sigma(U)=\{\mathrm{sign}(u):u\in U\}\subseteq\{-,0,+\}^n$ is its set of sign vectors, and $0$ is the zero sign vector.

**Proposition.** For subspaces $S,\tilde S$, every positive coset $(c'+S)_{\ge}$ meets $\{c^*\circ e^{\tilde v}:\tilde v\in\tilde S^\perp\}$ in at most one point for all $c^*,c'>0$ if and only if $\sigma(S)\cap\sigma(\tilde S^\perp)=\{0\}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Two solutions $c_1\neq c_2$ in one class give $c_1-c_2\in S$ and $\ln c_1-\ln c_2\in\tilde S^\perp$ with the same sign pattern, because $\ln$ is increasing. This is exactly a nonzero common sign vector, and it proves the injectivity criterion.

## Sources

- Stefan Müller and Georg Regensburger, "Generalized Mass Action Systems: Complex Balancing Equilibria and Sign Vectors of the Stoichiometric and Kinetic-Order Subspaces", SIAM Journal on Applied Mathematics 72 (2012), 1926–1947, <https://doi.org/10.1137/110847056>; numbering as in arXiv:1209.6488: Proposition unique (Section 3).
