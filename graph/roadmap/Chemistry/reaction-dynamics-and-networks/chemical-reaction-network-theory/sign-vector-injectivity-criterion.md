# Müller–Feliu–Regensburger Sign-Vector Injectivity Criterion

A generalized polynomial map is injective on every coset of a subspace for all positive coefficient choices exactly when a sign-vector condition holds; for full-rank coefficient and exponent matrices this matches a sign condition on products of maximal minors, giving a combinatorial test excluding multistationarity.

Let $W,\tilde W\in\mathbb{R}^{n\times r}$ with columns $w_j$ and $\tilde w_j$, let $\kappa\in\mathbb{R}^r_{>0}$, and define the generalized polynomial map $f_\kappa:\mathbb{R}^n_{>0}\to\mathbb{R}^n$ by

$$
f_\kappa(x)=W\,\mathrm{diag}(\kappa)\,x^{\tilde W},\qquad x^{\tilde W}=\bigl(x^{\tilde w_1},\dots,x^{\tilde w_r}\bigr)^{T},\qquad x^{\tilde w_j}=\prod_{i=1}^{n}x_i^{\tilde w_{ij}}.
$$

For a linear subspace $S\subseteq\mathbb{R}^n$, $f_\kappa$ is injective with respect to $S$ if $x,x'\in\mathbb{R}^n_{>0}$, $x-x'\in S$ and $f_\kappa(x)=f_\kappa(x')$ imply $x=x'$. The sign vector $\sigma(u)\in\{-,0,+\}^n$ records the signs of the coordinates of $u$, and $\sigma(A)=\{\sigma(a):a\in A\}$.

**Theorem.** (a) The map $f_\kappa$ is injective with respect to $S$ for every $\kappa\in\mathbb{R}^r_{>0}$ if and only if there are no $u\in\mathbb{R}^n\setminus\{0\}$ and $v\in\ker W$ with $\sigma(u)\in\sigma(S)$ and $\sigma(v)=\sigma(\tilde W^{T}u)$.

(b) Suppose $\dim S=r$, the columns of $W$ form a basis of $S$, and $\tilde W$ has rank $r$; put $\tilde S=\mathrm{im}\,\tilde W$. Then the following are equivalent: $f_\kappa$ is injective with respect to $S$ for every $\kappa\in\mathbb{R}^r_{>0}$; $\sigma(S)\cap\sigma(\tilde S^{\perp})=\{0\}$; and, writing $M_I$ for the $r\times r$ submatrix of a matrix $M$ formed by the rows in $I$, the products $\det(W_I)\det(\tilde W_I)$ over all $r$-element subsets $I\subseteq\{1,\dots,n\}$ are either all $\ge 0$ or all $\le 0$, and at least one of them is nonzero.

**Application.** For a mass-action network with stoichiometric matrix $\Gamma$, reactant matrix $Y_s$ (columns the reactant complexes) and $S=\mathrm{im}\,\Gamma$, the species-formation rate is $f_\kappa(x)=\Gamma\,\mathrm{diag}(\kappa)\,x^{Y_s}$. If the condition in (a) holds for $W=\Gamma$ and $\tilde W=Y_s$, then for every choice of rate constants each positive class $(x_0+S)\cap\mathbb{R}^n_{>0}$ contains at most one positive equilibrium.

## Context

This criterion unifies the Jacobian and injectivity tests for chemical multistationarity with sign conditions from oriented matroid theory, extends them to generalized mass-action kinetics with real kinetic orders, and yields a multivariate Descartes-type bound in real algebraic geometry.

## Depends on

None.

## Proof depends on

None.

## Expansion

For $x\neq x'$ with $x-x'\in S$ put $u=\ln x-\ln x'$; then $\sigma(u)=\sigma(x-x')$, and each coordinate $x^{\tilde w_j}-x'^{\tilde w_j}$ has the sign of $\tilde w_j\cdot u$. Since $\kappa$ ranges over all positive vectors, $\mathrm{diag}(\kappa)(x^{\tilde W}-x'^{\tilde W})$ realizes every vector with sign vector $\sigma(\tilde W^{T}u)$, and conversely every $u$ with $\sigma(u)\in\sigma(S)\setminus\{0\}$ arises from some pair $x,x'$ (solve $x'_i(e^{u_i}-1)=s_i$ coordinatewise), which proves (a). Part (b) follows because $\ker W=\{0\}$, and the minor condition comes from the Cauchy–Binet expansion of $\det(\tilde W^{T}DW)$ for positive diagonal $D$, which describes nonsingularity of the Jacobian on $S$. Sub-lemmas needed: sign vectors of subspaces, the coordinatewise realization lemma, Cauchy–Binet, and the equivalence between nonvanishing of $\det(\tilde W^{T}DW)$ for all $D$ and the sign condition.

## Sources

- S. Müller, E. Feliu, G. Regensburger, C. Conradi, A. Shiu and A. Dickenstein, Sign conditions for injectivity of generalized polynomial maps with applications to chemical reaction networks and real algebraic geometry, Found. Comput. Math. 16 (2016) 69–97, [doi:10.1007/s10208-014-9239-3](https://doi.org/10.1007/s10208-014-9239-3)
