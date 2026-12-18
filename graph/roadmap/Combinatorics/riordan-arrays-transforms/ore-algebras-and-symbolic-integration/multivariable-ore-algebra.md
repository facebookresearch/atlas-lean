# Multivariable Ore algebra of linear operators

A multivariable Ore algebra $K[x_1, \dots, x_r]\langle \partial_1, \dots, \partial_s \rangle$ is an iterated skew-polynomial ring over $K[\mathbf{x}]$ with pairwise commuting operators $\partial_i \partial_j = \partial_j \partial_i$, unifying differential, shift, difference, and $q$-dilation operators.

Let $K$ be a field of characteristic $0$ and let $A = K[x_1, \dots, x_r]$ be a commutative polynomial ring (or its fraction field $K(x_1, \dots, x_r)$). Given pairs $(\sigma_1, \delta_1), \dots, (\sigma_s, \delta_s)$ where each $\sigma_i : A \to A$ is an injective $K$-algebra endomorphism and each $\delta_i : A \to A$ is a $K$-linear left $\sigma_i$-derivation satisfying the cross-index commutativity conditions

$$
\sigma_i \circ \sigma_j = \sigma_j \circ \sigma_i, \qquad \delta_i \circ \delta_j = \delta_j \circ \delta_i, \qquad \sigma_i \circ \delta_j = \delta_j \circ \sigma_i \qquad \text{for all } i \neq j,
$$

the **multivariable Ore algebra** $\mathbb{A} = A\langle \partial_1, \dots, \partial_s \rangle = A[\partial_1; \sigma_1, \delta_1] \cdots [\partial_s; \sigma_s, \delta_s]$ is the iterated Ore skew-polynomial ring obtained by extending each $\sigma_i$ and $\delta_i$ to earlier $\partial_j$ via $\sigma_i(\partial_j) = \partial_j$ and $\delta_i(\partial_j) = 0$. Note that for $i = j$, $\sigma_i$ and $\delta_i$ need not commute (for example, the $q$-derivative $\delta(f) = (f(q x) - f(x)) / ((q - 1) x)$ with $\sigma(f) = f(q x)$ satisfies $\delta \circ \sigma = q\, (\sigma \circ \delta)$).

Every element of $\mathbb{A}$ has a unique normal form as a finite sum $\sum_{\boldsymbol{\alpha} \in \mathbb{N}^s} c_{\boldsymbol{\alpha}}(\mathbf{x})\, \partial_1^{\alpha_1} \cdots \partial_s^{\alpha_s}$ ($c_{\boldsymbol{\alpha}} \in A$). Standard instances include the mixed differential-shift algebra $K[x, n]\langle D_x, S_n \rangle$ (with $D_x x = x D_x + 1$, $S_n n = (n + 1) S_n$, and all cross-commutators zero) and $q$-shift algebras $K(q)[x, y]\langle Q_x, Q_y \rangle$.

## Remarks

The purely differential case $K[x_1, \dots, x_d]\langle D_{x_1}, \dots, D_{x_d} \rangle$ is the Weyl algebra, whose representation-theoretic formulation appears on [Weyl algebra of polynomial differential operators](../../../Algebra/associative-algebras/constructions-of-rings-and-algebras/weyl-algebra.md).

## Depends on

- [Univariate skew-polynomial Ore ring](skew-polynomial-ore-ring.md)

## Proof depends on

- [Univariate skew-polynomial Ore ring](skew-polynomial-ore-ring.md)

## Sources

- F. Chyzak and B. Salvy, "Non-commutative elimination in Ore algebras proves multivariate identities," *J. Symbolic Comput.* 26 (1998), 187–227 (§1.2, Definition 1.1), <https://doi.org/10.1006/jsco.1998.0207>.
- F. Chyzak, "An extension of Zeilberger's fast algorithm to general holonomic functions," *Discrete Math.* 217 (2000), 115–134 (§2), <https://doi.org/10.1016/S0012-365X(99)00259-9>.
