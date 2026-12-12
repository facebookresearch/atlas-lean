# Hirsch theorem: almost every trajectory of a strongly monotone flow converges to equilibria

For strongly monotone flows, such as cooperative irreducible systems of differential equations with bounded orbits, almost every trajectory converges to the set of equilibria.

Let $U\subseteq\mathbb R^n$ be open and $p$-convex and let $x'=F(x)$ with $F\in C^1(U,\mathbb R^n)$ be cooperative, $\partial F_i/\partial x_j\ge0$ for $i\ne j$, and irreducible, the Jacobian $DF(x)$ being an irreducible matrix at every $x\in U$. Assume every forward orbit has compact closure in $U$, and let $E$ be the set of equilibria.

**Theorem (Hirsch, 1988).** Under the hypotheses above, the set of initial points $x\in U$ whose omega-limit set is not contained in $E$ has Lebesgue measure zero and is meagre; if $E$ is countable (for instance, all equilibria are isolated), then almost every trajectory converges to a single equilibrium:

$$
\lambda^{n}\bigl(\{x\in U:\ \omega(x)\not\subseteq E\}\bigr)=0 .
$$

The abstract result holds for strongly order-preserving semiflows on ordered Banach spaces with compact orbit closures; irreducibility makes the flow strongly monotone, and the principal eigenvector of irreducible cooperative linearizations (Perron-Frobenius) drives the limit-set dichotomy.

## Depends on

None.

## Proof depends on

- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Ordered spaces, strongly monotone semiflows and the Kamke condition for cooperative systems.
2. Irreducibility, the Perron-Frobenius theorem and strong monotonicity of the linearized flow.
3. Limit set dichotomy and nonordering of omega-limit sets.
4. Generic quasiconvergence and the measure-zero conclusion.

## Sources

- [M. W. Hirsch, *Stability and convergence in strongly monotone dynamical systems*, Journal fur die reine und angewandte Mathematik 383 (1988), 1-53.](https://doi.org/10.1515/crll.1988.383.1)
