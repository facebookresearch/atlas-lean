# A finite orthogonal projection partition admits simultaneous local unitary transport

Let P_1(z),...,P_k(z) be operator-norm holomorphic idempotents on a complex Hilbert space near a real t0, with pairwise zero products and sum I. Suppose the P_j(t) are orthogonal for real t. There is a local holomorphic invertible F(z), F(t0)=I, unitary for real t, with P_j(z)F(z)=F(z)P_j(t0) for every j.

## Proof sketch

For each j use the normalized local transport W_j from P_j(t0) to P_j(z). Put F(z)=sum_j W_j(z)P_j(t0). Pairwise zero products and the partition identities give the intertwining. At t0 this is I; shrink once so the Neumann theorem makes F invertible and its inverse holomorphic. For real t, the initial summands are orthogonal, the image summands are orthogonal, and each W_j(t) is unitary; expanding ||F(t)x||^2 gives ||x||^2. An invertible Hilbert isometry is unitary. This finite-sum construction is a direct local alternative to the source simultaneous-transport differential equation.

## Depends on

- [Holomorphic bounded-operator families](../bounded-holomorphy-and-graph-models/bounded-holomorphic-operator-family.md)
- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../bounded-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [A holomorphic orthogonal-projection family has local unitary transport](../unitary-transport-and-rellich-crossings/local-holomorphic-unitary-projection-transport.md)
- [A bounded inverse persists holomorphically](../bounded-holomorphy-and-graph-models/holomorphic-bounded-inverse.md)
- [Neumann-series inversion for bounded operators](../../../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/bounded-operator-neumann-series.md)

## Sources

- Tosio Kato, *Perturbation Theory for Linear Operators*, corrected printing of the second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), II §4.5, (4.29)–(4.36), pp. 104–106 (simultaneous transport of a finite complete projection system); the normalized unitaries on orthogonal summands give its local direct-sum version.
- Barry Simon, *Unitaries permuting two orthogonal projections*, Linear Algebra and its Applications 528 (2017), 436–441, [author version](https://arxiv.org/abs/1703.05437v2), equations (1), (2) and (4), for Kato’s exact normalized operator and its analytic dependence on the two projections.
- Yan-Ni Dou, Wei-Juan Shi, Miao-Miao Cui and Hong-Ke Du, *General explicit descriptions for intertwining operators and direct rotations of two orthogonal projections*, Linear Algebra and its Applications 531 (2017), 575–591, [author version](https://arxiv.org/abs/1705.05870v1), §4, (22) and Theorem 4.3, for direct rotations on a Hilbert space without a dimension restriction. When the norm difference is less than one, the two obstruction subspaces in Theorem 4.3 vanish.
