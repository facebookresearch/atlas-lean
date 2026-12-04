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

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), II§4.5 formulas (4.30)–(4.34), printed pp.104–106; II§6.2 real-unitarity argument, printed p.122; direct finite-sum deduction from the checked local transports.
