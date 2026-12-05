# A holomorphic orthogonal-projection family has local unitary transport

Let H be a complex Hilbert space, U⊂C open, t0∈U∩R, and P:U→L(H) be operator-norm holomorphic with P(z)^2=P(z). Assume P(t)*=P(t) for real t near t0. After shrinking to a disk V about t0, there is operator-norm holomorphic invertible W(z) with W(t0)=I, P(z)W(z)=W(z)P(t0), and W(t) unitary for real t∈V.

## Proof sketch

Norm continuity gives ||P(z)-P(t0)||<1 locally. Use the normalized projection-pair formula with fixed P(t0) and moving P(z). Polynomial factors and the inverse-root family are holomorphic; the algebraic identities give invertibility for all complex z. For real t the orthogonal-pair theorem gives unitarity. At t0 the formula is I.

## Depends on

- [Holomorphic bounded-operator families](../bounded-holomorphy-and-graph-models/bounded-holomorphic-operator-family.md)
- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../bounded-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [The normalized projection-pair transport is invertible](normalized-projection-pair-transport.md)
- [The inverse-root series varies holomorphically](holomorphic-operator-inverse-root.md)
- [Close orthogonal projections have a canonical unitary transport](orthogonal-pair-unitary-transport.md)

## Sources

- Tosio Kato, *Perturbation Theory for Linear Operators*, corrected printing of the second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), II §4.2, Remark 4.4 and (4.18), p. 102 (analytic transport), with I §4.6, pp. 33–34 (norm-series formula). The Hilbert-space unitarity applies to the real parameter values, not to complex parameters.
- Barry Simon, *Unitaries permuting two orthogonal projections*, Linear Algebra and its Applications 528 (2017), 436–441, [author version](https://arxiv.org/abs/1703.05437v2), equations (1), (2) and (4), for Kato’s exact normalized operator and its analytic dependence on the two projections.
- Yan-Ni Dou, Wei-Juan Shi, Miao-Miao Cui and Hong-Ke Du, *General explicit descriptions for intertwining operators and direct rotations of two orthogonal projections*, Linear Algebra and its Applications 531 (2017), 575–591, [author version](https://arxiv.org/abs/1705.05870v1), §4, (22) and Theorem 4.3, for direct rotations on a Hilbert space without a dimension restriction. When the norm difference is less than one, the two obstruction subspaces in Theorem 4.3 vanish.
