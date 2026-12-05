# A self-adjoint finite spectral cluster reduces to a holomorphic Hermitian matrix family

Let H be a nonzero complex Hilbert space and A(z) a holomorphic closed-operator family near a real t0, self-adjoint for real t. Let a real-centered resolvent circle isolate a finite-rank cluster P(z), of rank m at t0. Locally the cluster is represented on the fixed Hilbert space M0=P(t0)H by an operator-norm holomorphic family B(z), self-adjoint for real z, through a holomorphic transport unitary on the real interval. In any fixed orthonormal basis of M0, B(z) is a holomorphic matrix family that is Hermitian for real z. The case m=0 gives the zero-dimensional cluster.

## Proof sketch

The Riesz projections vary holomorphically and are orthogonal for real t. Apply local unitary transport W; its inverse V is holomorphic by the same explicit normalized projection-pair formula. Let i0:M0→H be the inclusion and let j0:H→M0 be P(t0) with its range corestricted to M0. The bounded moment A(z)P(z) is holomorphic by the Riesz-domain moment construction. Set B(z)=j0 V(z)[A(z)P(z)]W(z)i0. Intertwining gives W(z)i0(M0)⊂P(z)H⊂D(A(z)), and V transports the moment range back into M0. No preservation of the full moving operator domain is used. For real t, P is orthogonal, W unitary, and A self-adjoint, so B is self-adjoint on M0. Choose one fixed orthonormal basis of M0 to obtain the Hermitian matrix coordinates. M0=0 has an empty basis and gives the zero-dimensional family.

## Depends on

- [Separated Riesz projections vary holomorphically](../riesz-projections-and-eigenvalue-variation/holomorphic-riesz-projections.md)
- [The Riesz projection has bounded operator-domain range and commutes with A](../riesz-projections-and-eigenvalue-variation/riesz-projection-domain-and-commutation.md)
- [Holomorphic families of closed operators by a graph parametrization](../bounded-holomorphy-and-graph-models/holomorphic-closed-operator-graph-family.md)
- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)
- [The adjoint of a partial linear map](../../../partial-hilbert-operators/adjoint-of-a-partial-linear-map.md)
- [Every finite-dimensional real or complex inner product space has an orthonormal basis](../../../../../hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)

## Proof depends on

- [A holomorphic orthogonal-projection family has local unitary transport](local-holomorphic-unitary-projection-transport.md)
- [A real-centered Riesz circle of a self-adjoint operator gives an orthogonal projection](self-adjoint-riesz-projection-orthogonal.md)
- [Derivative of a compactly supported parameter integral](../../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/compact-parameter-frechet-integral.md)
- [A finite spectral cluster reduces to a fixed holomorphic matrix](../riesz-projections-and-eigenvalue-variation/finite-spectral-cluster-holomorphic-matrix-reduction.md)

## Sources

- Tosio Kato, *Perturbation Theory for Linear Operators*, corrected printing of the second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), VII §3.1, pp. 385–387, especially (3.1) and the real-axis unitary reduction on p. 386; the finite-multiplicity basis is transported as in the footnote on p. 387.
