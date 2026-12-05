# A scalar initial value reduces to a nonscalar leading Hermitian coefficient

Let H be a nonzero finite-dimensional complex Hilbert space, A(z) a holomorphic operator family near real t0 and self-adjoint for real t, with A(t0) scalar. Fix a unit vector e and set a(z)=⟨e,A(z)e⟩ using the conjugate-first inner product. Either A(z)=a(z)I near t0, or there are an integer q>=1 and a holomorphic family B(z), self-adjoint for real t, with A(z)=a(z)I+(z-t0)^q B(z) and B(t0) nonscalar.

## Proof sketch

The scalar a is holomorphic and real on the real axis. C=A-aI is holomorphic, satisfies C(t0)=0 and ⟨e,C(z)e⟩=0 identically. If its local Taylor coefficients all vanish, its Cauchy series makes C identically zero near t0. Otherwise take the least nonzero coefficient C_q and divide the Taylor series by (z-t0)^q to define B holomorphically at t0. The coefficients are self-adjoint by the preceding theorem, so B is self-adjoint for real t. B(t0)=C_q is nonzero and has ⟨e,C_qe⟩=0; a scalar operator with that quadratic value is zero, so C_q is nonscalar.

## Depends on

- [Holomorphic bounded-operator families](../bounded-holomorphy-and-graph-models/bounded-holomorphic-operator-family.md)
- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../bounded-operators/hilbert-adjoint-operator.md)
- [Finite-dimensional vector space](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Proof depends on

- [A holomorphic family self-adjoint on the real axis has self-adjoint Taylor coefficients](self-adjoint-holomorphic-taylor-coefficients.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), II §2.3 reduction process, printed pp. 81–83, and II §6.1 symmetry-preserving reduction and finite termination, printed p. 121; the unit-vector scalar normalization is an explicit finite-dimensional deduction of that recipe.
