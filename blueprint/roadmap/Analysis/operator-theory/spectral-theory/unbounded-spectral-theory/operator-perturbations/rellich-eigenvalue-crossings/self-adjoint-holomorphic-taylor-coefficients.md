# A holomorphic family self-adjoint on the real axis has self-adjoint Taylor coefficients

Let A(z) be operator-norm holomorphic on a disk about real t0 in the bounded operators on a complex Hilbert space. If A(t)*=A(t) for real t in that disk and A(z)=sum_(q>=0)(z-t0)^q A_q, then every A_q is self-adjoint.

## Proof sketch

The operator Taylor series can be differentiated termwise on smaller disks. Complex derivatives restrict to real derivatives along the real interval. Since adjoint is continuous real-linear and the family is fixed by adjoint there, all real derivatives at t0 are self-adjoint. Dividing the q-th derivative by the real number q! gives A_q. This also covers a zero Hilbert space.

## Depends on

- [Holomorphic bounded-operator families](../bounded-holomorphy-and-graph-models/bounded-holomorphic-operator-family.md)
- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../bounded-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), II §6.1 the symmetric Taylor series and reflection identity (6.1)–(6.2), printed p. 120; explicit real-derivative identification of the coefficients.
