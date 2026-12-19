# Compactness of the shifted Legendre inverse

Let $A$ be the operator for the finite-energy order-zero Legendre eigenproblem on $(-1,1)$. Its shifted inverse $(-I-A)^{-1}$ is compact on $L^2((-1,1),dx)$.

## Depends on

- [Finite-energy Legendre problem](finite-energy-legendre-problem.md)
- [Associated Legendre functions on the interval](associated-legendre-functions-on-the-interval.md): $P_n=P_n^0$, the order-zero member.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Legendre polynomial eigenmodes](finite-energy-legendre-polynomial-basis.md)
- [Compact diagonal operators on ℓ²](../../../integral-and-multiplication/diagonal-operators/is-compact-operator-diagonal-clm-iff.md): in the normalized eigenbasis the diagonal entries of the inverse are $-1/(1+\lambda_n)$, which tend to zero.

## Expansion

Specify the spectral realization on the Legendre basis, with its Hilbert space, diagonal domain and action, before using a bounded shifted inverse. The pointwise differential equation alone does not define the unbounded operator.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, §10.5, Example 10.32, p. 272](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=29), World Scientific (2001). Following (10.39), the example gives the Legendre eigenvalues and concludes that the shifted inverse is compact from their growth.
