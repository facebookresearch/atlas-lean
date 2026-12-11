# Compactness of the shifted Legendre inverse

Let $H=L^2((-1,1),dx)$ and let $A$ be the finite-energy order-zero Legendre realization. To specify the operator, write $e_n=P_n/\|P_n\|_2$, $\lambda_n=n(n+1)$, and use the orthonormal eigenbasis coordinates $u=\sum_{n\ge0}a_ne_n$. Its domain consists of the $u\in H$ with $\sum_{n\ge0}\lambda_n^2|a_n|^2<\infty$, and $Au=\sum_{n\ge0}\lambda_n a_n e_n$ there. With $I$ the identity on $H$, $(-I-A)^{-1}$ is compact: its image of the unit ball has compact closure in $H$.

## Depends on

- [Finite-energy Legendre problem](finite-energy-legendre-problem.md)
- [Associated Legendre functions on the interval](associated-legendre-functions-on-the-interval.md): $P_n=P_n^0$, the order-zero member.
- [Legendre polynomial eigenmodes](legendre-polynomial-eigenmodes.md): the normalized $P_n$ form the orthonormal eigenbasis whose coordinates specify $A$.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Legendre polynomial eigenmodes](legendre-polynomial-eigenmodes.md)
- [Compact diagonal operators on ℓ²](../../../integral-and-multiplication/diagonal-operators/is-compact-operator-diagonal-clm-iff.md): in the normalized eigenbasis the diagonal entries of the inverse are $-1/(1+\lambda_n)$, which tend to zero.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=29), World Scientific, §10.5, Example 10.32, p. 272, compactness assertion following (10.39) from the growth of the Legendre eigenvalues. For the diagonal operator domain and resolvent convention see the eigenbasis representation on printed p. 271.
