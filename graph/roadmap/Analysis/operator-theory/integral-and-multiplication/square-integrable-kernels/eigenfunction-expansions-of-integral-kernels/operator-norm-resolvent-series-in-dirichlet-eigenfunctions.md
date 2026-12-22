# Operator-norm resolvent series in Dirichlet eigenfunctions

On real $L^2(0,1)$ let $Au=-(pu')'+qu$ with domain $\{u\in H^2(0,1):u(0)=u(1)=0\}$, where $p\in C^1([0,1];\mathbb R)$ is strictly positive and $q\in C([0,1];\mathbb R)$. Let $u_1,u_2,\ldots$ be a real orthonormal eigenbasis, with $Au_n=\lambda_nu_n$ and $\lambda_n\to+\infty$. Fix a real $z$ outside the spectrum, so that $zI-A$ has a bounded inverse. Write $P_nf=u_n\int_0^1u_n(y)f(y)\,dy$ for orthogonal projection onto the $n$th eigenfunction. Then the resolvent has the expansion

$$
(zI-A)^{-1}=\lim_{N\to\infty}\sum_{n=1}^N\frac{P_n}{z-\lambda_n}
$$

in operator norm on $L^2(0,1)$.

## Depends on

- [The space $L^2((0, 1))$](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/l2-unit-interval.md)
- [Sobolev class `W^{k,p}(U)`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Bounded diagonal operator on a Hilbert basis](../../diagonal-operators/diagonal-operator.md)

## Proof depends on

- [Series formula for a diagonal operator](../../diagonal-operators/diagonal-operator-eq-tsum.md): the inverse acts on $u_n$ by $(z-\lambda_n)^{-1}$, so its action on any input is given by the corresponding diagonal series.
- [Operator norm of a diagonal operator](../../diagonal-operators/norm-diagonal-clm.md): applies to a truncated diagonal tail in eigenbasis coordinates.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, §10.5, (10.33)–(10.35), Theorem 10.30 and its proof, pp. 268–270](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=25), for the regular Dirichlet realization and eigenbasis; [p. 271](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=28) gives the projection series and its operator-norm convergence for each fixed resolvent parameter.

## Related topics

- [Spectral decomposition of the Dirichlet Green's operator](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/greens-operator-eigendecomposition.md): this is the zero-potential sine-basis inverse of the Dirichlet Laplacian at zero, with the sign convention for the Green operator.
