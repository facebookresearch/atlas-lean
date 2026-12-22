# Product-space series for the Dirichlet Green kernel

On real $L^2(0,1)$ let $Au=-(pu')'+qu$ with domain $\{u\in H^2(0,1):u(0)=u(1)=0\}$, where $p\in C^1([0,1];\mathbb R)$ is strictly positive and $q\in C([0,1];\mathbb R)$. Let $u_1,u_2,\ldots$ be a real orthonormal eigenbasis, with $Au_n=\lambda_nu_n$ and $\lambda_n\to+\infty$. Fix a real $z$ outside the spectrum. Let $g_z$ be the real Green kernel on $[0,1]^2$ for $A-zI$, continuous on that square: integrating $g_z(x,y)f(y)$ in $y$ gives $((A-zI)^{-1}f)(x)$ almost everywhere. Then

$$
g_z(x,y)=\sum_{n=1}^{\infty}\frac{u_n(x)u_n(y)}{\lambda_n-z}
\quad\text{in }L^2\big((0,1)\times(0,1)\big).
$$

The denominator is $\lambda_n-z$ because this kernel inverts $A-zI$ rather than $zI-A$.

## Depends on

- [The space $L^2((0, 1))$](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/l2-unit-interval.md)
- [Sobolev class `W^{k,p}(U)`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Operator-norm resolvent series in Dirichlet eigenfunctions](operator-norm-resolvent-series-in-dirichlet-eigenfunctions.md): the Green operator is the negative of the displayed resolvent, so it acts by $(\lambda_n-z)^{-1}$ on $u_n$.
- [Operators determined by square-integrable kernels](../operators-and-kernel-norms.md): continuity on the closed unit square gives a square-integrable kernel. Transposition gives the adjoint kernel by Fubini; self-adjointness at real $z$ and uniqueness of the kernel class give symmetry almost everywhere.
- [Expansion of a real symmetric square-integrable kernel](expansion-of-a-real-symmetric-square-integrable-kernel.md): apply the kernel expansion in this real eigenbasis to obtain convergence in the product norm.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, §10.3, Definition 10.11 and (10.20)–(10.23), pp. 254–256](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=11), constructs the continuous Dirichlet Green kernel when the homogeneous Dirichlet problem has only the zero solution. [§10.5, (10.33)–(10.35), Theorem 10.30 and the expansion on pp. 268–271](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=25) gives the eigenbasis and the product-$L^2$ Green-kernel expansion; the Green operator for $A-zI$ is the negative of the resolvent for $zI-A$.

## Related topics

- [Green's kernel eigenfunction identity for sines](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/greens-kernel-integral-sine-eq.md): an explicit sine-mode calculation for the unshifted Dirichlet Laplacian.
