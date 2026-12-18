# The two-endpoint resolvent of the Dirichlet Laplacian on an interval

On complex $L^2(0,\pi)$ take $Au=-u''$ on the domain of $H^2(0,\pi)$ functions with $u(0)=u(\pi)=0$. Endpoint values use the representative for which $u$ and $u'$ are absolutely continuous. The eigenvalues are $n^2$ for $n=1,2,\ldots$; each eigenspace is the complex span of $x\mapsto\sin(nx)$.

For $z\in\mathbb C$, put $S_z(s)=\sin(ks)/k$ if $k^2=z\ne0$ and $S_0(s)=s$. The quotient is independent of the choice of square root. For every $z$ outside the listed eigenvalues the bounded inverse of $A-zI$ on $L^2(0,\pi)$ is the integral operator with kernel

$$G_z(x,y)=\frac{S_z(\min(x,y))\,S_z(\pi-\max(x,y))}{S_z(\pi)}.$$

In particular zero is in the resolvent set: $G_0(x,y)=\min(x,y)(\pi-\max(x,y))/\pi$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the measure on the interval is Lebesgue measure.
- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): $H^2=W^{2,2}$; on this bounded interval the absolutely continuous representatives of $u$ and $u^\prime$ have $u^{\prime\prime}\in L^2$.
- [Eigenspace of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md): here the eigenspace at $z$ consists of the domain vectors satisfying $Au=zu$.
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/bounded-linear-operator.md): the inverse of $A-zI$ is bounded as an operator on $L^2(0,\pi)$.

## Proof depends on

- [Carathéodory solutions of linear systems with locally integrable inputs](../../linear-systems-and-fundamental-matrices/caratheodory-solutions-of-linear-systems-with-locally-integrable-inputs.md): existence and uniqueness for the second-order equation with integrable forcing.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the bound on the integral operator.

## Related topics

- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $[0, \pi]$](../../dirichlet-eigenvalues-eq-nat-sq.md): real-valued ODE characterization of the eigenvalues; it does not compute the inverse kernel.
- [Green's kernel of the Dirichlet Laplacian on $[0, 1]$](../../green-s-operator-of-the-dirichlet-laplacian-on-0/greens-kernel.md): zero spectral parameter on the unit interval.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=100), AMS Graduate Studies in Mathematics 157 (2014), §2.4, Problem 2.21, printed p. 88, for the operator on $(0,\pi)$, which the book poses as an exercise; §2.3, (2.52)–(2.59), pp. 78–79, for the Dirichlet realization and its domain. The main result is derived here.
