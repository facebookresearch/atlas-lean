# The two-endpoint resolvent of the Dirichlet Laplacian on an interval

On complex $L^2(0,\pi)$ take $Au=-u''$ on the domain of $H^2(0,\pi)$ functions with $u(0)=u(\pi)=0$. Endpoint values use the representative for which $u$ and $u'$ are absolutely continuous. The eigenvalues are $n^2$ for $n=1,2,\ldots$; each eigenspace is the complex span of $x\mapsto\sin(nx)$.

For $z\in\mathbb C$, put $S_z(s)=\sin(ks)/k$ if $k^2=z\ne0$ and $S_0(s)=s$. The quotient is independent of the choice of square root. For every $z$ outside the listed eigenvalues the bounded inverse of $A-zI$ on $L^2(0,\pi)$ is the integral operator with kernel

$$G_z(x,y)=\frac{S_z(\min(x,y))\,S_z(\pi-\max(x,y))}{S_z(\pi)}.$$

In particular zero is in the resolvent set: $G_0(x,y)=\min(x,y)(\pi-\max(x,y))/\pi$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the measure on the interval is Lebesgue measure.
- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): $H^2=W^{2,2}$; on this bounded interval the absolutely continuous representatives of $u$ and $u^\prime$ have $u^{\prime\prime}\in L^2$.
- [Eigenspace of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md): here the eigenspace at $z$ consists of the domain vectors satisfying $Au=zu$.
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/bounded-linear-operator.md): the resolvent is bounded on the Hilbert space even though its range lies in the differential-operator domain.

## Proof depends on

- [Carathéodory solutions of linear systems with locally integrable inputs](../../linear-systems-and-fundamental-matrices/caratheodory-solutions-of-linear-systems-with-locally-integrable-inputs.md): given $f\in L^2\subset L^1$, solve $u^{\prime\prime}+zu=-f$ with $u(0)=0$, $u^\prime(0)=c$. Variation of constants for $(u,u^\prime)$ gives $u(x)=cS_z(x)-\int_0^x S_z(x-y)f(y)\,dy$: $S_z(0)=0$, $S_z^\prime(0)=1$, $S_z^{\prime\prime}=-zS_z$. Use real and imaginary parts for the real-system formulation. This gives absolutely continuous $u,u^\prime$ and $u^{\prime\prime}=-zu-f\in L^2$. In the homogeneous case the second endpoint allows nonzero $c$ exactly when $S_z(\pi)=0$, i.e. when $k$ is a nonzero integer. This gives the stated eigenspaces.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): otherwise $u(\pi)=0$ determines $c=\int_0^\pi S_z(\pi-y)f(y)\,dy/S_z(\pi)$. Substitution gives the displayed kernel for $x\le y$ directly. For $x\ge y$ use $S_z(x)S_z(\pi-y)-S_z(\pi)S_z(x-y)=S_z(y)S_z(\pi-x)$, by the sine addition formula (direct multiplication at $z=0$). The continuous kernel on the compact square satisfies $\|u\|_2\le\pi\sup|G_z|\,\|f\|_2$. The construction solves the inhomogeneous problem for every $f$, and uniqueness of its homogeneous problem makes this a two-sided inverse.

## Related topics

- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $[0, \pi]$](../../dirichlet-eigenvalues-eq-nat-sq.md): real-valued ODE characterization of the eigenvalues; it does not compute the inverse kernel.
- [Green's kernel of the Dirichlet Laplacian on $[0, 1]$](../../green-s-operator-of-the-dirichlet-laplacian-on-0/greens-kernel.md): zero spectral parameter on the unit interval.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=100), AMS Graduate Studies in Mathematics 157 (2014), §2.4. The eigenvectors, eigenvalues and resolvent calculation is posed as an exercise in Problem 2.21, printed p. 88; the Dirichlet realization and its domain are given in §2.3, (2.52)–(2.59), pp. 78–79.
