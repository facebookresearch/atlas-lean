# Interval diffusion coefficients from high-mode nodal grids

Fix a finite interval $[a,b]$ with $a<b$ and a known strictly positive weight $r\in C^2[a,b]$. In the Dirichlet equation

$$-(pu')'+qu=\lambda r u,\qquad u(a)=u(b)=0,$$

the unknowns are a strictly positive $p\in C^2[a,b]$ and a real $q\in C[a,b]$. These assumptions on $p$ and $r$ are stronger than those of a regular Sturm–Liouville equation, which asks only $p\in C^1[a,b]$ and $r\in C[a,b]$. For a sequence of nonzero real eigenfunctions observe only their **complete ordered zero grids**, endpoints included. Label a row $a=x_{n,0}<\cdots<x_{n,n}=b$ by its observed number $n$ of gaps. Assume these counts tend to infinity; consecutive modes, eigenfunction amplitudes and eigenvalues are not required.

Define the optical length and its normalized coordinate by

$$ L=\int_a^b\sqrt{r/p}\,dx,\quad Y(x)=L^{-1}\int_a^x\sqrt{r/p}\,ds,\quad X=Y^{-1}.$$

The linear interpolants through $(j/n,x_{n,j})$ converge uniformly to $X$. Thus the limiting quantiles give the entire function $Y$, although they do not give $L$. On $[0,1]$ put

$$ \chi(t)=\sqrt{r(X(t))X'(t)},\qquad Q(t)=L^2\frac{q(X(t))}{r(X(t))}+\frac{\chi''(t)}{\chi(t)},\qquad \bar Q=\int_0^1Q(t)\,dt,\qquad S(t)=\int_0^t(Q(v)-\bar Q)\,dv.$$

Let $y_{n,j}=Y(x_{n,j})$ and $\ell_{n,j}=y_{n,j+1}-y_{n,j}$. The two limits below are uniform along the observed rows, including the cells next to the endpoints:

$$\max_{0\le j<n}\ \sup_{y_{n,j}\le t\le y_{n,j+1}}\left|2\pi^2n^2(n\ell_{n,j}-1)-(Q(t)-\bar Q)\right|\longrightarrow0,$$

$$\max_{0\le j\le n}\left|2\pi^2 n^2(x_{n,j}-X(j/n))-X'(j/n)S(j/n)\right|\longrightarrow0.$$

The first limit recovers the centered potential from gap lengths after transforming the observed knots. The second uses the displacements of the **individual physical knots** and recovers the primitive with the indicated Jacobian.

For two such operators on the same weighted interval, compare complete grids along any common sequence of gap counts $n\to\infty$ and put $d_n=\max_j|x_{n,j}-\widetilde x_{n,j}|$. Then $d_n\to\|X-\widetilde X\|_\infty$. If $X=\widetilde X$, there is the sharper limit

$$2\pi^2 n^2 d_n\longrightarrow \|X'(S-\widetilde S)\|_\infty.$$

In particular $d_n=o(n^{-2})$ forces $\widetilde p=cp$, $\widetilde q=cq+dr$ with constants $c>0,d\in\mathbb R$. Conversely this change gives exactly the same family of grids. The order $O(n^{-2})$ alone does not force that equivalence. Exact grids determine just this affine class; knowing the associated eigenvalues $\lambda_n$ along the same subsequence fixes both constants and hence $p,q$. These statements concern exact asymptotics; differentiating a noisy quantile estimate is not claimed to be stable.

## Depends on

- [Regular Sturm–Liouville equation](../sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/regular-equation.md)
- [Regular Sturm–Liouville operator with separated boundary conditions](../sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/separated-boundary-operator.md)
- [Sine basis functions on $[0, 1]$](../green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md)

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Second derivative of a Dirichlet sine eigenfunction](../green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md)
- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Dirichlet eigenvalues of the Laplacian on the unit interval](../green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-laplacian-eigenvalue.md)

## Expansion

A good expansion links:

- a page for the Liouville transformation of the regular Sturm–Liouville equation to the normal form $-w''+Qw=\Lambda w$ on $[0,1]$ through the optical coordinate $Y$ (Teschl, §9.1, (9.1)–(9.2), for the differential expression and weighted space);
- a page showing that a nonzero Dirichlet eigenfunction has only simple, finitely many zeros, using [uniqueness for linear ODEs](../../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md);
- a page for the cell identity comparing $\Lambda$ with $(\pi/\ell)^2$ on each nodal gap, by integrating against a [Dirichlet sine eigenfunction](../green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md), and the bound $|\Lambda-\pi^2n^2|\le M$;
- a page for the expansion of the transformed gap lengths and the first displayed limit, using [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md);
- a page for the transformed knots and the physical knots: the second displayed limit and the uniform convergence of the interpolants to $X$;
- a page for the comparison of two operators: the limit of $d_n$ and the sharper limit when $X=\widetilde X$;
- a page showing that $d_n=o(n^{-2})$ forces $\widetilde p=cp$, $\widetilde q=cq+dr$, and that this change keeps the grids;
- Sturm's oscillation theorem for the regular Dirichlet problem (an eigenfunction with exactly $k-1$ interior zeros for each $k\ge1$), with the example showing that $O(n^{-2})$ does not force the affine relation;
- a page showing that the eigenvalues along the observed rows fix both constants.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=229), §9.1, (9.1)–(9.2), printed p. 217, for the differential expression and weighted space. The main result is derived here.
