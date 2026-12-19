# Half-trace for a weighted periodic equation

Let $\ell>0$ and take real $\ell$-periodic coefficients $p\in C^1(\mathbb R)$ and $q,r\in C(\mathbb R)$, with $p,r>0$. For $z\in\mathbb C$ and the equation $-(py')'+qy=zry$, let $c(z,x),s(z,x)$ be the solutions whose Cauchy data $(y,py')$ at zero are $(1,0)$ and $(0,1)$ respectively. A prime denotes an $x$ derivative; a dot denotes a $z$ derivative. Define the one-period matrix and its half-trace by

$$M(z)=\begin{pmatrix}a&b\\ d&e\end{pmatrix}
=\begin{pmatrix}c(z,\ell)&s(z,\ell)\\p(\ell)c'(z,\ell)&p(\ell)s'(z,\ell)\end{pmatrix},\qquad \Delta(z)=\tfrac12(a+e).$$

The weighted Wronskian is $W_x(u,v)=p(x)(uv'-u'v)$. The real band set is $\{E\in\mathbb R:|\Delta(E)|\le1\}$, and the periodic or antiperiodic edge values considered here satisfy $\Delta(E)=1$ or $-1$, respectively.

## Depends on

- [Entire dependence of the principal matrix on the spectral parameter](../../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/entire-principal-matrix.md)
- [Regular Sturm–Liouville equation](../../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/regular-equation.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Wronskian](../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=187), AMS Graduate Studies in Mathematics 140, §5.3, pp. 153–154, (5.43)–(5.48); §5.6, pp. 176–177, (5.112)–(5.114), (5.119)–(5.121).

## Related topics

- [Floquet monodromy matrix and discriminant of a one-dimensional periodic Schrödinger equation](../../../../Physics/quantum-mechanics/electronic-models-in-solids/bloch-and-floquet-band-theory/periodic-schrodinger-floquet-monodromy.md): the one-dimensional Schrödinger convention there uses the full trace, twice the half-trace used here.
