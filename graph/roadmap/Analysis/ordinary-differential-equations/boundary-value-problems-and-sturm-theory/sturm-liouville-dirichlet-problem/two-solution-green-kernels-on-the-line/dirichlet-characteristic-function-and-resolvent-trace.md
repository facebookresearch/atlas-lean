# Dirichlet resolvent trace from the logarithmic derivative of an endpoint value

Fix $L>0$ and a real continuous potential $q$ on $[0,L]$. Let $A=-d^2/dx^2+q$ on complex $L^2(0,L)$ with domain $H^2(0,L)\cap H^1_0(0,L)$. Let $s(z,x)$ solve $-s''+qs=zs$ with $s(z,0)=0$, $s'(z,0)=1$, and put $D(z)=s(z,L)$. Here primes on solutions denote spatial derivatives, while $D'(z)$ differentiates **energy**. For every $z$ in the resolvent set of $A$, $D(z)\ne0$ and the resolvent is trace class, with

$$
 \operatorname{tr}(A-zI)^{-1}=\int_0^L G(z,x,x)\,dx=-\frac{D'(z)}{D(z)}.
$$

Here $r(z,x)$ solves the same equation with $r(z,L)=0$ and $r'(z,L)=-1$, and $G(z,x,y)=s(z,\min\{x,y\})\,r(z,\max\{x,y\})/D(z)$ is the continuous Dirichlet Green kernel with respect to ordinary length, so that $((A-zI)^{-1}f)(x)=\int_0^L G(z,x,y)f(y)\,dy$. Its diagonal value $G(z,x,x)$ is the value of this continuous formula at $x=y$, not that of an arbitrary almost-everywhere representative. The logarithmic derivative needs no choice of a logarithm; its minus sign corresponds to $(A-zI)^{-1}$ rather than $(zI-A)^{-1}$.

## Depends on

- [Trace-class operators on an arbitrary Hilbert space](../../../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md)
- [The trace-class ideal and its basis-independent cyclic trace](../../../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md)
- [Green kernel of the regular Sturm–Liouville resolvent](../regular-sturm-liouville-spectral-theory/green-kernel-resolvent.md)

## Proof depends on

- [Spectral decomposition of the Dirichlet Green's operator](../../green-s-operator-of-the-dirichlet-laplacian-on-0/greens-operator-eigendecomposition.md)
- [Entire dependence of the principal matrix on the spectral parameter](../regular-sturm-liouville-spectral-theory/entire-principal-matrix.md)
- [Eigenvalues as zeros of the boundary Wronskian](../regular-sturm-liouville-spectral-theory/zeros-of-the-boundary-wronskian.md)

## Expansion

A good expansion links pages for:

- the Dirichlet operator $-d^2/dx^2+q$ on $L^2(0,L)$ with domain $H^2(0,L)\cap H^1_0(0,L)$, and its resolvent set;
- the trace-class property of the free Dirichlet inverse on $[0,L]$, from its sine eigenbasis with eigenvalues $L^2/(n\pi)^2$;
- the trace of a trace-class integral operator on $L^2(0,L)$ with continuous kernel, as the integral of the kernel's diagonal;
- the equation $-v''+(q-z)v=s$, $v(0)=v'(0)=0$, for the energy derivative $v=\partial_z s$;
- the integrated Lagrange identity $\int_0^L r(z,x)s(z,x)\,dx=-D'(z)$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=236), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §9.2, Lemma 9.7, (9.27)–(9.28), printed p. 224, for the two-solution Dirichlet Green kernel $G$. The main result is derived here.
