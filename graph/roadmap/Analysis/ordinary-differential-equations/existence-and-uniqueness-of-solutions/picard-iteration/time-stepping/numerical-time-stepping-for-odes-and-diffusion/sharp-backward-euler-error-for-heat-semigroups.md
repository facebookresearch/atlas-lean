# Sharp backward Euler error for heat semigroups

Let $A$ be a nonnegative self-adjoint operator on a separable complex Hilbert space $H$, possibly unbounded: $\langle Au,u\rangle\ge0$ for every $u$ in its domain. For $t>0$ and an integer $n\ge1$, compare $n$ backward Euler steps of length $t/n$ for $u'=-Au$ with the exact evolution:

$$
 D_n(t)=\left[(I+(t/n)A)^{-1}\right]^n-e^{-tA}.
$$

Here $e^{-tA}$ is defined by the Borel functional calculus of $A$, and $(I+(t/n)A)^{-1}$ is the inverse of $I+(t/n)A$, a bounded operator defined on all of $H$. Let $x_n$ be the unique positive solution of $(n+1)\log(1+x_n/n)=x_n$. Then

$$
 D_n(t)\ge0,\qquad \|D_n(t)\|\le \frac{x_ne^{-x_n}}{n}<\frac{2e^{-2}}{n},
$$

where $D_n(t)\ge0$ means $\langle D_n(t)u,u\rangle\ge0$ for every $u\in H$, and $\|\cdot\|$ is the operator norm on $H$.

The first upper bound is attained in operator norm by $A=-\Delta$ on $L^2(\mathbb R^d)$ with domain $H^2(\mathbb R^d)$, $d\ge1$, for **every** $t>0$ and $n$: then $\|D_n(t)\|=x_ne^{-x_n}/n$. Moreover $x_n\to2$. Hence $2e^{-2}$ is the least constant $C$ such that $\|D_n(t)\|\le C/n$ for all $A,t,n$ as above, although the bound with this single constant is strict at each finite $n$. Since these are operator-norm bounds on all of $H$, no regularity of the initial vector, such as membership in the domain of $A$, is required.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Fourier realization of the negative Laplacian](../../../../../operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md)
- [Spectral integration against a projection-valued measure](../../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Proof depends on

- [Multiplication representation of a self-adjoint operator](../../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)
- [Fourier realization of the negative Laplacian](../../../../../operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md)

## Expansion

A good expansion links:

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md), for writing $D_n(t)$ as multiplication by $f_n(ta)$ with $f_n(x)=(1+x/n)^{-n}-e^{-x}$;
- a page stating that the multiplier of a nonnegative self-adjoint operator in such a representation is nonnegative almost everywhere, and that $(I+hA)^{-1}$ is then multiplication by $1/(1+ha)$;
- a page computing the maximum of $f_n$ on $[0,\infty)$ as $x_ne^{-x_n}/n$, attained at $x_n$;
- a page stating that $2<x_n$ and $x_n\to2$;
- a page stating that the operator norm of multiplication by a continuous bounded function on $L^2(\mathbb R^d)$ is its supremum, for the attainment by $-\Delta$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=210), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.6, (3.51), printed p. 109, for the spectral resolution of a self-adjoint operator and the functional calculus that defines $e^{-tA}$; §7.3, (7.31)–(7.32) and Theorem 7.17, (7.33), printed p. 198, for the free Laplacian $-\Delta$ on $L^2(\mathbb R^d)$ and its Fourier realization. The main result is derived here.
