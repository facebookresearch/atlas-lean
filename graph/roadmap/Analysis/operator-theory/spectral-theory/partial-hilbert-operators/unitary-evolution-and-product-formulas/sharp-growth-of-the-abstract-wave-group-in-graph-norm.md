# Sharp growth of the abstract wave group in the graph norm

Let $H$ be a nonnegative self-adjoint operator on a nonzero separable complex Hilbert space $X$, let $\sqrt H$ be its nonnegative self-adjoint square root, and put $E=D(\sqrt H)\oplus X$. Functions of $H$ are defined by spectral integration against its projection-valued measure; the quotient $\sin(t\sqrt\lambda)/\sqrt\lambda$ is assigned its continuous value $t$ at $\lambda=0$. For real $t$, define $V(t)$ on $E$ by

$$
V(t)(f,v)=\Big(\cos(t\sqrt H)f+\frac{\sin(t\sqrt H)}{\sqrt H}v,\ -\sqrt H\sin(t\sqrt H)f+\cos(t\sqrt H)v\Big).
$$

For data $(f,v)\in D(H)\oplus D(\sqrt H)$, the first component $u(t)$ of $V(t)(f,v)$ solves $u^{\prime\prime}+Hu=0$ with $u(0)=f$ and $u'(0)=v$, and the second component is $u'(t)$. Give $E$ the inhomogeneous graph norm

$$
\|(f,v)\|_E^2=\|f\|^2+\|\sqrt H f\|^2+\|v\|^2.
$$

For every real $t$ the operator norm satisfies

$$
\|V(t)\|_{E\to E}\le \frac{\sqrt{4+t^2}+|t|}{2}.
$$

If $0\in\sigma(H)$, equality holds at every $t$, whether or not $H$ has a zero eigenvector. If instead $\delta=\inf\sigma(H)>0$, put $d=1/\sqrt{\delta(1+\delta)}$. Then $\|V(t)\|_{E\to E}\le(\sqrt{4+d^2}+d)/2$ for all $t$. Thus this group is uniformly bounded in the graph norm exactly when the spectrum is separated from zero.

## Depends on

- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](../../../symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md)
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)
- [The spectral norm is the largest singular value](../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md)

## Expansion

A good expansion links these prerequisites:

- The spectrum of a multiplication operator: in the multiplication representation by a function $m$, a real $\lambda$ lies in $\sigma(H)$ exactly when $\{|m-\lambda|<\varepsilon\}$ has positive measure for every $\varepsilon>0$.
- The spectrum of a nonnegative self-adjoint operator on a nonzero space is nonempty, closed and contained in $[0,\infty)$.
- A multiplication operator by a bounded measurable $2\times2$ matrix function on $L^2(\mu;\mathbb C^2)$ has norm at most the essential supremum of the pointwise matrix norms.
- Strong differentiability of the spectral propagator on $D(H)\oplus D(\sqrt H)$ (Teschl, Problem 5.3, printed pp. 148–149).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=160), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.1, printed pp. 148–149: the abstract wave equation, its first-order form (5.9) and the propagator (5.10), with data in $D(H)\oplus D(\sqrt H)$ as in Problem 5.3; see also (5.8).

The main result is derived here.
