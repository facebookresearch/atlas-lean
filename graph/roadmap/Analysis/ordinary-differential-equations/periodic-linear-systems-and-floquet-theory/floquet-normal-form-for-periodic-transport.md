# Floquet normal form and exact amplification for transport around a circle

Let $a,q$ be real $C^1$, $L$-periodic functions, $L>0$, with $a>0$. Consider $u_t+a(x)u_x+q(x)u=0$ with periodic boundary conditions. For every $C^1$, $L$-periodic initial datum $f$ it has a unique $C^1$ solution $u$ on $\mathbb R\times\mathbb R$ that is $L$-periodic in $x$ with $u(0,\cdot)=f$. For real $t$, the map $f\mapsto u(t,\cdot)$ extends to a bounded operator $S(t)$ on $L^2(0,L;dx)$ (periodic functions identified with their restrictions to $(0,L)$). Measure its norm on $L^2(0,L;dx)$, using **physical length**, not travel time. Set

$$
 y(x)=\int_0^x\frac{ds}{a(s)},\qquad P=y(L),\qquad X=y^{-1},\qquad \mu=\frac1P\int_0^L\frac{q(x)}{a(x)}\,dx.
$$

Use the increasing lifts to the line, so $X(y+P)=X(y)+L$. Define $c(y)=q(X(y))-a'(X(y))/2$ and $H(y)=\int_0^y(c(s)-\mu)\,ds$. Then $H$ is $P$-periodic. Under the unitary coordinate map $Jf(y)=\sqrt{a(X(y))}\,f(X(y))$, the evolution is similar by a periodic multiplier to translation with a constant decay rate:

$$
 (JS(t)J^{-1}g)(y)=e^{-\mu t-H(y)+H(y-t)}g(y-t).
$$

In particular the one-circuit map is $S(P)=e^{-\mu P}I$. For all real $t$,

$$
 \|S(t)\|=e^{-\mu t}\exp\!\left(\max_{y\bmod P}\{H(y-t)-H(y)\}\right).
$$

The **least** constant $C$ for which $\|S(t)\|\le C e^{-\mu t}$ for every $t\ge0$ is $e^{\max H-\min H}$. The forward evolution is contractive at every time, that is $\|S(t)\|\le1$ for every $t\ge0$, exactly when $2q(x)\ge a'(x)$ for every $x$. Thus the sign of the averaged decay rate alone does not determine contractivity.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Norm of an L² multiplication operator with measurable multiplier](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=39), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.1.4, (2.1.6)–(2.1.7), printed p. 29, for the characteristic equations of transport with a right-hand side. The main result is derived here.
