# A periodic moving Dirichlet wall that amplifies every nonzero string state

For every wave speed $c>0$, period $P>0$ and $0<q<1$, there is a smooth positive $P$-periodic length $L(t)$ with $L(0)=cP/2$ and $\sup_t|L'(t)|<c$ having the following property. Put $I=[-P/2,P/2]$. Take any real initial state $(f,h)\in H^1_0(0,L(0))\times L^2(0,L(0))$, with $f$ taken absolutely continuous. Evolve the real wave equation $u_{tt}=c^2u_{xx}$ on $0\le x\le L(t)$, $t\ge0$, with $u(t,0)=u(t,L(t))=0$, in d'Alembert form: $u(t,x)=V(t-x/c)-V(t+x/c)$, with velocity $u_t(t,x)=V'(t-x/c)-V'(t+x/c)$. Here $V$ is a real, locally absolutely continuous function on $[-P/2,\infty)$ such that $u(t,L(t))=0$ for every $t\ge0$, $u(0,x)=f(x)$ for $0\le x\le L(0)$, and $u_t(0,x)=h(x)$ for almost every $x$. Such a $V$ exists and is unique up to an additive constant, so $u$ and $u_t$ are determined by $(f,h)$. With $u_x(t,\cdot)$ the derivative of $x\mapsto u(t,x)$, set

$$
 E(t)=\tfrac12\int_0^{L(t)} (|u_t(t,x)|^2+c^2|u_x(t,x)|^2)\,dx.
$$

Define $w\in L^2(I)$ by $w(-x/c)=(h(x)-cf'(x))/2$ and $w(x/c)=(-h(x)-cf'(x))/2$ for $0<x<cP/2$, and put

$$
 A=c\int_I w(s)^2\cos^2(\pi s/P)\,ds,\qquad B=c\int_I w(s)^2\sin^2(\pi s/P)\,ds.
$$

Then $A,B\ge0$ and

$$
 E(nP)=Aq^{-n}+Bq^n,\qquad A+B=E(0),\qquad n=0,1,2,\ldots .
$$

For **each fixed nonzero state**, both coefficients are positive and $q^nE(nP)\to A>0$. This is not a uniform lower growth estimate at rate $q^{-n}$. At each fixed $n\ge1$, the infimum and supremum of $E(nP)/E(0)$ over nonzero initial states are $q^n$ and $q^{-n}$ respectively; neither is attained. In particular some states lose energy over the specified $n$ periods. Since the length at $nP$ equals its initial value, the operator from the initial to the final state, in the norm $\sqrt{2E}$, has norm exactly $q^{-n/2}$.

## Depends on

- [Wave Energy](../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-energy.md)
- [Sobolev space $H^1_0(U)$](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)

## Proof depends on

- [Trace characterization of W^{1,p}_0(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/trace-characterization-of-zero-boundary-sobolev.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Related topics

- [D'Alembert's formula for the wave equation on the line](../../../partial-differential-equations/wave-equation-on-the-line/d-alembert-s-formula.md)
- [Riemann invariants and characteristic coordinates for 2×2 hyperbolic systems](riemann-invariants-and-characteristic-coordinates.md)

## Expansion

A good expansion links:

- A page constructing the wall: with $g(s)=-P/2+\int_{-P/2}^s q\,(\cos^2(\pi\sigma/P)+q^2\sin^2(\pi\sigma/P))^{-1}\,d\sigma$ and $F=P+g$, the curve $t=(s+F(s))/2$, $L=c(F(s)-s)/2$ is the graph of a smooth positive $P$-periodic $L$ with $L(0)=cP/2$ and $|L'|\le c(1-q)/(1+q)$.
- A page stating that $(f,h)\mapsto w$ is a linear bijection from $H^1_0(0,cP/2)\times L^2(0,cP/2)$ onto the real mean-zero functions in $L^2(I)$, and that the d'Alembert profile $V$ exists, is unique up to a constant and satisfies $V(F(s))=V(s)$ for $s\ge-P/2$.
- A page stating the energy identity $E(t)=c\int_{t-L(t)/c}^{t+L(t)/c}V'(y)^2\,dy$ for the d'Alembert form.
- A page stating that the $n$-th iterate of $F$ satisfies $1/(F^n)'(s)=q^{-n}\cos^2(\pi s/P)+q^n\sin^2(\pi s/P)$ on $I$.
- A page stating the one-dimensional description of $H^1_0(0,\ell)$: the absolutely continuous functions with derivative in $L^2$ that vanish at $0$ and $\ell$.
- [Trace characterization of W^{1,p}_0(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/trace-characterization-of-zero-boundary-sobolev.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=56), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.3.2, (2.3.2)–(2.3.7), printed p. 46, for traveling profiles; §2.6, Example 2.6.6, (2.6.21)–(2.6.27), printed pp. 72–73, for tracing profiles at the straight spatial Neumann wall in that example; §9.2.1, (9.2.2), printed p. 289, for the wave energy density and local law. The main result is derived here.
