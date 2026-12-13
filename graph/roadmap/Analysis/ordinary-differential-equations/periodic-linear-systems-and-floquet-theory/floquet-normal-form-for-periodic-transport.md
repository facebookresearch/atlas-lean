# Floquet normal form and exact amplification for transport around a circle

Let $a,q$ be real $C^1$, $L$-periodic functions, $L>0$, with $a>0$. Let $S(t)$ carry initial data to time $t$ for $u_t+a(x)u_x+q(x)u=0$ with periodic boundary conditions. Measure its norm on $L^2(0,L;dx)$, using **physical length**, not travel time. Set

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

The **least** constant $C$ for which $\|S(t)\|\le C e^{-\mu t}$ for every $t\ge0$ is $e^{\max H-\min H}$. The forward evolution is contractive at every time exactly when $2q(x)\ge a'(x)$ everywhere. Thus the sign of the averaged decay rate alone does not determine contractivity.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the input and output are periodic square-integrable classes. Since $X^\prime(y)=a(X(y))$, change of variables gives $\|Jf\|_{L^2(dy)}=\|f\|_{L^2(dx)}$, and dividing by the positive square root after the inverse change gives surjectivity.

## Proof depends on

- [Floquet transformation to a constant-coefficient system](floquet-transformation-to-a-constant-coefficient-system.md): along a characteristic $dx/dt=a(x)$ the phase moves with $dy/dt=1$, and $du/dt=-q(x)u$. Multiplying by $\sqrt{a(X(y))}$ adds the logarithmic derivative $a^\prime(X(y))/2$ to this last scalar rate. Thus the transformed amplitude obeys the scalar periodic ODE $g^\prime=-c(y)g$ along $y=y_0+t$. Its average coefficient is $\mu$, since $\int_0^P a^\prime(X(y))\,dy=\int_0^L a^\prime(x)/a(x)\,dx=0$. This proves periodicity of $H$. Explicitly the periodic change $g\mapsto e^{H}g$ reduces the ODE to constant rate $-\mu$, proving the formula on smooth data. The formula is bounded at every fixed time, respects composition, and so extends by density to $L^2$. It is strongly continuous: periodic translations are continuous in norm first on smooth data by uniform continuity, then on $L^2$ by density and isometry; the continuous phase multiplier converges uniformly to one at time zero.
- [Norm of an L² multiplication operator with measurable multiplier](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md): periodic translation is a surjective isometry. The norm is thus the essential supremum of the positive multiplier, which is its maximum by continuity and full support of length measure. It equals $e^{-\mu P}$ for $t=P$, when translation is also the identity. The largest possible difference $H(y-t)-H(y)$ is $\max H-\min H$; it is attained with $y$ a minimizer and a $t\in[0,P]$ that puts $y-t$ at a maximizer modulo $P$. Finally the multiplier also equals $\exp(-\int_{y-t}^{y}c(s)\,ds)$. If $c\ge0$ it never exceeds one for $t\ge0$; if $c$ is negative somewhere, a short interval inside the negative set has negative integral, giving norm strictly above one. To see why a positive average is insufficient, take $a\equiv1$, $L=2\pi$, $q(x)=1+2\cos x$: the average is one but $c(\pi)=-1$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=39), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.1.4, (2.1.6)–(2.1.7), printed p. 29, for the characteristic equations of transport with a right-hand side. The periodic travel-time change with its $L^2(dx)$ Jacobian, the monodromy, the optimal amplification constant, and the contractivity criterion are deductions here.
