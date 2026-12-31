# Alternating round trips and bounded one-sided string reachability

Fix $L,c>0$. A real string on $0\lt x\lt L$ starts with zero displacement and velocity and satisfies

$$
u_{tt}=c^2u_{xx},\qquad u(0,t)=0,\qquad cu_x(L,t)=g(t).
$$

The normalized force uses the derivative in the increasing $x$ direction. On a finite horizon $T\ge0$, controls are real functions in $L^2(0,T)$ identified almost everywhere. An energy solution is the limit, uniformly in time in the energy norm, of classical solutions for smooth controls vanishing near zero and converging to $g$ in $L^2$. The boundary equations use characteristic time traces almost everywhere.

A state consists of $U\in H^1(0,L)$ with $U(0)=0$ and $V\in L^2(0,L)$. Here $U$ is the displacement, $U'$ its weak derivative and $V$ the velocity. No pointwise endpoint values of $V$ or $U'$ are imposed. Write $\tau=2L/c$. The phase profile of the state is

$$
y(\theta)=\begin{cases}
\tfrac12(V+cU')(L-c\theta),&0\lt\theta\lt L/c,\\
-\tfrac12(V-cU')(c\theta-L),&L/c\lt\theta\lt\tau.
\end{cases}
$$

**Reachability.** Each control has a unique energy solution depending continuously on the control. The squared energy norm of a state and the profile at time $T$ of a solution satisfy, respectively,

$$
E(U,V)=\tfrac12\int_0^L(V^2+c^2|U'|^2)\,dx=c\int_0^\tau y(\theta)^2\,d\theta,
$$

$$
y_T(\theta)=\sum_{k\ge0:\,\theta+k\tau\lt T}(-1)^k g(T-\theta-k\tau)
\quad\text{for almost every }\theta\in(0,\tau).
$$

Call the integer indices in this sum hits. Write $h_+(\theta)$ and $h_-(\theta)$ for the numbers of even and odd hits. Fix a cap $M>0$. A target with profile $y$ is reachable at $T$ by a control with $0\le g\le M$ almost everywhere if and only if

$$
-Mh_-(\theta)\le y(\theta)\le Mh_+(\theta)\quad\text{almost everywhere}.
$$

**Least horizon.** Without a prescribed impulse, the least time for the capped control is the essential supremum on $(0,\tau)$, taken in $[0,\infty]$, of

$$
t_*(\theta)=\begin{cases}
\theta+2(\lceil y(\theta)/M\rceil-1)\tau,&y(\theta)>0,\\
\theta+(2\lceil -y(\theta)/M\rceil-1)\tau,&y(\theta)\lt0,\\
0,&y(\theta)=0.
\end{cases}
$$

A finite least time is attained, including zero for the zero state. An infinite value rules out every finite horizon. This can occur even for finite-energy targets.

## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](../../../partial-differential-equations/wave-equation-on-the-line/classical-solution-of-the-wave-equation-on-the-line.md): the interior equation after scaling the speed to one.
- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Natural-valued floor and ceiling](../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md)
- [Essential supremum of a function](../../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md)

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](../../../partial-differential-equations/wave-equation-on-the-line/d-alembert-s-formula.md): traveling waves in the interior.
- [Nikodym’s characterization by absolute continuity on coordinate lines](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/sobolev-functions-on-coordinate-lines/nikodym-characterization-on-coordinate-lines.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Interval Sobolev membership from a locally absolutely continuous representative](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/sobolev-functions-on-coordinate-lines/interval-sobolev-membership-from-a-locally-absolutely-continuous-representative.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [A cutoff that rises from zero to one](../../../calculus-in-normed-spaces/smooth-maps/smooth-transition-functions/a-cutoff-that-rises-from-zero-to-one.md)
- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md)
- [Cauchy–Schwarz for finite sums](../../../../Algebra/big-operators/cauchy-schwarz-for-finite-sums/statement.md)

## Expansion

- Separate the characteristic time traces, the energy identity and the extension from smooth forces to square-integrable ones.
- Count the last hit of the required parity, distinguishing zero phases from nonzero phases at the threshold time.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=56), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, file dated 28 January 2026), §2.3.2, (2.3.2)–(2.3.7), printed p. 46 (not read; unverified), for the traveling variables $u_t\pm cu_x$; §2.6.3, printed p. 78 (not read; unverified), and §2.6.5, printed p. 82 (not read; unverified), for continuation on an interval and homogeneous end reflections.
- The controlled profile, energy identity, reachability criterion and least horizon are derived here.
