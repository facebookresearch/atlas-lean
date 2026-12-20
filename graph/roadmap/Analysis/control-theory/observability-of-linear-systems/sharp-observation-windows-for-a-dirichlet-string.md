# Sharp observation constants for weighted endpoint measurements of a Dirichlet string

A string of length $L>0$ and wave speed $c>0$ satisfies $u_{tt}=c^2u_{xx}$ and $u(t,0)=u(t,L)=0$. For real initial states $(f,g)\in H^1_0(0,L)\times L^2(0,L)$ use the energy $E=\frac12\int_0^L(g^2+c^2|f'|^2)\,dx$. Let $a,b$ be nonnegative bounded measurable time weights of compact support, extended by zero outside the observation times. Measure the endpoint slopes (in the increasing spatial coordinate) with squared output norm

$$
 J=\int_{\mathbb R}\big(a(t)|c u_x(t,0)|^2+b(t)|c u_x(t,L)|^2\big)\,dt.
$$

For finite-energy states these slopes are time traces in $L^2_{\rm loc}$, not pointwise boundary values of an arbitrary $L^2$ spatial derivative. Put $P=2L/c$ and fold the two schedules onto one period:

$$
 W(s)=\sum_{k\in\mathbb Z}\big[a(s+kP)+b(s+P/2+kP)\big],\qquad 0\le s<P.
$$

The sharp lower and upper bounds for $J/E$ over nonzero states are $(4/c)\operatorname*{ess\,inf}W$ and $(4/c)\operatorname*{ess\,sup}W$, respectively. A bound is attained by a nonzero state exactly when its corresponding level set has positive length. The two weighted traces determine the initial state uniquely exactly when $W>0$ almost everywhere; recovery is bounded in energy norm exactly when $\operatorname*{ess\,inf}W>0$. In particular a single endpoint observed continuously on $[0,T]$ gives stable observation exactly for $T\ge 2L/c$; observing both on that interval gives it exactly for $T\ge L/c$, including the threshold times.

## Depends on

- [Fixed-end string problem with prescribed displacement and velocity](../../../Physics/waves-and-acoustics/standing-waves-and-harmonics/fixed-end-string-problem.md): $f$ is the initial displacement and $g$ the initial velocity. The factors $c$ multiplying both observed slopes fix the normalization of the constants.
- [Trace characterization of W^{1,p}_0(U)](../../function-spaces/sobolev-spaces-and-variational-foundations/trace-characterization-of-zero-boundary-sobolev.md): $f$ has an absolutely continuous representative with $f(0)=f(L)=0$ and weak derivative in $L^2$.
- [Essential supremum of a function](../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md): the essential bounds of $W$ ignore sets of length zero. The essential infimum is the negative essential supremum of $-W$.
- [Observability Gramian of a time-varying linear system](observability-gramian-time-varying.md): the outputs are the time functions $\sqrt a\,c u_x(\cdot,0)$ and $\sqrt b\,c u_x(\cdot,L)$, with joint squared norm $J$; stable observation means a positive lower bound for $J$ by the initial energy, not just a trivial kernel.

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](../../partial-differential-equations/wave-equation-on-the-line/d-alembert-s-formula.md): the travelling-wave form of the finite-energy solutions.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): every finite-energy state comes from a periodic travelling-wave profile of mean zero.
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): density of trigonometric profiles, which defines the endpoint traces on the energy space.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): test profiles supported where $W$ is close to its essential bounds.

## Expansion

A good expansion links:

- The travelling-wave form of finite-energy Dirichlet string states: each state corresponds to a unique $P$-periodic zero-mean profile $w\in L^2_{\rm loc}(\mathbb R)$, with $E=c\int_0^Pw^2$ (no page yet; odd continuation at fixed ends: Ivrii, §2.6.5, printed p. 82).
- The endpoint slopes as time traces in $L^2_{\rm loc}$: $cu_x(\cdot,0)=-2w$ and $cu_x(\cdot,L)=-2w(\cdot-P/2)$ (no page yet).
- The folding identity $J=4\int_0^PW\,w^2$ (no page yet).
- [D'Alembert's formula for the wave equation on the line](../../partial-differential-equations/wave-equation-on-the-line/d-alembert-s-formula.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Essential supremum of a function](../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md)
- [Observability Gramian of a time-varying linear system](observability-gramian-time-varying.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=92), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.5, printed p. 82, for odd continuation at fixed ends and the resulting spatial period $2L$. The main result is derived here.
