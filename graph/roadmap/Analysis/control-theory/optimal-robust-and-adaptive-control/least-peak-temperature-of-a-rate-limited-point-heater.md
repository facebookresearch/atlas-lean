# Least peak temperature of a rate-limited point heater

On the infinite line with diffusivity $\kappa>0$ and zero initial temperature, a point source at the origin must inject a prescribed mass of heat $Q$ by time $T>0$. A schedule is a measurable rate $j(t)$, $0\le j(t)\le c(t)$ almost everywhere on $[0,T]$, with $\int_0^T j=Q$; no instantaneous impulses are allowed. The cap $c$ is bounded, nonnegative and nondecreasing. We minimize the peak temperature at the source. Rates are identified up to equality almost everywhere. The source point is the hottest point in space at every time.

The following formula works for all scalar Abel responses

$$Y_j(t)=\int_0^t (t-s)^{\beta-1}j(s)\,ds,\qquad 0<\beta<1.$$

Extend $j$ by zero after $T$. Its response peak is $\sup_{t\ge0} Y_j(t)=\sup_{0\le t\le T}Y_j(t)$, since after switch-off the positive kernel decreases with time. The physical temperature at the source is $Y_j/\sqrt{4\pi\kappa}$ for $\beta=1/2$. Write $C=Y_c$ for the full-rate response, $B_\beta=\int_0^1 v^{\beta-1}(1-v)^{-\beta}\,dv$, and let $M\ge0$ be a proposed ceiling on $Y_j$. **The maximum deliverable mass at that ceiling** is

$$Q_{\max}(M)=\frac1{B_\beta}\int_0^T\frac{\min(C(t),M)}{(T-t)^\beta}\,dt.$$

It is attained by a unique rate with response $V_M(t)=\min(C(t),M)$. Take the unique ceiling $M\in[0,C(T)]$ satisfying $Q_{\max}(M)=Q$ for $0\le Q\le\int c$; no other budget is feasible. The minimum response peak is $M$. For $\beta=1/2$ the minimum peak temperature at the source is $M/\sqrt{4\pi\kappa}$. The unique schedule is

$$ j_*(t)=\frac1{B_\beta}\int_{[0,t)}(t-s)^{-\beta}\,dV_M(s)\qquad\text{almost everywhere}.$$

In particular it runs at the full cap until the ceiling is reached, then tapers to maintain $Y_j=M$ (source temperature $M/\sqrt{4\pi\kappa}$ for $\beta=1/2$). With zero budget it is zero and with the full budget it equals $c$. For a constant cap $c=J>0$ and $\beta=1/2$, the switching time is $a=(M/(2J))^2$. Before $a$ the rate is $J$ and after $a$ it is $(2J/\pi)\arcsin\sqrt{a/t}$.

Among schedules of the same budget, convergence of the peaks to the minimum forces convergence of the responses in $L^1((T-t)^{-\beta}dt)$ and uniform convergence of the cumulative delivered masses on $[0,T]$. It does **not** in general force strong $L^1$ convergence of the rates themselves, even at constant cap.

## Depends on

- [Heat Duhamel](../../partial-differential-equations/parabolic-equations/heat-kernel-duhamel-integral/heat-duhamel.md)

## Proof depends on

- [Fundamental solution of the heat equation](../../partial-differential-equations/parabolic-equations/heat-equation/heat-kernel.md)
- [The beta integral in terms of the gamma function](../../special-functions/gamma-function/gamma-beta-relation.md)

## Expansion

A good expansion links:

- the temperature of a point source on the line as the limit of Duhamel's integral for concentrating sources, $\int_0^tG_{t-s}(x)j(s)\,ds$ with the Gaussian kernel $G_s$;
- the complementary Abel kernel identity $\int_u^t(t-s)^{-\beta}(s-u)^{\beta-1}ds=B_\beta$ and the resulting mass identity $\int_0^tj=B_\beta^{-1}\int_0^t(t-s)^{-\beta}Y_j(s)\,ds$;
- the Abel inversion of a continuous nondecreasing response $V$ with $V(0)=0$ by the Stieltjes formula for $j_*$, and injectivity of $j\mapsto Y_j$ on integrable rates;
- Hölder continuity of $Y_j$ for bounded $j$;
- a uniform bound $\omega^{-\beta}$ on truncated oscillatory Abel integrals $\int_A^B r^{\beta-1}e^{i\omega r}dr$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=114), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.1.3, (3.1.18)–(3.1.20), printed pp. 104–105, for the inhomogeneous whole-line heat convolution; §3.2.1, (3.2.2)–(3.2.3), printed p. 106, for the Gaussian kernel and the initial-value convolution.
- The main result is derived here.
