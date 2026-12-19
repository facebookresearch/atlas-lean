# Least peak temperature of a rate-limited point heater

On the infinite line with diffusivity $\kappa>0$ and zero initial temperature, a point source at the origin must inject a prescribed mass of heat $Q$ by time $T>0$. A schedule is a measurable rate $j(t)$, $0\le j(t)\le c(t)$ almost everywhere on $[0,T]$, with $\int_0^T j=Q$; no instantaneous impulses are allowed. The cap $c$ is bounded, nonnegative and nondecreasing. We minimize the peak temperature at the source. Rates are identified up to equality almost everywhere. The same source point is hottest in space at every time, since the Gaussian is maximal at its center and the rate is nonnegative.

The following formula works for all scalar Abel responses

$$Y_j(t)=\int_0^t (t-s)^{\beta-1}j(s)\,ds,\qquad 0<\beta<1.$$

The physical temperature at the source is $Y_j/\sqrt{4\pi\kappa}$ for $\beta=1/2$. Write $C=Y_c$ for the full-rate response, $B_\beta=\int_0^1 v^{\beta-1}(1-v)^{-\beta}\,dv$, and let $M\ge0$ be a proposed ceiling on $Y_j$. **The maximum deliverable mass at that ceiling** is

$$Q_{\max}(M)=\frac1{B_\beta}\int_0^T\frac{\min(C(t),M)}{(T-t)^\beta}\,dt.$$

It is attained by a unique rate with response $V_M(t)=\min(C(t),M)$. Take the unique ceiling $M\in[0,C(T)]$ satisfying $Q_{\max}(M)=Q$ for $0\le Q\le\int c$; no other budget is feasible. The least peak is $M$, and the unique schedule is

$$ j_*(t)=\frac1{B_\beta}\int_{[0,t)}(t-s)^{-\beta}\,dV_M(s)\qquad\text{almost everywhere}.$$

In particular it runs at the full cap until the ceiling is reached, then tapers to maintain that temperature. With zero budget it is zero and with the full budget it equals $c$. For a constant cap $c=J>0$ and $\beta=1/2$, the switching time is $a=(M/(2J))^2$. Before $a$ the rate is $J$ and after $a$ it is $(2J/\pi)\arcsin\sqrt{a/t}$.

Among schedules of the same budget, convergence of the peaks to the minimum forces convergence of the responses in $L^1((T-t)^{-\beta}dt)$ and uniform convergence of the cumulative delivered masses on $[0,T]$. It does **not** in general force strong $L^1$ convergence of the rates themselves, even at constant cap.

## Depends on

- [Heat Duhamel](../../partial-differential-equations/heat-kernel-duhamel-integral/heat-duhamel.md): Duhamel's integral superposes the spatial heat evolution at each elapsed time against the source rate. We use its scalar one-dimensional Gaussian form and approximate the spatial point source below; no classical smooth forcing at the spatial point is being assumed.

## Proof depends on

- [Fundamental solution of the heat equation](../../partial-differential-equations/heat-equation/heat-kernel.md): the line kernel at positive elapsed time $s$ is $G_s(x)=(4\pi\kappa s)^{-1/2}e^{-x^2/(4\kappa s)}$. For a spatial approximate identity of nonnegative unit mass concentrating at zero, the temperature it contributes at age $s$ is the convolution with $G_s$. This converges at each fixed $x$ to $G_s(x)$ and is bounded by $G_s(0)$. Multiplication by the bounded injection rate and dominated convergence in age (the singularity $s^{-1/2}$ is integrable) give the point-source solution $\int_0^t G_{t-u}(x)j(u)\,du$. At zero this gives the claimed Abel response and normalization. The peak after switch-off at $T$ cannot exceed the peak reached on $[0,T]$ because the center kernel decreases with age.
- [The beta integral in terms of the gamma function](../../special-functions/gamma-function/gamma-beta-relation.md): the two complementary kernels have constant convolution: substituting $v=(s-u)/(t-u)$ for $u<s<t$ gives

$$\int_u^t (t-s)^{-\beta}(s-u)^{\beta-1}ds=B_\beta.$$

Since the exponents are integrable, Tonelli's theorem therefore gives the cumulative mass identity, at every $t\in[0,T]$,

$$\int_0^t j(s)ds=\frac1{B_\beta}\int_0^t(t-s)^{-\beta}Y_j(s)ds.$$

In particular each response determines its rate up to a null set. The responses are continuous: extend the bounded rate by zero and use continuity of translation in $L^1$ for the kernel truncated to $(0,T)$. Any feasible response below the proposed ceiling satisfies $Y_j\le V_M$, since the kernel is positive. The terminal identity proves the mass bound; equality requires $Y_j=V_M$ at every time by continuity and strict positivity of the terminal weight.

**Attainability, including a variable cap.** To see that $C$ is nondecreasing, write $C(t)=\int_0^t u^{\beta-1}c(t-u)\,du$ using a nondecreasing representative. Both the integration interval and the integrand increase with $t$. Hence $V_M$ and $C-V_M=(C-M)_+$ are continuous nondecreasing functions vanishing at zero. Their Stieltjes measures have no atoms. For any such $V$ define $j_V$ by the displayed Stieltjes formula for $j_*$. Tonelli and the complementary kernel identity (with the exponents interchanged) give $Y_{j_V}(t)=V(t)$: each increment $dV(s)$ with $s<t$ contributes exactly one, and no atom at $t$ was missed. This calculation also implies local integrability; in particular $\int_0^T j_V$ is finite by the cumulative mass identity, which holds for nonnegative functions by Tonelli before any boundedness assumption. Applied to $C$, the inverse gives $j_C=c$ almost everywhere by equality of cumulative masses. Since $0\le dV_M\le dC$, we get $0\le j_{V_M}\le c$ almost everywhere. Thus clipping the temperature, rather than guessing or clipping a source rate, attains the mass bound. Before first contact $V_M=C$; after it $dV_M$ has no further support, and the formula only sums past increments against a decreasing kernel.

The integral for $Q_{\max}$ is continuous and strictly increasing on $[0,C(T)]$ when $C(T)>0$: any two distinct ceilings there differ in the integrand on an interval near $T$. Its endpoint values are zero and $\int_0^T c$ by the mass identity. If $C(T)=0$ both budget and optimal rate are zero. Otherwise the unique solution for $M$ yields an admissible rate of budget $Q$, and every schedule of that budget with no larger peak must achieve equality in the terminal bound and hence coincide with it. For constant $J$ at $\beta=1/2$, $C(t)=2J\sqrt t$ and $B_{1/2}=\pi$ by the change of variable $v=\sin^2\theta$. For $t>a$ the inverse then integrates $J/(\pi\sqrt{s(t-s)})$ over $0<s<a$. The same substitution gives exactly the stated taper.

**Near-optimal schedules.** Let $j$ have the optimal budget and peak at most $M+\delta$, and set $e=Y_j-V_M$. The positive part satisfies $e_+\le\delta$, since $Y_j\le\min(C,M+\delta)$. The terminal mass identity gives $\int_0^T (T-s)^{-\beta}e(s)ds=0$, so

$$\int_0^T(T-s)^{-\beta}|e(s)|ds\le\frac{2\delta T^{1-\beta}}{1-\beta}.$$

This also bounds the unweighted $L^1$ error by multiplying by $T^\beta$. For the cumulative error at a general time $t$, split the complementary integral into $t-s\ge d$ and $t-s<d$, $0<d<T$. After multiplication by $B_\beta$, the bound is $d^{-\beta}\|e\|_1+\|e\|_\infty d^{1-\beta}/(1-\beta)$, independent of $t$. Here $\|e\|_\infty\le C(T)$ since both responses take values between zero and $C(T)$. Let the peak errors tend to zero and then $d\downarrow0$ to obtain uniform convergence of cumulative masses.

**Why the rates need not converge in $L^1$.** Take $\beta=1/2$, constant $J>0$ and an interior budget, so $0<a<T$. On a fixed closed interval $[b,d]\subset(a,T)$ of positive length the optimal taper stays a positive distance from both $0$ and $J$. Add $\eta\sin(\omega_n(t-b))\mathbf1_{[b,d]}(t)$ with fixed sufficiently small $\eta>0$ and $\omega_n=2\pi n/(d-b)$. The rates are admissible and their budgets are unchanged, but their $L^1$ distances from the optimizer equal $2\eta(d-b)/\pi$. The response perturbations tend to zero uniformly. Indeed, after substituting $v=\omega_n(t-s)$, each oscillatory integral is bounded by a constant times $\omega_n^{-\beta}$ uniformly in the truncated integration limits: $\int_A^B v^{\beta-1}e^{-iv}dv$ is uniformly bounded for $0\le A\le B$, by integrability below one and integration by parts with decreasing $v^{\beta-1}$ above one. The perturbation is zero if the integration interval is empty. Thus the peaks converge to $M$ despite the fixed positive rate discrepancy.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=114), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.1.3, (3.1.18)–(3.1.20), printed pp. 104–105, for the inhomogeneous whole-line heat convolution; §3.2.1, (3.2.2)–(3.2.3), printed p. 106, for the Gaussian kernel and the initial-value convolution. The point-source reduction, Abel scheduling theorem and convergence and counterexample statements are deductions here.
