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
- [Point-source temperature on the line as a limit of concentrating Duhamel sources](../../partial-differential-equations/parabolic-equations/heat-kernel-duhamel-integral/point-source-temperature-as-a-limit-of-concentrating-duhamel-sources.md): the source temperature is $Y_j/\sqrt{4\pi\kappa}$ with $\beta=\tfrac12$, and the source point is the hottest point.
- [Complementary Abel kernels integrate to a beta constant, and the mass identity](../../harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/abel-kernels-on-a-half-line/complementary-abel-kernels-and-the-mass-identity.md): the mass identity at every $t\le T$.
- [Abel inversion of a continuous nondecreasing response with zero initial value](../../harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/abel-kernels-on-a-half-line/abel-inversion-of-a-continuous-nondecreasing-response.md): the optimal rate inverts $V_M$, the cap inverts $C$, and responses determine rates.
- [Hölder continuity of Abel responses of bounded rates](../../harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/abel-kernels-on-a-half-line/holder-continuity-of-abel-responses-of-bounded-rates.md): $Y_j$ and $C$ are continuous.
- [Uniform bound on truncated oscillatory Abel integrals](../../harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/abel-kernels-on-a-half-line/uniform-bound-on-truncated-oscillatory-abel-integrals.md): oscillating perturbations have uniformly small responses.
- [The Borel measure induced by a monotone right-continuous function](../../../MeasureTheory/measures/regular-measures/the-measure-associated-to-a-stieltjes-function/the-borel-measure-induced-by-a-monotone-right-co.md): the measures $dC$ and $dV_M$.
- [Continuous functions equal almost everywhere agree everywhere](../../../MeasureTheory/measures/regular-measures/supports-and-positivity-of-measures/equality-of-continuous-functions-almost-everywhere.md): two continuous responses equal almost everywhere on $(0,T)$ are equal.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): continuity of $M\mapsto Q_{\max}(M)$ and of the masses.
- [Monotone functions on a closed interval with a continuous pointwise limit converge uniformly](../../sequences-and-series/convergence/uniform-convergence/monotone-and-tendsto-uniformly-of-monoto.md): pointwise convergence of the nondecreasing cumulative masses to a continuous limit is uniform.
- [Rectangle uniqueness for measures on $\mathbb{R}^d$](../../../MeasureTheory/measures/uniqueness-of-measures-on-euclidean-space/eq-of-forall-ioc-eq.md): with $d=1$, after extending by zero: finite measures agreeing on half-open intervals are equal, for $\mu_{V_M}=\mu_C$ on $[0,a)$ and for $d\mu_C=Js^{-1/2}ds$.
- [Inverting sine on its increasing half-period](../../special-functions/elementary-transcendental-functions/principal-real-arcsine/inverting-sine-on-its-increasing-half-period.md): the upper limit $\arcsin\sqrt{a/t}$ of the sine substitution.
- [Continuous linear maps commute with interval integrals](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/continuous-linear-maps-commute-with-interval-integrals.md): taking the imaginary part through the integral for the oscillating perturbations.
- [Change of variables in the Lebesgue integral on the line](../../real-functions/integration/change-of-variables-on-an-interval.md): the substitution $s=t\sin^2\theta$ in the constant-cap formula.
- [Complex derivative of sine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-sine.md): the derivative of $\sin$, for that substitution.
- [Sum of squares of complex sine and cosine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/sum-of-squares-of-complex-sine-and-cosine.md): $\sin^2\theta+\cos^2\theta=1$, for that substitution.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): a weighted integral of a nonnegative difference that vanishes forces the difference to vanish almost everywhere.
- [Intermediate value theorem](../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): the ceiling $M$ with $Q_{\max}(M)=Q$ exists.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrals of powers, and $C(t)=2J\sqrt t$ for a constant cap.
- [Change of variables on an injective differentiable image](../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): the signed substitutions $u=t-s$ and $r=t-s$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): for a constant cap, $dC=Js^{-1/2}ds$ on $[0,T]$.

## Expansion

- Check the setting against Victor Ivrii, *Partial Differential Equations*, §3.1.3, (3.1.18)–(3.1.20), printed pp. 104–105, and §3.2.1, (3.2.2)–(3.2.3), printed p. 106.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=114), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.1.3, (3.1.18)–(3.1.20), printed pp. 104–105, for the inhomogeneous whole-line heat convolution; §3.2.1, (3.2.2)–(3.2.3), printed p. 106, for the Gaussian kernel and the initial-value convolution.
- The main result is derived here.
