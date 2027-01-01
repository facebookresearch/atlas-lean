# Initial slopes from probed Burgers breaking times

Let $f$ be a smooth real initial velocity on the circle of circumference $2\pi$. For each labeled $p=(p_1,p_2)$ with $|p|\le R$, start an independent inviscid Burgers flow from $f_p(x)=f(x)-p_1\sin x+p_2\cos x$. Observe **only the first breaking time** $T(p)$, the endpoint of classical evolution, using $T(p)=\infty$ for a flow that never breaks. Neither the breaking position nor a terminal spatial profile is observed. The origin and orientation of the probing modes are calibrated.

Write $B(p)=1/T(p)$ with $1/\infty=0$, $n(x)=(\cos x,\sin x)$, and $h=-f'$. For a realizable record form the upper envelope

$$ U_R(x)=\min_{|p|\le R}\big(B(p)-p\cdot n(x)\big).$$

Here $B(p)=\max_x\big(h(x)+p\cdot n(x)\big)$ (the first breaking time of $f_p$ is $-1/\min f_p'$, and $\infty$ when $f_p$ is constant). The velocity is uniquely determined up to an additive constant in the smooth class **if and only if** $\int U_R\,dm=0$, where $dm=dx/(2\pi)$. In this case $h=U_R$. Otherwise there are infinitely many different smooth slopes with the same record, even if one changes the slope only on a single open arc.

For a given slope $h$, the record of $h$ on the disk $|p|\le R$ determines $h$ in this sense exactly when $R\ge R_*(h)$, where

$$ R_*(h)=\max_x\sqrt{h'(x)^2+\max(0,K(x))^2},\qquad K(x)=\sup_{y\ne x}\frac{h(y)-h(x)-h'(x)\sin(y-x)}{1-\cos(y-x)},$$

with $y\ne x$ on the circle.

## Depends on

- [Classical `C¹` solution of a scalar conservation law](is-classical-c1-solution.md): the first breaking time is the end of the classical solution of $u_t+uu_x=0$ from $f_p$.

## Proof depends on

- [First breaking time of C¹ periodic Burgers data](first-breaking-time-of-periodic-burgers-data.md): the first breaking time of $f_p$ is $-1/\min f_p'$, or $\infty$ when $f_p$ is constant.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): $h$ and $n$ have mean zero over a period.
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): maxima of continuous functions over the circle are attained.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): the minimum over the probe disk defining $U_R(x)$ is attained.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): the probe disk and a closed period interval are compact.
- [Fermat's theorem at a local maximum](../../../real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md): the derivative vanishes at a maximizer of $h+p\cdot n$.
- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md): second-order expansions of $h$ and of $1-\cos v$ with remainders bounded uniformly.
- [Complex derivative of cosine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-cosine.md): derivatives of cosine, for the expansion of $1-\cos v$.
- [Complex derivative of sine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-sine.md): derivatives of sine, for $v-\sin v$.
- [Continuity on a compact uniform space implies uniform continuity](../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md): uniform continuity of the extended quotient on compact sets, for the continuity of $K$.
- [Integral of a nonnegative integrable function](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): the real integral of a nonnegative function as a nonnegative extended integral.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): a nonnegative function with zero integral vanishes almost everywhere.
- [Continuous functions equal almost everywhere agree everywhere](../../../../MeasureTheory/measures/regular-measures/supports-and-positivity-of-measures/equality-of-continuous-functions-almost-everywhere.md): a continuous function vanishing almost everywhere vanishes everywhere.
- [Lebesgue measure of an open interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/open-interval.md): every nonempty open arc has positive measure.
- [Smooth partitions of unity subordinate to a finite open cover](../../../distributions/test-function-partition-of-unity.md): a smooth bump supported in a given open arc.

## Expansion

- Check the transport equation, characteristics and conservation form against [Victor Ivrii, *Partial Differential Equations* (§12.1.1, (12.1.1), (12.1.3) and (12.1.6), pp. 350–351)][ivrii2021pde].

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=360), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1.1, (12.1.1), (12.1.3) and (12.1.6), printed pp. 350–351, for the forward transport equation, characteristics and conservation form.

The main result is derived here.

[ivrii2021pde]: https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=360
