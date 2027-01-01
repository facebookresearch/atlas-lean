# Sine response and exponential bound for a driven oscillator

Let $\omega>0$ and $M,a\ge 0$ be real. Suppose that $f\colon[0,\infty)\to\mathbb C$ is continuous and satisfies $|f(t)|\le M e^{at}$ for every $t\ge 0$.

There is a unique twice continuously differentiable function $x\colon[0,\infty)\to\mathbb C$ satisfying

$$
x''(t)+\omega^2 x(t)=f(t),\qquad x(0)=x'(0)=0,
$$

where the derivatives at zero are taken from the right. Its displacement is

$$
x(t)=\frac{1}{\omega}\int_0^t \sin\bigl(\omega(t-u)\bigr)f(u)\,du \qquad (t\ge 0).
$$

For every real $b>a$ there is a constant $C\ge 0$ such that, for every $t\ge 0$,

$$
\max\{|x(t)|,|x'(t)|,|x''(t)|\}\le C e^{bt}.
$$

## Depends on

- [A derivative vector within a set](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/derivative-vector-within-a-set.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Constancy from a zero right derivative](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/constancy-from-a-zero-right-derivative.md)
- [Maximum of the function $u\mapsto u e^{-u}$](../../../special-functions/elementary-transcendental-functions/maximum-of-x-e-x-and-small-argument-asymptotics/mul-exp-neg-lt-exp-neg-one.md)

## Sources

- The solution formula, uniqueness and growth estimate are derived here. For the transform context only: Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, <https://www.jirka.org/diffyqs/diffyqs.pdf>, 6th ed., version 6.11 (May 18, 2026), §6.2.1, Table 6.2, p. 300, and §6.2.4, Example 6.2.3, p. 304 (not read; unverified).
