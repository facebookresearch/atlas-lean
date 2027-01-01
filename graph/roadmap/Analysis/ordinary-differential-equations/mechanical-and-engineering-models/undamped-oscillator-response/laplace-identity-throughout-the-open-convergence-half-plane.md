# Laplace identity throughout the open convergence half plane

Let $\omega>0$ and $M,a\ge 0$ be real. Suppose that $f\colon[0,\infty)\to\mathbb C$ is continuous and $|f(t)|\le M e^{at}$ for every $t\ge 0$. Let $x$ be the unique twice continuously differentiable solution on $[0,\infty)$ of

$$
x''(t)+\omega^2 x(t)=f(t),\qquad x(0)=x'(0)=0,
$$

with derivatives at zero taken from the right. Write $X$ and $F$ for the one-sided Laplace transforms of $x$ and $f$, respectively.

For every complex $s$ with $\operatorname{Re}s>a$, both transforms converge absolutely and

$$
(s^2+\omega^2)X(s)=F(s),\qquad s^2+\omega^2\ne 0.
$$

Thus $X(s)=F(s)/(s^2+\omega^2)$ throughout this half-plane. The two roots $\pm i\omega$ lie on the imaginary axis, outside it. No growth assumption on the solution is needed.

## Depends on

- [A derivative vector within a set](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/derivative-vector-within-a-set.md)
- [The one-sided Laplace transform](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace.md)
- [Convergence of the Laplace transform](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-convergent.md)

## Proof depends on

- [Sine response and exponential bound for a driven oscillator](sine-response-and-exponential-bound-for-a-driven-oscillator.md): existence, uniqueness and growth through the second derivative.
- [Convergence of the Laplace transform under an exponential bound](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-convergent-of-norm-le-exp.md)
- [Laplace transform of a derivative](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-transform-of-a-derivative.md): applied to $x$ and $x'$.
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)

## Related topics

- [Initial jets in the unilateral Laplace transform](../../../harmonic-analysis/integral-transforms/laplace-transform/initial-jets-in-the-unilateral-laplace-transform.md): higher derivatives with arbitrary initial values.

## Sources

- The identity on the whole stated half-plane under a growth bound on the forcing alone is derived here. For the transform rules and oscillator example: Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, <https://www.jirka.org/diffyqs/diffyqs.pdf>, 6th ed., version 6.11 (May 18, 2026), §6.2.1, Table 6.2, p. 300, and §6.2.4, Example 6.2.3, p. 304 (not read; unverified).
