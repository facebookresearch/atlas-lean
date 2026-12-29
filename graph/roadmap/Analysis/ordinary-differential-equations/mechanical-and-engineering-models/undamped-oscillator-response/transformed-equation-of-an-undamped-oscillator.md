# The transformed equation of an undamped oscillator driven from rest

Let $\omega>0$, let $f\colon[0,\infty)\to\mathbb C$ be continuous and suppose $|f(t)|\le Me^{at}$ for all $t\ge0$, with $M\ge0$ and $a\ge0$. There is exactly one twice continuously differentiable $x\colon[0,\infty)\to\mathbb C$ with

$$
x''+\omega^2x=f,\qquad x(0)=x'(0)=0,
$$

and for every $b>a$ there is a constant $C$ with $|x(t)|,|x'(t)|,|x''(t)|\le Ce^{bt}$ for all $t\ge0$. For every $s\in\mathbb C$ with $\operatorname{Re}s>a$ the [one-sided Laplace transforms](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace.md) $X$ of $x$ and $F$ of $f$ [converge](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-convergent.md) at $s$, and

$$
(s^2+\omega^2)\,X(s)=F(s),\qquad s^2+\omega^2\ne0 .
$$

So $X(s)=F(s)/(s^2+\omega^2)$ on the whole half-plane $\operatorname{Re}s>a$, without any assumption on $x$. The zeros $\pm i\omega$ of $s^2+\omega^2$ lie on the line $\operatorname{Re}s=0$, outside this half-plane since $a\ge0$.

## Depends on

- [The one-sided Laplace transform](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace.md)
- [Convergence of the Laplace transform](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-convergent.md)

## Proof depends on

- [Laplace transform of a derivative](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-transform-of-a-derivative.md), applied to $x$ and to $x'$
- [Convergence of the Laplace transform under an exponential bound](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-convergent-of-norm-le-exp.md)

## Expansion

A good expansion gives a page for the solution formula $x(t)=\frac1\omega\int_0^t\sin(\omega(t-\tau))f(\tau)\,d\tau$ and its growth.

## Related topics

- [Initial jets in the unilateral Laplace transform](../../../harmonic-analysis/integral-transforms/laplace-transform/initial-jets-in-the-unilateral-laplace-transform.md): the transforms of higher derivatives with arbitrary initial values.

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, <https://www.jirka.org/diffyqs/diffyqs.pdf>, 6th ed., version 6.11 (May 18, 2026), §6.2.1, Table 6.2, p. 300, for the transform of a second derivative, and §6.2.4, Example 6.2.3, p. 304, for the transformed equation (not read; unverified). The form given here, with its growth condition, and its proof are derived here.
