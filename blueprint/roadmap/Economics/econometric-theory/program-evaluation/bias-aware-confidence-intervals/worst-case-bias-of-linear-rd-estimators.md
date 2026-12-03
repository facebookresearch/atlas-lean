# Worst-case bias of a linear estimator over a Taylor class

In the [RD model](taylor-smoothness-class-and-linear-rd-estimators.md), let $\hat L = \sum_{i=1}^n w(x_i)\, y_i$ be a linear estimator and $\mathcal F = \mathcal F_{\mathrm{RDT},p}(C)$ with $C \ge 0$.

**Theorem.**

1. If $\hat L$ is unbiased for every piecewise polynomial $q$, that is $\sum_i w(x_i) q(x_i) = Lq$ for every $q \in \mathcal F_{\mathrm{RDT},p}(0)$, then

    $$
    \overline{\mathrm{bias}}_{\mathcal F}(\hat L) = -\underline{\mathrm{bias}}_{\mathcal F}(\hat L) = C \sum_{i=1}^n |w(x_i)|\, |x_i|^p,
    $$

    and both extremes are attained.

2. Otherwise $\overline{\mathrm{bias}}_{\mathcal F}(\hat L) = +\infty$ and $\underline{\mathrm{bias}}_{\mathcal F}(\hat L) = -\infty$.

**Proof.** (2.) Let $q$ be a piecewise polynomial with $\mathrm{bias}_q(\hat L) = \sum_i w(x_i) q(x_i) - Lq \ne 0$. For every real $t$, $t q$ is a piecewise polynomial, so its Taylor remainder vanishes and $t q \in \mathcal F$, and $\mathrm{bias}_{tq}(\hat L) = t\, \mathrm{bias}_q(\hat L)$ takes every real value.

(1, upper bound.) Let $f \in \mathcal F$ with pieces $g_\pm$, let $q_\pm$ be their Taylor polynomials of degree $p - 1$ at $0$ and $r_\pm = g_\pm - q_\pm$, so that $|r_\pm(x)| \le C|x|^p$. Let $q$ and $r$ be the functions equal to $q_+$, $r_+$ on $[0, \infty)$ and to $q_-$, $r_-$ on $(-\infty, 0)$. Then $q$ is a piecewise polynomial with $Lq = q_+(0) - q_-(0) = g_+(0) - g_-(0) = Lf$, and $f = q + r$, so by linearity and unbiasedness for $q$,

$$
\mathrm{bias}_f(\hat L) = \sum_i w(x_i) q(x_i) - Lq + \sum_i w(x_i) r(x_i) = \sum_i w(x_i) r(x_i),
$$

whose absolute value is at most $C \sum_i |w(x_i)|\, |x_i|^p$.

(1, attainment.) Let $s(x) = 1$ if $w(x) \ge 0$ and $s(x) = -1$ otherwise, and define $f^*$ by $f^*(x_i) = C |x_i|^p s(x_i)$ at the finitely many design points and $f^*(x) = 0$ at every other $x$. Then $f^*$ is well defined, because equal design points give equal values, and $|f^*(x)| \le C|x|^p$ for all $x$. Since $f^*(0) = 0$ and the nonzero design points are at positive distance from $0$, $f^*$ vanishes on a neighborhood of $0$. So each piece is differentiable at $0$ to every order with zero derivatives, its Taylor polynomial is $0$, and its remainder is bounded by $C|x|^p$: $f^* \in \mathcal F$, with $Lf^* = 0$. Hence

$$
\mathrm{bias}_{f^*}(\hat L) = \sum_i w(x_i) f^*(x_i) = C \sum_i |w(x_i)|\, |x_i|^p,
$$

and $-f^* \in \mathcal F$ attains the negative of this value.

The source states the formula as $C \sum_i |w_+(x_i) + w_-(x_i)|\, |x_i|^p$, which equals the one above because at each $x$ at most one of $w_+(x)$ and $w_-(x)$ is nonzero, and refers to its Supplemental Appendix E, which was not read, for the argument; the proof above is written out here.

## Depends on

- [Taylor smoothness classes and linear estimators in a regression-discontinuity model](taylor-smoothness-class-and-linear-rd-estimators.md)

## Proof depends on

No page prerequisites beyond those under Depends on: the proof uses linearity of finite sums and the construction written on the page.

## Sources

- T. B. Armstrong and M. Kolesár, "Optimal inference in a class of regression models", *Econometrica* 86(2):655–683, 2018, <https://doi.org/10.3982/ECTA14434>: Section 2.2, equation (11) and the condition following it.
