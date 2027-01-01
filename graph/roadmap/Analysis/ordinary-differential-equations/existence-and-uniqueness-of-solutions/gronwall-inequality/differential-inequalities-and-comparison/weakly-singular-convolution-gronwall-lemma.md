# Weakly singular convolution Gronwall lemma

A Volterra inequality with two weakly singular convolution kernels can be resolved into explicit kernels, and the feedback kernel determines the exact exponential rate of its resolvent.

Let $\sigma,\sigma' \in (0,1)$, $c \in \mathbb{R}$, and $K_0 > 0$. For $s > 0$, set

$$
k_1(s) := e^{-cs}s^{-\sigma'}, \qquad k_2(s) := K_0 e^{-cs}s^{-\sigma}.
$$

**Lemma (Mourrat–Weber weakly singular Gronwall estimate).** Suppose that $f,g,h : [0,\infty) \to [0,\infty)$ are locally bounded and measurable and, for every $t > 0$,

$$
f(t) \le g(t) + \int_0^t k_1(t-s)h(s)\,ds + \int_0^t k_2(t-s)f(s)\,ds.
$$

Then, for every $t>0$,

$$
f(t) \le g(t) + \int_0^t \bigl(\bar k_2(t-s)g(s)+\bar k_1(t-s)h(s)\bigr)\,ds,
$$

where

$$
\bar k_1(s) := \frac{e^{-cs}}{s^{\sigma'}}
\sum_{n=0}^{\infty}
\frac{(K_0\Gamma(1-\sigma))^n\Gamma(1-\sigma')}{\Gamma(n(1-\sigma)+1-\sigma')}
s^{n(1-\sigma)}
$$

and

$$
\bar k_2(s) := \frac{e^{-cs}}{s^{\sigma}}
\sum_{n=0}^{\infty}
\frac{(K_0\Gamma(1-\sigma))^{n+1}}{\Gamma((n+1)(1-\sigma))}
s^{n(1-\sigma)}.
$$

Moreover,

$$
\frac{1}{s}\log\bigl(e^{cs}s^\sigma\bar k_2(s)\bigr)
\longrightarrow \bigl(K_0\Gamma(1-\sigma)\bigr)^{1/(1-\sigma)}
\qquad (s\to\infty).
$$

## Depends on

- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [The beta integral in terms of the gamma function](../../../../special-functions/gamma-function/gamma-beta-relation.md)
- [Positive-axis asymptotics of the two-parameter Mittag–Leffler function](../../../../special-functions/mittag-leffler-functions/positive-axis-asymptotics-of-the-two-parameter-mittag-leffler-function.md)

## Sources

- J.-C. Mourrat and H. Weber, *The dynamic $\Phi^4_3$ model comes down from infinity*, Comm. Math. Phys. 356 (2017), 673–753, Lemma 3.3 and equations (3.6)–(3.7), [Springer](https://doi.org/10.1007/s00220-017-2997-4).
