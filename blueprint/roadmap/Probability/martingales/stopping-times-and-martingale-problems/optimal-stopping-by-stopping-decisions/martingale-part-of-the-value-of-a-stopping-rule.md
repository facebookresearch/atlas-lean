# Martingale part of the value process of a stopping rule

In the setting of [stopping times built from stopping decisions](decision-stopping-times.md), fix measurable decisions $f_0, \dots, f_N$ with $f_N \equiv 1$, let $\tau_n$ be the
stopping times they build, and put $H_n = E[g(\tau_n, X_{\tau_n}) \mid \mathcal F_n]$ for $0 \le n \le N$ and $C_n = E[g(\tau_{n+1}, X_{\tau_{n+1}}) \mid \mathcal F_n]$ for $0 \le n < N$. Then:

1. there are Borel functions $c_n$ with $c_n(X_n)$ a version of $C_n$, and also of $E[g(\tau_{n+1}, X_{\tau_{n+1}}) \mid X_n]$;
2. $H_n = f_n(X_n)\,g(n, X_n) + (1 - f_n(X_n))\,C_n$ almost surely for $n < N$, and $H_N = g(N, X_N)$;
3. the process $M_0 = 0$, $M_n - M_{n-1} = H_n - E[H_n \mid \mathcal F_{n-1}]$ is an $(\mathcal F_n)$-martingale, and almost surely, for $1 \le n \le N$,

$$
M_n - M_{n-1} = f_n(X_n)\,g(n, X_n) + (1 - f_n(X_n))\,C_n - C_{n-1},
$$

with the convention that the middle term is $0$ for $n = N$, where $1 - f_N(X_N) = 0$.

## Depends on

- [Stopping times built from stopping decisions](decision-stopping-times.md)
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Martingales, submartingales and supermartingales](../../martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [Pull-out property of conditional expectation](../../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Conditioning a function of the future on the present](conditioning-a-function-of-the-future-on-the-present.md)
- [Tower property of conditional expectation](../../../foundations/conditional-expectation/tower-property/tower-property.md)

Item 1: $g(\tau_{n+1}, X_{\tau_{n+1}}) = \Phi(X_{n+1}, \dots, X_N)$ for a Borel $\Phi$ built from $f_{n+1}, \dots, f_N$, and it is integrable, so the conditioning lemma applies. Item 2:
for $n < N$, $g(\tau_n, X_{\tau_n})$ $= f_n(X_n)g(n, X_n) + (1 - f_n(X_n))g(\tau_{n+1}, X_{\tau_{n+1}})$, since $\tau_n = n$ where $f_n(X_n) = 1$ and $\tau_n = \tau_{n+1}$ elsewhere; conditioning on
$\mathcal F_n$, the first term and the factor $1 - f_n(X_n) \in \{0, 1\}$ are $\mathcal F_n$-measurable and bounded, so they come out by the
[pull-out property](../../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md) of conditional expectation. Item 3: by the tower property, $E[H_n \mid \mathcal F_{n-1}]$ $= E[g(\tau_n, X_{\tau_n}) \mid \mathcal F_{n-1}] = C_{n-1}$, because $\tau_n$ is
the stopping time $\tau_{(n-1)+1}$; subtracting from item 2 gives the formula. Each increment has conditional expectation $0$ given $\mathcal F_{n-1}$ and is integrable and
$\mathcal F_n$-measurable, so $M$ is a martingale.

## Sources

- S. Becker, P. Cheridito and A. Jentzen, "Deep optimal stopping", *Journal of Machine Learning Research* 20(74):1–25, 2019, <https://jmlr.org/papers/v20/18-232.html>, Section 3.2, (18) and footnotes 9–10. Read in the publisher's published version.
