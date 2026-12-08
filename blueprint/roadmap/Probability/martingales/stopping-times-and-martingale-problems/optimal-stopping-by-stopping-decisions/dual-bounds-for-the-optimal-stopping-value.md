# Lower and upper bounds for the optimal stopping value

In the setting of [stopping times built from stopping decisions](decision-stopping-times.md), let $H$ be the [Snell envelope](../../optimal-stopping-and-the-snell-envelope/snell-envelope.md) of the reward
sequence $(g(n, X_n))_{n=0}^N$ with horizon $N$ for the filtration $(\mathcal F_n)$, and define $M^H_0 = A^H_0 = 0$ and, for $1 \le n \le N$,
$M^H_n - M^H_{n-1} = H_n - E[H_n \mid \mathcal F_{n-1}]$ and $A^H_n - A^H_{n-1} = H_{n-1} - E[H_n \mid \mathcal F_{n-1}]$, so that $H_n = H_0 + M^H_n - A^H_n$. Let $\varepsilon_0, \dots, \varepsilon_N$ be integrable
random variables. Then

$$
V_0 \ge E\Bigl[\max_{0 \le n \le N}\bigl(g(n, X_n) - M^H_n - \varepsilon_n\bigr)\Bigr] + E\Bigl[\min_{0 \le n \le N}\bigl(A^H_n + \varepsilon_n\bigr)\Bigr].
$$

If moreover $E[\varepsilon_n \mid \mathcal F_n] = 0$ for every $n$, then for every $(\mathcal F_n)$-martingale $(M_n)_{n=0}^N$ with $M_0 = 0$,

$$
V_0 \le E\Bigl[\max_{0 \le n \le N}\bigl(g(n, X_n) - M_n - \varepsilon_n\bigr)\Bigr].
$$

## Depends on

- [Stopping times built from stopping decisions](decision-stopping-times.md)
- [Snell envelope by backward induction](../../optimal-stopping-and-the-snell-envelope/snell-envelope.md)
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Martingales, submartingales and supermartingales](../../martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [The Snell envelope dominates the reward up to the horizon](../../optimal-stopping-and-the-snell-envelope/le-snell-envelope.md)
- [Every bounded stopping time earns at most the expected envelope at time zero](../../optimal-stopping-and-the-snell-envelope/integral-stopped-value-le-integral-snell.md)
- [The first meeting time attains the expected envelope at time zero](../../optimal-stopping-and-the-snell-envelope/integral-stopped-value-snell-stopping-ti.md)
- [Optional stopping for martingales at a bounded stopping time](../../optional-stopping-theorem/expected-stopped-value-eq-zero.md)

The two linked results on the expected envelope give $V_0 = E\,H_0$. Lower bound: $g(n, X_n) \le H_n$, so
$g(n, X_n) - M^H_n - \varepsilon_n \le H_n - M^H_n - \varepsilon_n$ $= H_0 - (A^H_n + \varepsilon_n)$ for every $n$; hence $\max_n(g(n, X_n) - M^H_n - \varepsilon_n)$ $\le H_0 - \min_n(A^H_n + \varepsilon_n)$, and
taking expectations (all terms are integrable, a maximum or minimum of finitely many integrable variables being integrable) gives the first
inequality. Upper bound: for $\tau \in \mathcal T_0$,

$$
E\,\varepsilon_\tau = \sum_n E[\mathbf 1_{\{\tau = n\}}\varepsilon_n] = \sum_n E[\mathbf 1_{\{\tau = n\}}E[\varepsilon_n \mid \mathcal F_n]] = 0
$$

and $E\,M_\tau = E\,M_0 = 0$ by optional
stopping, so $E\,g(\tau, X_\tau) = E[g(\tau, X_\tau) - M_\tau - \varepsilon_\tau]$ $\le E[\max_n(g(n, X_n) - M_n - \varepsilon_n)]$; take the supremum over $\tau$. The source defines $H$ as the essential
supremum

$$
H_n = \operatorname{ess\,sup}_{\tau \in \mathcal T_n}E[g(\tau, X_\tau) \mid \mathcal F_n],
$$

which agrees almost surely with the backward induction; the statement and proof here use only the
backward-induction envelope.

## Sources

- S. Becker, P. Cheridito and A. Jentzen, "Deep optimal stopping", *Journal of Machine Learning Research* 20(74):1–25, 2019, <https://jmlr.org/papers/v20/18-232.html>, Section 3.2: the Snell envelope, its decomposition, and Proposition 7 with its proof.
