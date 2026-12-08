# Neural-network stopping times are nearly optimal

In the setting of [stopping times built from stopping decisions](decision-stopping-times.md), let $I \ge 2$ and $\varepsilon > 0$. Then there are positive
integers $q_1, \dots, q_{I-1}$ and parameters $\theta_0, \dots, \theta_N$ of [network decisions](network-stopping-decisions.md) of depth $I$ with these widths, with
$f_{\theta_N} \equiv 1$, such that

$$
\tau^\Theta = \sum_{n=1}^{N} n\,f_{\theta_n}(X_n)\prod_{j=0}^{n-1}\bigl(1 - f_{\theta_j}(X_j)\bigr)\qquad\text{satisfies}\qquad E\,g(\tau^\Theta, X_{\tau^\Theta}) \ge V_0 - \varepsilon .
$$

## Depends on

- [Stopping times built from stopping decisions](decision-stopping-times.md)
- [Neural-network stopping decisions approximate optimal decisions](network-stopping-decisions.md)

## Proof depends on

- [Neural-network stopping decisions approximate optimal decisions](network-stopping-decisions.md)
- [Stage-wise improvement of stopping times built from decisions](stagewise-improvement-of-decision-stopping-times.md)

The backward induction is written out here. A network with all coefficients zero has
$a_I \equiv 0$, so $f \equiv 1$; take this $\theta_N$. Given $\theta_{n+1}, \dots, \theta_N$ with $f_{\theta_N} \equiv 1$, let $\tau_{n+1}$ be the stopping time they build. Since $\tau_n = n$ where
$f_n(X_n) = 1$ and $\tau_n = \tau_{n+1}$ elsewhere, $E\,g(\tau_n, X_{\tau_n}) = E[g(n, X_n)f_n(X_n) + G(1 - f_n(X_n))]$ for any decision $f_n$, with $G = g(\tau_{n+1}, X_{\tau_{n+1}})$; so stage-wise
improvement gives a measurable $f$ with this expectation at least $V_n - (V_{n+1} - E\,g(\tau_{n+1}, X_{\tau_{n+1}}))$, and the network approximation result gives widths $q^{(n)}$ and
$\theta_n$ with

$$
E\,g(\tau_n, X_{\tau_n}) \ge V_n - (V_{n+1} - E\,g(\tau_{n+1}, X_{\tau_{n+1}})) - \varepsilon/N.
$$

The losses $L_n = V_n - E\,g(\tau_n, X_{\tau_n})$ therefore satisfy $L_N = 0$ and
$L_n \le L_{n+1} + \varepsilon/N$, so $L_0 \le \varepsilon$. A network of widths $q^{(n)}$ is also one of any larger widths (pad with units whose incoming and outgoing
coefficients are zero), so the common widths $q_i = \max_n q^{(n)}_i$ serve for every $n$. Finally $\tau^\Theta = \tau_0$: where $f_{\theta_0}(X_0) = 1$ both are $0$, and elsewhere the two
formulas agree.

## Sources

- S. Becker, P. Cheridito and A. Jentzen, "Deep optimal stopping", *Journal of Machine Learning Research* 20(74):1–25, 2019, <https://jmlr.org/papers/v20/18-232.html>, Section 2.2, (14) and Corollary 5.
