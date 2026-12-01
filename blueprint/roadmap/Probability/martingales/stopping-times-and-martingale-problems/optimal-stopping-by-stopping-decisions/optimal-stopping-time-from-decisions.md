# An optimal stopping time made of stopping decisions

In the setting of [stopping times built from stopping decisions](decision-stopping-times.md), assume (M). Then there are measurable
functions $f_0, f_1, \dots, f_N : \mathbb{R}^d \to \{0, 1\}$ with $f_N \equiv 1$ such that for every $n \in \{0, \dots, N\}$
the stopping time $\tau_n = \sum_{m=n}^{N} m\,f_m(X_m)\prod_{j=n}^{m-1}(1 - f_j(X_j))$ is optimal in $\mathcal T_n$:
$E\,g(\tau_n, X_{\tau_n}) = V_n$. In particular

$$
\tau = \sum_{n=1}^{N} n\,f_n(X_n)\prod_{j=0}^{n-1}\bigl(1 - f_j(X_j)\bigr)
$$

is an optimal stopping time for $\sup_{\tau' \in \mathcal T_0} E\,g(\tau', X_{\tau'})$. If $X_0$ is a deterministic
point $x_0$, then $f_0$ enters only through the value $f_0(x_0) \in \{0, 1\}$.

## Depends on

- [Stopping times built from stopping decisions](decision-stopping-times.md)

## Proof depends on

- [Stage-wise improvement of stopping times built from decisions](stagewise-improvement-of-decision-stopping-times.md)

Backward induction. With $f_N \equiv 1$, $\tau_N = N$ is the only element of $\mathcal T_N$, so $E\,g(\tau_N, X_{\tau_N}) = V_N$. If $f_{n+1}, \dots, f_N$ are chosen with $E\,g(\tau_m, X_{\tau_m}) = V_m$ for $m > n$, the stage-wise improvement (under (M)) gives $f_n$ with $E\,g(\tau_n, X_{\tau_n}) \ge V_n - (V_{n+1} - V_{n+1}) = V_n$, and $E\,g(\tau_n, X_{\tau_n}) \le V_n$ because $\tau_n \in \mathcal T_n$; choosing $f_n$ leaves $\tau_m$, $m > n$, unchanged. The formula for $\tau$ is $\tau_0$ with the $m = 0$ term vanishing.

## Sources

- S. Becker, P. Cheridito and A. Jentzen, "Deep optimal stopping", *Journal of Machine Learning Research* 20(74):1–25, 2019, <https://jmlr.org/papers/v20/18-232.html>, Remark 2 (backward induction from the optimal $\tau_N \equiv N$ with Theorem 1) and Remark 3.
