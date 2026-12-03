# Nested Monte Carlo upper bound for the optimal stopping value

In the setting of [stopping times built from stopping decisions](decision-stopping-times.md), fix measurable decisions $f_0, \dots, f_N$ with $f_N \equiv 1$, let $\tau_n$ be the
stopping times they build, and let $\Phi_{n+1}$ be the Borel function with $g(\tau_{n+1}, X_{\tau_{n+1}}) = \Phi_{n+1}(X_{n+1}, \dots, X_N)$, $0 \le n < N$. Let $J \ge 1$, and suppose that the
probability space carries random vectors $\tilde X^{n,j}$ in $(\mathbb{R}^d)^{N-n}$, $0 \le n < N$, $1 \le j \le J$ (continuation paths), and probability kernels $p_n$ from $\mathbb{R}^d$ to
$(\mathbb{R}^d)^{N-n}$ such that, for every Borel $\psi$ on $(\mathbb{R}^d)^{N-n}$ with $E|\psi(X_{n+1}, \dots, X_N)| < \infty$: $\int|\psi|\,dp_n(X_n, \cdot) < \infty$ almost surely, $\int\psi\,dp_n(X_n, \cdot)$ is a version of
$E[\psi(X_{n+1}, \dots, X_N) \mid X_n]$, $\psi(\tilde X^{n,j})$ is integrable, and $E[\psi(\tilde X^{n,j}) \mid \sigma(X_0, \dots, X_N)]$ $= \int\psi\,dp_n(X_n, \cdot)$ almost surely. Put
$\hat C_n = \frac1J\sum_{j=1}^J\Phi_{n+1}(\tilde X^{n,j})$, $\hat M_0 = 0$ and $\hat M_n - \hat M_{n-1}$ $= f_n(X_n)g(n, X_n) + (1 - f_n(X_n))\hat C_n - \hat C_{n-1}$ for $1 \le n \le N$ (the middle term being $0$
for $n = N$), and let $M$ be the [martingale part of the value process](martingale-part-of-the-value-of-a-stopping-rule.md) of the decisions. Then $\varepsilon_n = \hat M_n - M_n$ is integrable with
$E[\varepsilon_n \mid \mathcal F_n] = 0$ for every $n$, and

$$
V_0 \le U := E\Bigl[\max_{0 \le n \le N}\bigl(g(n, X_n) - \hat M_n\bigr)\Bigr].
$$

If $W^1, W^2, \dots$ are independent copies of $W = \bigl((X_n)_n, (\tilde X^{n,j})_{n,j}\bigr)$ and $\hat U_K$ is the average over $k \le K$ of $\max_n(g(n, X_n) - \hat M_n)$ computed from $W^k$, then
$E\,\hat U_K = U$ and $\hat U_K \to U$ almost surely.

If moreover $E\,\Phi_{n+1}(X_{n+1}, \dots, X_N)^2 < \infty$ for every $n < N$ and, for $j \ne j'$, the continuation paths are conditionally uncorrelated in the sense that

$$
E[\Phi_{n+1}(\tilde X^{n,j})\Phi_{n+1}(\tilde X^{n,j'}) \mid \sigma(X_0, \dots, X_N)] = \bigl(\int\Phi_{n+1}\,dp_n(X_n, \cdot)\bigr)^2
$$

almost surely (as when they are drawn conditionally independently
given the path), then with

$$
v_n(x) = \int\Phi_{n+1}^2\,dp_n(x, \cdot) - \bigl(\int\Phi_{n+1}\,dp_n(x, \cdot)\bigr)^2,
$$

$$
E\bigl[(\hat C_n - C_n)^2\bigr] = \frac{E\,v_n(X_n)}{J}, \qquad \bigl(E\,\varepsilon_n^2\bigr)^{1/2} \le \frac{\kappa_n}{\sqrt J}, \qquad \kappa_n = 2\sum_{m=0}^{\min(n, N-1)}\bigl(E\,v_m(X_m)\bigr)^{1/2},
$$

where $C_n$ is as on the martingale-part page and $\kappa_n$ does not depend on $J$.

## Depends on

- [Stopping times built from stopping decisions](decision-stopping-times.md)
- [Martingale part of the value process of a stopping rule](martingale-part-of-the-value-of-a-stopping-rule.md)

## Proof depends on

- [Pull-out property of conditional expectation](../../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Martingale part of the value process of a stopping rule](martingale-part-of-the-value-of-a-stopping-rule.md)
- [Lower and upper bounds for the optimal stopping value](dual-bounds-for-the-optimal-stopping-value.md)
- [Tower property of conditional expectation](../../../foundations/conditional-expectation/tower-property/tower-property.md)
- [Strong law of large numbers](../../../distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)

$\Phi_{n+1}(X_{n+1}, \dots, X_N)$ is integrable, so by the hypothesis on $p_n$ and the martingale-part page, $E[\hat C_n \mid \sigma(X)] = \int\Phi_{n+1}\,dp_n(X_n, \cdot)$ is a version of
$E[\Phi_{n+1}(X_{n+1}, \dots, X_N) \mid X_n]$ and hence of $C_n$. Then

$$
\varepsilon_n = \sum_{m=1}^n\bigl((1 - f_m(X_m))(\hat C_m - C_m) - (\hat C_{m-1} - C_{m-1})\bigr),
$$

with the $m = N$ middle
term absent. For $m \le n$, $\mathcal F_n \subseteq \sigma(X)$, so by the tower property $E[\hat C_m - C_m \mid \mathcal F_n]$ $= E\bigl[E[\hat C_m \mid \sigma(X)] - C_m \mid \mathcal F_n\bigr] = 0$, and the bounded
$\mathcal F_n$-measurable factor $1 - f_m(X_m)$ comes out by the [pull-out property](../../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md); hence $E[\varepsilon_n \mid \mathcal F_n] = 0$. Writing
$g(n, X_n) - \hat M_n = g(n, X_n) - M_n - \varepsilon_n$, the upper bound of the dual-bounds page with the martingale $M$ gives $V_0 \le U$. The variables $\max_n(g(n, X_n) - \hat M_n)$
computed from the $W^k$ are independent copies of an integrable variable, so linearity gives $E\,\hat U_K = U$ and the strong law of large numbers gives the almost sure convergence. The continuation paths are described through the kernels $p_n$, and the
$\hat M_n$ are realizations of $M_n + \varepsilon_n$ with $E[\varepsilon_n \mid \mathcal F_n] = 0$. For the last statement, the hypothesis applied to $\Phi_{n+1}^2$ makes each $\Phi_{n+1}(\tilde X^{n,j})$ square-integrable, so the products are integrable by the Cauchy–Schwarz
inequality, and $E\,v_n(X_n) \le E\,\Phi_{n+1}(X_{n+1}, \dots, X_N)^2 < \infty$. Expanding the square and taking the $\sigma(X)$-measurable $C_n = \int\Phi_{n+1}\,dp_n(X_n, \cdot)$ (almost surely) out,

$$
E[(\hat C_n - C_n)^2 \mid \sigma(X)] = J^{-2}\sum_{j,j'}E[(\Phi_{n+1}(\tilde X^{n,j}) - C_n)(\Phi_{n+1}(\tilde X^{n,j'}) - C_n) \mid \sigma(X)],
$$

whose $J$ diagonal terms equal $v_n(X_n)$ and whose
off-diagonal terms vanish by the uncorrelation hypothesis; taking expectations gives the first identity. The formula for $\varepsilon_n$, $|1 - f_m| \le 1$ and the triangle
inequality in $L^2$ then give the bound, so the standard deviation of $\varepsilon_n$ is of order $1/\sqrt J$.

## Sources

- S. Becker, P. Cheridito and A. Jentzen, "Deep optimal stopping", *Journal of Machine Learning Research* 20(74):1–25, 2019, <https://jmlr.org/papers/v20/18-232.html>, Section 3.2 and footnotes 8, 11 and 12. Read in the publisher's published version.
