# Monte Carlo estimate of the value of a stopping rule

In the setting of [stopping times built from stopping decisions](decision-stopping-times.md), fix measurable decisions $f_0, \dots, f_N$ with $f_N \equiv 1$ and let
$\tau = \tau_0$ be the stopping time they build. Then $\tau = l(X_0, \dots, X_{N-1})$ for a Borel map $l : (\mathbb{R}^d)^N \to \{0, \dots, N\}$, and $\varphi(x_0, \dots, x_N)$ $= g(l(x_0, \dots, x_{N-1}), x_{l(x_0, \dots, x_{N-1})})$
is a Borel function with $\varphi(X_0, \dots, X_N) = g(\tau, X_\tau)$ integrable. Let $Y^1, Y^2, \dots$ be independent random vectors in $(\mathbb{R}^d)^{N+1}$, each with the law of $(X_0, \dots, X_N)$, and
$\hat L_K = \frac1K\sum_{k=1}^K\varphi(Y^k)$. Then $E\,\hat L_K = L := E\,g(\tau, X_\tau)$ for every $K$, $L \le V_0$, and $\hat L_K \to L$ almost surely as $K \to \infty$.

## Depends on

- [Stopping times built from stopping decisions](decision-stopping-times.md)

## Proof depends on

- [Strong law of large numbers](../../../distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)

$\tau = \sum_m m\,f_m(X_m)\prod_{j<m}(1 - f_j(X_j))$ involves only $X_0, \dots, X_{N-1}$ because $f_N \equiv 1$, and the formula defines $l$ as a Borel map; $\varphi$ is Borel as a finite
sum over the values of $l$. $|\varphi(X)| \le \sum_n|g(n, X_n)|$, which is integrable, and $\varphi(Y^k)$ has the law of $\varphi(X)$, so linearity gives $E\,\hat L_K = L$. $L \le V_0$ because
$\tau \in \mathcal T_0$. The almost sure convergence is the strong law of large numbers for the independent, identically distributed, integrable variables $\varphi(Y^k)$. The source trains the decisions on simulated paths and requires the
evaluation samples to be independent of the training samples; the statement here takes the decisions as fixed.

## Sources

- S. Becker, P. Cheridito and A. Jentzen, "Deep optimal stopping", *Journal of Machine Learning Research* 20(74):1–25, 2019, <https://jmlr.org/papers/v20/18-232.html>, Section 3.1. Read in the publisher's published version.
