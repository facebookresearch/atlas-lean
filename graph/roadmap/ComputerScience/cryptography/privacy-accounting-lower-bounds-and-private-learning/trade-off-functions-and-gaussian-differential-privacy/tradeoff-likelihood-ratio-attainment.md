# Likelihood-ratio attainment of the trade-off function

Let $\Omega$ be a measurable space, $P$ and $Q$ probability measures on $\Omega$, and $p$ and $q$
measurable, nonnegative real densities of $P$ and $Q$ with respect to $P + Q$. For a test
$\varphi : \Omega \to [0, 1]$, its type I error is $\int \varphi \, dP$ and its type II error is
$1 - \int \varphi \, dQ$; the trade-off function $T(P, Q)(\alpha)$ is the infimum of the type II
errors of the measurable tests of type I error at most $\alpha$. At every level $\alpha \in (0, 1]$
there are a threshold $k \ge 0$, a constant $r \in [0, 1]$ and a measurable test $\varphi^*$ with
$\varphi^*(x) = 1$ where $q(x) > k\,p(x)$, $\varphi^*(x) = 0$ where $q(x) < k\,p(x)$ and
$\varphi^*(x) = r$ where $q(x) = k\,p(x)$, whose type I error is exactly $\alpha$ and whose type II
error equals $T(P, Q)(\alpha)$ and is at most that of every measurable test of type I error at most
$\alpha$. At level $\alpha = 1$ one can take $k = 0$, $r = 1$ and $\varphi^* \equiv 1$, the test
that always rejects. At level $0$, the test equal to $1$ on $\{p = 0 < q\}$ and to $0$ elsewhere,
the infinite-threshold test, is measurable, has type I error $0$, and its type II error equals
$T(P, Q)(0)$; no finite threshold is needed there.

## Sources

- J. Dong, A. Roth and W. J. Su, *Gaussian Differential Privacy*, the remark after Definition 2.1 (a likelihood-ratio rule attains the infimum) and the proof of Proposition 2.2 (such a rule rejects where $q$ is large against $p$), JRSS Series B 84 (2022), arXiv:1905.02383. The source does not prove that a finite threshold suffices at positive levels.
