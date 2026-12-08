# Moments of power-law slowest first passage times

This page concerns the moments of the $(k+1)$-st slowest of $N$ independent first passage times when the survival probability of one searcher decays like a power law. It answers which moments are finite and how the finite ones grow when the number $N$ of searchers grows.

Let $\tau > 0$ be a first passage time and let $\tau_1, \dots, \tau_N$ be $N$ independent copies of $\tau$, with order statistics $T_{1,N} \le \dots \le T_{N,N}$. So $T_{N-k,N}$ is the $(k+1)$-st slowest of the $N$ copies, for a fixed integer $k \ge 0$. Suppose its survival probability decays like a power law: $\mathbb P(\tau > t) \sim (\lambda t)^{-p}$ as $t \to \infty$, for some $\lambda > 0$ and $p > 0$.

Here $f \sim g$ means that $f/g \to 1$ in the stated limit. The moment order $m$ is a real number, $\mathbb E$ is expectation, and $\mathbb E[\tau]$ is the mean first passage time of one searcher. The gamma function is $\Gamma(s) = \int_0^\infty u^{s-1} e^{-u}\,du$ for $s > 0$.

**Theorem.** For $N > k$, $\mathbb E[T_{N-k,N}^m] = \infty$ whenever $m \ge (k+1)p$, while for $0 < m < (k+1)p$,
$$\mathbb E\bigl[T_{N-k,N}^m\bigr] \sim \lambda^{-m} N^{m/p}\, \frac{\Gamma(k + 1 - m/p)}{\Gamma(k+1)} \qquad (N \to \infty).$$
Consequently, if $p \le 1 < (k+1)p \le Np$, then $\mathbb E[\tau] = \infty$ but $\mathbb E[T_{N-k,N}] < \infty$: for $p = 1$ each searcher has infinite mean first passage time, yet the second slowest of $N \ge 2$ searchers has finite mean.

## Depends on

None.

## Proof depends on

- [Power-law slowest first passage times: limit law](power-law-slowest-first-passage-times-limit-law.md)

## Expansion

In this section, $Z_k$ is the limit in distribution of $\lambda T_{N-k,N} N^{-1/p}$ from [Power-law slowest first passage times: limit law](power-law-slowest-first-passage-times-limit-law.md). It satisfies $Z_k \overset{d}{=} (E_1 + \dots + E_{k+1})^{-1/p}$, where $\overset{d}{=}$ is equality in distribution and $E_1, \dots, E_{k+1}$ are independent exponential random variables with rate $1$.

Finiteness of moments follows from the exact law: $\mathbb P(T_{N-k,N} > t)$ behaves like $\binom{N}{k+1}\mathbb P(\tau > t)^{k+1} \asymp t^{-(k+1)p}$. For the asymptotics fix a real exponent $r$ with $m < r < (k+1)p$; an even integer need not exist there (for $k = 0$, $p = 1$, $m = 1/2$ even the second moment is infinite). Put $X_N = \lambda T_{N-k,N} N^{-1/p}$. Choose $t_0$ and $C$ with $\mathbb P(\tau > t) \le C(\lambda t)^{-p}$ for $t \ge t_0$. The union bound over $(k+1)$-subsets gives $\mathbb P(T_{N-k,N} > t) \le \binom{N}{k+1}\mathbb P(\tau > t)^{k+1} \le \bigl(N\,\mathbb P(\tau > t)\bigr)^{k+1}/(k+1)!$, so $\mathbb P(X_N > x) \le (Cx^{-p})^{k+1}/(k+1)!$ for all $x \ge \lambda t_0$ and all $N$. Integrating, $\sup_N \mathbb E[X_N^r] \le (\lambda t_0)^r + \int_{\lambda t_0}^\infty r x^{r-1}(Cx^{-p})^{k+1}/(k+1)!\,dx < \infty$, so $\{X_N^m\}_N$ is uniformly integrable, and the convergence in distribution $X_N \to Z_k$ gives $\mathbb E[X_N^m] \to \mathbb E[Z_k^m] = \Gamma(k+1-m/p)/\Gamma(k+1)$, from the Gamma law of $E_1 + \dots + E_{k+1}$.

## Sources

- S. D. Lawley and J. Johnson, *Slowest first passage times, redundancy, and menopause timing*, J. Math. Biol. (2023), <https://doi.org/10.1007/s00285-023-01921-9>; arXiv:2206.09255. Numbering as in arXiv v2: Section 2.3, the remark before Theorem 6, Theorem 6 and display (21) (journal version: Theorem 5).
