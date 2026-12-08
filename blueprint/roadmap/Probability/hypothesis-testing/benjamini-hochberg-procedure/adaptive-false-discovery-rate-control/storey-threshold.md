# Storey–Benjamini–Hochberg thresholds

For $q, \lambda \in \mathbb{R}$, $p \in \mathbb{R}^m$
and $k \in \mathbb{N}$, the $k$-th Storey-BH threshold is $\min(\lambda, qk/(m\hat\pi_0(\lambda)))$,
where $\hat\pi_0(\lambda) = (\#\{j : p_j > \lambda\} + 1)/((1-\lambda)m)$ is the finite-sample
(plus-one) Storey estimator: Benjamini–Hochberg at the adaptive level $q/\hat\pi_0$, capped at
$\lambda$. Real division and inversion use $x/0 = 0$ and $0^{-1} = 0$.

## Sources

- J. D. Storey, J. E. Taylor and D. Siegmund, "Strong control, conservative point estimation and simultaneous conservative consistency of false discovery rates: a unified approach", *Journal of the Royal Statistical Society Series B* 66 (2004), 187–205, §2.2, (5)–(6); the threshold here extends their finite-sample capped procedure beyond its statistical domain.
