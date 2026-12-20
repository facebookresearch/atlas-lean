# The k-round estimate

Let $L \ge 1$ be a natural number, $q \in (0, 1)$, and let every
member of $H$ have at most $2^k - 1$ elements. With $\rho = 1 - (1 - q)^{Lk}$ and
$P = \Pr_\rho[W \supseteq S \text{ for some } S \in H]$,

$$c_q(H)\,(1 - P) \le \sigma_L(k)\, P,$$

where $\sigma_L(k) = \sum_{i < k} \sum_{j = 2^i}^{2^{i+1} - 1} \binom{2^{i+1} - 1}{j} / L^j$.
