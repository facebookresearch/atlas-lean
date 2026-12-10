# Li's coefficients $d(m, j)$

For natural numbers $m$ and $j$, the rational number
$d(m, j)$ is $\frac{1}{m+1} \sum_{k} \binom{m+1}{m-k} B_{m-k} \binom{1+k}{j} (-1)^{1+k-j}$, the sum
running over the natural numbers $k$ with $\max(j - 1, 0) \le k \le m$ (so $d(m, j) = 0$ when
$j > m + 1$), where $B_i$ denotes the Bernoulli numbers with the convention $B_1 = +\frac{1}{2}$.

## Sources

- Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024), Article 24.4.1, Definition 4 for $j \ge 1$. At $j=0$ the sum follows the nonnegative-index convention of Lemma 3 and omits the $k=-1$ term $B_{m+1}/(m+1)$.
