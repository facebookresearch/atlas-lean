# Fixed-point ring encoding: the signed range

For `k : ℕ`, the set
$\mathbb{Z}_{\langle k\rangle} = \{-2^{k-1}+1, \dots, 2^{k-1}-1\}$ of the integers $\bar x$ with
$-2^{k-1} + 1 \le \bar x \le 2^{k-1} - 1$, where $k - 1$ is truncated subtraction, so that
$\mathbb{Z}_{\langle 0\rangle} = \{0\}$.

## Sources

- Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §2.2, for $k > 0$.
