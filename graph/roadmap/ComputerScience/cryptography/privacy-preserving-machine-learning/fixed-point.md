# Fixed-point ring encoding: the fixed-point type

For `k f : ℕ`, the set
$\mathbb{Q}_{\langle k,f\rangle}$ of the rationals $\bar x \cdot 2^{-f}$ for $\bar x$ in the
signed range $\mathbb{Z}_{\langle k\rangle} = \{-2^{k-1}+1, \dots, 2^{k-1}-1\}$ (`signedRange k`),
where $k - 1$ is truncated subtraction, so that $k = 0$ gives $\{0\}$.

## Sources

- Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §2.2, for $k > 0$ and $0 \le f \le k$.
