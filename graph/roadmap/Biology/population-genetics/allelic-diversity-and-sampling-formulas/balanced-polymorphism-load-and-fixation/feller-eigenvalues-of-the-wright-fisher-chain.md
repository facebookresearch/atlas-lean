# Feller's eigenvalues of the neutral Wright–Fisher chain

The neutral Wright–Fisher chain has an explicit spectrum: the eigenvalues of its transition matrix are the falling-factorial ratios $(M)_k/M^k$, so expected heterozygosity decays exactly by the factor $1 - 1/M$ per generation.

Let $X_t \in \{0, 1, \dots, M\}$ with $M \ge 2$ gene copies be the neutral Wright–Fisher chain with transition matrix $P(i, j) = \binom{M}{j}(i/M)^j(1 - i/M)^{M-j}$, and write $(M)_k = M(M-1)\cdots(M-k+1)$.

**Theorem (Feller, 1951).** Under the hypotheses above, $P$ maps each polynomial in the state of degree $k$ to a polynomial of degree at most $k$, multiplying the leading coefficient by $(M)_k/M^k$, so the eigenvalues of $P$ are

$$
\lambda_k = \frac{(M)_k}{M^k} = \prod_{j=0}^{k-1}\Big(1 - \frac{j}{M}\Big), \qquad k = 0, 1, \dots, M,
$$

with $\lambda_0 = \lambda_1 = 1$ for the two absorbing states and $\lambda_2 = 1 - 1/M$; in particular $\mathbb{E}[H(X_{t+1}) \mid X_t] = (1 - 1/M)H(X_t)$ for the heterozygosity $H$.

## Depends on

- [Neutral Wright–Fisher transition matrix](../../wright-fisher-markov-chain/wright-fisher.md)
- [Heterozygosity of a Wright–Fisher state](../../wright-fisher-markov-chain/heterozygosity.md)

## Proof depends on

- [Neutral Wright–Fisher transition matrix](../../wright-fisher-markov-chain/wright-fisher.md)
- [Heterozygosity of a Wright–Fisher state](../../wright-fisher-markov-chain/heterozygosity.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Neutral Wright–Fisher transition matrix and binomial factorial moments.
2. Triangular action on polynomials in the falling-factorial basis.
3. Eigenvalues and the exact decay of heterozygosity.

## Sources

- [W. Feller, *Diffusion processes in genetics*, Proc. Second Berkeley Symp. Math. Statist. Probab., Univ. California Press (1951), 227–246](https://doi.org/10.1525/9780520411586-018)
