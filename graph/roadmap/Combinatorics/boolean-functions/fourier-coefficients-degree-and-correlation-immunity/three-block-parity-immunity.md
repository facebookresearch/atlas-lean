# Three parity blocks attain the biased correlation-immunity bound

Take three independent blocks of $m>0$ fair signs and accept exactly when their three full
parities agree. The acceptance probability is $1/4$. Fixing arbitrarily chosen positions
to arbitrary signs leaves this probability unchanged whenever fewer than $2m$ bits are
fixed. Fixing two whole blocks to positive signs raises acceptance to $1/2$. Thus this
biased predicate on $3m$ bits has immunity of precisely order $\max\{2m-1,0\}$, where
immunity means that every restriction of at most that many bits preserves the mean.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Example 6.16, pp. 147–148, uses two overlapping parities and gives acceptance probability $1/4$ and immunity through $2m-1$ fixed bits; Theorem 6.25, p. 151, gives the ceiling. The equal-block-parity formulation and explicit restriction changing the probability to $1/2$ are proved here.
