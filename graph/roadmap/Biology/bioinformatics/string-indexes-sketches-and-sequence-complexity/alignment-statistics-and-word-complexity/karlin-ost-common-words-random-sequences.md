# Karlin-Ost maximal length of common words among random sequences

Among several independent random letter sequences, the length of the longest word occurring in at least r of them grows like r log n divided by log(1/λ_r), where λ_r is the probability that r random letters coincide, with explicit extreme-value fluctuations.

Let $s\ge r\ge2$ and let $S_1,\dots,S_s$ be independent sequences of length $n$ with i.i.d. letters of law $(p_a)$ on a finite alphabet, not concentrated on one letter, and let $\lambda_r=\sum_ap_a^{\,r}\in(0,1)$. Let $K_n$ be the largest $\ell$ such that some word of length $\ell$ occurs in at least $r$ of the sequences.

**Theorem (Karlin–Ost, 1988).** Under the hypotheses above,

$$
\frac{K_n}{\log n}\ \longrightarrow\ \frac{r}{\log(1/\lambda_r)}\qquad\text{in probability as }n\to\infty,
$$

and $K_n-r\log n/\log(1/\lambda_r)$ has an explicit extreme-value limit behaviour along suitable subsequences, reflecting the lattice nature of word lengths. The heuristic is that there are about $n^r$ choices of starting positions and a fixed $r$-tuple matches over $\ell$ letters with probability $\lambda_r^{\ell}$.

## Depends on

None.

## Proof depends on

- [Chen–Stein Poisson approximation: two moments suffice](../../../../Probability/central-limit-theorems/poisson-limit-theorem/chen-stein-poisson-approximation-two-moments-suffice.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Common words among r of s sequences and coincidence probabilities.
2. Poisson approximation for occurrences of long common words.
3. Law of large numbers log n / log(1/lambda_r) and limit distribution.

## Sources

- [S. Karlin and F. Ost, *Maximal Length of Common Words Among Random Letter Sequences*, The Annals of Probability (1988)](https://doi.org/10.1214/aop/1176991772)
