# Probability bound for energy spender contexts

This page concerns energy spenders, the contexts whose chance of being charged under a random minimizer is above the baseline. It answers how often a context drawn uniformly at random is such a spender.

**Minimizers.** Fix an alphabet $\Sigma$ of size $\sigma$, a $k$-mer length $k$, a window size $w$, and a total order $O$ on $\Sigma^k$. A window is a substring of length $w + k - 1$ (exactly $w$ consecutive $k$-mers); the $(w, k, O)$ minimizer selects in each window the position of its smallest $k$-mer under $O$, ties broken by the leftmost occurrence. A random minimizer uses an order drawn uniformly at random among all total orders of $\Sigma^k$.

**Charged contexts.** A context is a substring of length $w + k$, i.e. $w + 1$ consecutive $k$-mers, i.e. two consecutive windows. It is charged if the minimizer selects different positions in its two windows. A uniformly random context is a string of length $w + k$ whose characters are drawn independently and uniformly from $\Sigma$.

**Energy.** The energy $E(c)$ of a context $c$ is the probability that $c$ is charged under a random minimizer, the probability taken over the random order with $c$ fixed.

**Spenders.** A context $c$ is an energy spender if $E(c) > 2/(w+1)$. The surplus of a string $S$ is

$$
X(S) = \sum_c \max\Bigl(0, E(c) - \tfrac{2}{w+1}\Bigr),
$$

with the sum over every context $c$ of $S$.

**Lemma.** A uniformly random context is a spender with probability at most $w(w+1)\sigma^{-k}/2$.

## Expansion

A context whose $w + 1$ $k$-mers are all distinct has energy exactly $2/(w+1)$, so a spender must contain two equal $k$-mers. The context has $w(w+1)/2$ pairs of $k$-mer positions, and each pair coincides with probability $\sigma^{-k}$, so a union bound over the pairs gives the stated probability bound.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets", Bioinformatics 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 6 (with Definition 6), <https://doi.org/10.1093/bioinformatics/btab313> (PMC8686682).
