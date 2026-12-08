# Probability bound for energy saver contexts

This page concerns energy savers, the contexts whose chance of being charged under a random minimizer is below the baseline. It answers how often a context drawn uniformly at random is such a saver.

**Minimizers.** Fix an alphabet $\Sigma$ of size $\sigma$, a $k$-mer length $k$, a window size $w$, and a total order $O$ on $\Sigma^k$. A window is a substring of length $w + k - 1$ (exactly $w$ consecutive $k$-mers); the $(w, k, O)$ minimizer selects in each window the position of its smallest $k$-mer under $O$, ties broken by the leftmost occurrence. A random minimizer uses a uniformly random order.

**Charged contexts.** A context is a substring of length $w + k$, i.e. $w + 1$ consecutive $k$-mers, i.e. two consecutive windows. It is charged if the minimizer selects different positions in its two windows. A uniformly random context is a string of length $w + k$ whose characters are drawn independently and uniformly from $\Sigma$.

**Energy.** The energy $E(c)$ of a context $c$ is the probability that $c$ is charged under a random minimizer.

**Savers.** A context is an energy saver if $E(c) < 2/(w+1)$. The deficit of a string $S$ is

$$
D(S) = \sum_c \max\Bigl(0, \tfrac{2}{w+1} - E(c)\Bigr),
$$

with the sum over every context $c$ of $S$.

**Lemma.** A uniformly random context is a saver with probability at most $w\sigma^{-k}$.

## Expansion

A saver needs a repeated last $k$-mer together with more than $(w+1)/2$ distinct $k$-mers, which is rare when $\sigma^k \gg w$. The probability bound follows from union bounds over pairs of positions, each pair coinciding with probability $\sigma^{-k}$.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets", Bioinformatics 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 5 (with Definition 5; proof in Supplementary Section S1.3), <https://doi.org/10.1093/bioinformatics/btab313> (PMC8686682).
