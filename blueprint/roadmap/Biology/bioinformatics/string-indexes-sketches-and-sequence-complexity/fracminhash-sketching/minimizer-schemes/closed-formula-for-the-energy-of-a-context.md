# Closed formula for the energy of a context

This page concerns the energy of a context, which is the probability that a random minimizer selects different positions in the two windows of the context. It answers how this probability depends on the $k$-mers that the context contains.

**Minimizers.** Fix a string $S$ over an alphabet $\Sigma$ of size $\sigma$, a $k$-mer length $k$, a window size $w$, and a total order $O$ on $\Sigma^k$. A window is a substring of length $w + k - 1$ (exactly $w$ consecutive $k$-mers); the $(w, k, O)$ minimizer selects in each window the position of its smallest $k$-mer under $O$, ties broken by the leftmost occurrence. A random minimizer uses a uniformly random order.

**Charged contexts.** A context is a substring of length $w + k$, i.e. $w + 1$ consecutive $k$-mers, i.e. two consecutive windows. It is charged if the minimizer selects different positions in its two windows.

**Energy.** The energy $E(c)$ of a context $c$ is the probability that $c$ is charged under a random minimizer.

**Lemma.** For every context $c$, with $u(c)$ the number of distinct $k$-mers in $c$,
$$
E(c) = \begin{cases} 2/u(c) & \text{if the last } k\text{-mer of } c \text{ occurs only once in } c,\\ 1/u(c) & \text{otherwise.}\end{cases}
$$
In particular, when all $w + 1$ $k$-mers of $c$ are distinct, $E(c) = 2/(w+1)$ (the baseline).

## Expansion

The context is charged exactly when the smallest $k$-mer value of the context sits at its first position (it then leaves the second window) or occurs only at its last position (it then enters only the second window). Each event has probability $1/u(c)$ under a random order. The second event is impossible if the last $k$-mer value also occurs earlier, since both windows would then pick the same earlier occurrence.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets", Bioinformatics 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 4 (proof in Supplementary Section S1.2), <https://doi.org/10.1093/bioinformatics/btab313> (PMC8686682).
