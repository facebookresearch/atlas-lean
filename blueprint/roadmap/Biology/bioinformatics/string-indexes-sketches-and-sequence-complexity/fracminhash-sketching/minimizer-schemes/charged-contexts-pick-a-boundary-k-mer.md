# Charged contexts pick a boundary k-mer

This page characterizes, for an arbitrary minimizer, which contexts (pairs of consecutive windows) are charged, in terms of the positions that the minimizer picks in the two windows of the context.

Let $\Sigma = \{0, 1, \dots, \sigma - 1\}$ be a fixed alphabet with $\sigma \ge 2$. A **minimizer** is a triple $(w, k, O)$ with integers $w, k \ge 1$ and a total order $O$ on $\Sigma^k$. A **window** is a string of length $w + k - 1$, i.e. $w$ overlapping $k$-mers; the minimizer maps a window to the position of its $O$-smallest $k$-mer, ties broken by taking the leftmost one.

A **context** is a string of length $w + k$, i.e. two consecutive windows (equivalently $w + 1$ consecutive $k$-mers). Its first window consists of its first $w$ $k$-mers and its last window of its last $w$ $k$-mers, and the positions picked in both windows are counted as positions in the context. It is **charged** if the minimizer picks different positions in its first and its last window.

**Lemma (charged contexts).** A context is charged if and only if the minimizer picks the first $k$-mer of the first window or the last $k$-mer of the last window.

## Expansion

*Lemma.* If the first or last $k$-mer of the context is picked, it lies in only one of the two windows, so the two picks differ. Otherwise both windows pick a $k$-mer from their common part; if they picked different ones, both picks would lie in both windows and one of them would not be minimal, a contradiction.

## Sources

- H. Zheng, C. Kingsford and G. Marçais, "Improved design and analysis of practical minimizers", Bioinformatics 36 (Suppl. 1) (2020), Section 2.1 (Lemma 1), <https://doi.org/10.1093/bioinformatics/btaa472> (PMC8248892).
