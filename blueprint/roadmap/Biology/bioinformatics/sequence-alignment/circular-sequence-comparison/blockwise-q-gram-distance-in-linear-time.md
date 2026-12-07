# Blockwise q-gram distance in linear time

This page concerns the cost of evaluating the $\beta$-blockwise $q$-gram distance between two strings. It asks how much time and working space the computation needs when a table indexed by all $q$-grams is available.

**Setting.** Strings are arrays $x[0..m-1]$ over a fixed alphabet $\Sigma$ with $|\Sigma| = O(1)$. For $i \le j$, $x[i..j]$ is the factor of $x$ from position $i$ to position $j$. For $q > 0$ the **$q$-gram profile** $G_q(x)$ is the vector indexed by $v \in \Sigma^q$ whose entry is the number of occurrences of $v$ in $x$, and the **$q$-gram distance** is

$$D_q(x,y) = \sum_{v \in \Sigma^q} \bigl| G_q(x)[v] - G_q(y)[v] \bigr| .$$

Let $|x| = m \le n = |y|$ and $\beta \ge 1$, with $m$ and $n$ multiples of $\beta$. Cut $x$ into $\beta$ consecutive blocks of length $m/\beta$ and $y$ into $\beta$ blocks of length $n/\beta$. The **$\beta$-blockwise $q$-gram distance** is

$$D_{\beta,q}(x,y) = \sum_{j=0}^{\beta-1} D_q\!\left(x\!\left[\tfrac{jm}{\beta} .. \tfrac{(j+1)m}{\beta}-1\right],\ y\!\left[\tfrac{jn}{\beta} .. \tfrac{(j+1)n}{\beta}-1\right]\right).$$

**Lemma.** With $O(|\Sigma|^q)$ space available, $D_{\beta,q}(x,y)$ can be computed in $O(m+n)$ time and $O((m+n)/\beta)$ extra space.

## Expansion

The lemma applies the linear-time $q$-gram distance computation to each of the $\beta$ block pairs in turn, so the extra space is that of one pair of blocks of lengths $m/\beta$ and $n/\beta$.

## Depends on

- [Blockwise q-gram distance](blockwise-q-gram-distance.md)

## Proof depends on

- [Blockwise q-gram distance](blockwise-q-gram-distance.md)

## Sources

- R. Grossi, C. S. Iliopoulos, R. Mercas, N. Pisanti, S. P. Pissis, A. Retha, F. Vayani, "Circular sequence comparison: algorithms and applications", Algorithms for Molecular Biology 11 (2016) 12, Lemma 2, <https://doi.org/10.1186/s13015-016-0076-6>, PMCID PMC4862142.
