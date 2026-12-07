# Naive algorithm for CSC in $O(m(m+n))$ time

This page concerns the simplest exact method for circular sequence comparison: try every rotation of the shorter string and compute its blockwise $q$-gram distance to the other string. It asks how much time and working space this method needs.

**Setting.** Strings are arrays $x[0..m-1]$ over a fixed alphabet $\Sigma$ with $|\Sigma| = O(1)$. For $i \le j$, $x[i..j]$ is the factor of $x$ from position $i$ to position $j$. The $i$-th rotation of $x$ is $x^{(i)} = x[i..m-1]\,x[0..i-1]$. For $x' = xx$ and $0 \le i < m$, the factor $x'[i..i+m-1]$ is the rotation $x^{(i)}$. For $q > 0$ the **$q$-gram profile** $G_q(x)$ is the vector indexed by $v \in \Sigma^q$ whose entry is the number of occurrences of $v$ in $x$, and the **$q$-gram distance** is

$$D_q(x,y) = \sum_{v \in \Sigma^q} \bigl| G_q(x)[v] - G_q(y)[v] \bigr| .$$

Let $|x| = m \le n = |y|$ and $\beta \ge 1$, with $m$ and $n$ multiples of $\beta$. Cut $x$ into $\beta$ consecutive blocks of length $m/\beta$ and $y$ into $\beta$ blocks of length $n/\beta$. The **$\beta$-blockwise $q$-gram distance** is

$$D_{\beta,q}(x,y) = \sum_{j=0}^{\beta-1} D_q\!\left(x\!\left[\tfrac{jm}{\beta} .. \tfrac{(j+1)m}{\beta}-1\right],\ y\!\left[\tfrac{jn}{\beta} .. \tfrac{(j+1)n}{\beta}-1\right]\right).$$

**Circular sequence comparison (CSC).** Given $x$, $y$ with $m \le n$, $\beta \ge 1$ and $q < m$, find a rotation index $i \in \{0,\dots,m-1\}$ minimizing $D_{\beta,q}(x^{(i)}, y)$.

**Lemma.** With $O(|\Sigma|^q)$ space available, evaluating $D_{\beta,q}(x'[i..i+m-1], y)$ for $x' = xx$ and every $0 \le i < m$ solves CSC in $O(m(m+n))$ time and $O((m+n)/\beta)$ extra space.

## Depends on

- [Blockwise q-gram distance](blockwise-q-gram-distance.md)

## Proof depends on

- [Blockwise q-gram distance in linear time](blockwise-q-gram-distance-in-linear-time.md)

## Sources

- R. Grossi, C. S. Iliopoulos, R. Mercas, N. Pisanti, S. P. Pissis, A. Retha, F. Vayani, "Circular sequence comparison: algorithms and applications", Algorithms for Molecular Biology 11 (2016) 12, Lemma 3, <https://doi.org/10.1186/s13015-016-0076-6>, PMCID PMC4862142.
