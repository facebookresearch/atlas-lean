# Suffix-array exact CSC in $O(\beta m + n)$ time

This page concerns how fast circular sequence comparison under the blockwise $q$-gram distance can be solved exactly. The question is how fast one can find a rotation of one string whose blockwise $q$-gram distance to another string is minimum.

**Setting.** Strings are arrays $x[0..m-1]$ over a fixed alphabet $\Sigma$ with $|\Sigma| = O(1)$. For $i \le j$, $x[i..j]$ is the factor of $x$ from position $i$ to position $j$. The $i$-th rotation of $x$ is $x^{(i)} = x[i..m-1]\,x[0..i-1]$. For $q > 0$ the **$q$-gram profile** $G_q(x)$ is the vector indexed by $v \in \Sigma^q$ whose entry is the number of occurrences of $v$ in $x$, and the **$q$-gram distance** is

$$D_q(x,y) = \sum_{v \in \Sigma^q} \bigl| G_q(x)[v] - G_q(y)[v] \bigr| .$$

Let $|x| = m \le n = |y|$ and $\beta \ge 1$, with $m$ and $n$ multiples of $\beta$. Cut $x$ into $\beta$ consecutive blocks of length $m/\beta$ and $y$ into $\beta$ blocks of length $n/\beta$. The **$\beta$-blockwise $q$-gram distance** is

$$D_{\beta,q}(x,y) = \sum_{j=0}^{\beta-1} D_q\!\left(x\!\left[\tfrac{jm}{\beta} .. \tfrac{(j+1)m}{\beta}-1\right],\ y\!\left[\tfrac{jn}{\beta} .. \tfrac{(j+1)n}{\beta}-1\right]\right).$$

**Circular sequence comparison (CSC).** Given $x$, $y$ with $m \le n$, $\beta \ge 1$ and $q < m$, find a rotation index $i \in \{0,\dots,m-1\}$ minimizing $D_{\beta,q}(x^{(i)}, y)$.

**Theorem.** CSC can be solved exactly in $O(\beta m + n)$ time and space.

## Expansion

Build the suffix array and LCP array of $xxy$ in linear time and use them to replace every $q$-gram of $x' = xx$ and $y$ by its rank among distinct $q$-grams, so each $q$-gram becomes a single integer letter. For $\beta = 1$, keep a difference vector $\mathrm{diff} = P(y) - P(\text{window})$ of rank counts between $y$ and the current length-$m$ window of $x'$, together with the running distance $\delta_i = \sum |\mathrm{diff}|$. Shifting the window by one position removes one rank and adds one rank, so $\mathrm{diff}$ changes in two coordinates and $\delta_{i+1}$ is $\delta_i \pm 1 \pm 1$ according to the signs of those coordinates before the update: $O(1)$ per shift, $O(m+n)$ overall. For general $\beta$, one window per block is maintained and each shift moves one $q$-gram across each of the $\beta$ block boundaries, costing $O(\beta)$ per shift.

## Depends on

- [Blockwise q-gram distance](blockwise-q-gram-distance.md)

## Proof depends on

- [Blockwise q-gram distance](blockwise-q-gram-distance.md)

## Sources

- R. Grossi, C. S. Iliopoulos, R. Mercas, N. Pisanti, S. P. Pissis, A. Retha, F. Vayani, "Circular sequence comparison: algorithms and applications", Algorithms for Molecular Biology 11 (2016) 12, Theorem 1, <https://doi.org/10.1186/s13015-016-0076-6>, PMCID PMC4862142.
