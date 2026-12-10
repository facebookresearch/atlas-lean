# Blockwise q-gram distance

This page defines a distance between two strings that compares their $q$-gram counts block by block, so that $q$-grams must match in roughly the same region of both strings. It is the measure used to compare circular sequences through their rotations.

**Setting.** Strings are arrays $x[0..m-1]$ over a fixed alphabet $\Sigma$ with $|\Sigma| = O(1)$. For $i \le j$, $x[i..j]$ is the factor of $x$ from position $i$ to position $j$. For $q > 0$ the **$q$-gram profile** $G_q(x)$ is the vector indexed by $v \in \Sigma^q$ whose entry is the number of occurrences of $v$ in $x$, and the **$q$-gram distance** is

$$D_q(x,y) = \sum_{v \in \Sigma^q} \bigl| G_q(x)[v] - G_q(y)[v] \bigr| .$$

**Definition (blockwise $q$-gram distance).** Let $|x| = m \le n = |y|$, $q > 0$ and $\beta \ge 1$, with $m$ and $n$ multiples of $\beta$. Cut $x$ into $\beta$ consecutive blocks of length $m/\beta$ and $y$ into $\beta$ blocks of length $n/\beta$, and set

$$D_{\beta,q}(x,y) = \sum_{j=0}^{\beta-1} D_q\!\left(x\!\left[\tfrac{jm}{\beta} .. \tfrac{(j+1)m}{\beta}-1\right],\ y\!\left[\tfrac{jn}{\beta} .. \tfrac{(j+1)n}{\beta}-1\right]\right).$$

$\beta = 1$ recovers $D_q$; larger $\beta$ forces $q$-grams to match in roughly the same region, restoring some of the locality an alignment would have.

## Expansion

The blockwise distance is a filter: in experiments on mitochondrial DNA, the rotation it selects, refined by aligning the end blocks, is close to the rotation chosen by exhaustive Needleman–Wunsch alignment of all rotations at a fraction of the cost.

## Depends on

- [q-gram (seed) filtering lemma for approximate matching](../q-gram-filtering-lemma-for-approximate-matching.md)

## Proof depends on

None.

## Sources

- R. Grossi, C. S. Iliopoulos, R. Mercas, N. Pisanti, S. P. Pissis, A. Retha, F. Vayani, "Circular sequence comparison: algorithms and applications", Algorithms for Molecular Biology 11 (2016) 12, Definition 1, <https://doi.org/10.1186/s13015-016-0076-6>, PMCID PMC4862142.
