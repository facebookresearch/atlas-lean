# Gerschgorin discs along the diagonal homotopy

Let $A=(a_{ij})$ be an $n\times n$ complex matrix with $n\ge 1$. For $1\le i\le n$, write $r_i=\sum_{j\ne i}|a_{ij}|$ and let $D_i=\{z\in\mathbb C:|z-a_{ii}|\le r_i\}$ be its $i$th row disc.

For $0\le t\le 1$, let $A(t)$ keep the diagonal of $A$ and have off-diagonal entries $t a_{ij}$. Its $i$th row disc has center $a_{ii}$ and radius $t r_i$, so it lies in $D_i$. Every eigenvalue of $A(t)$ lies in $\bigcup_{i=1}^n D_i$.

For $I\subseteq\{1,\ldots,n\}$, put

$$U=\bigcup_{i\in I}D_i,\qquad V=\bigcup_{j\notin I}D_j.$$

If both groups of indices are nonempty and $U\cap V=\varnothing$, there is an $\eta>0$ such that $|u-v|\ge\eta$ for all $u\in U$ and $v\in V$.

## Depends on

None.

## Proof depends on

- [Gerschgorin's circle theorem](gerschgorin-circle-theorem.md)

## Sources

- [Sources for the Gerschgorin disc count](README.md#sources-for-the-gerschgorin-disc-count)
