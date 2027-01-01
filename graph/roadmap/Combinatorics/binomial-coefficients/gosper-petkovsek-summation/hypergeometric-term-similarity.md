# Similarity of hypergeometric terms

Let $K$ be a field of characteristic zero and let $a,b$ be integers. Two sequences $s : \mathbb{Z}_{\ge a} \to K$ and $t : \mathbb{Z}_{\ge b} \to K$ are **similar** if both are [hypergeometric terms](univariate-hypergeometric-term.md), neither is identically zero, and there exist a nonzero rational function $R \in K(X)$ and an integer $N$ with the following property.

Writing $R = A/B$ in lowest terms with $A,B \in K[X]$ and $B \ne 0$, for every integer $k \ge \max\{N,a,b\}$ we require

$$
B(k) \ne 0 \quad\Longrightarrow\quad s(k) = R(k)\,t(k).
$$

## Sources

- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 3 and Chapter 5 (§5.1–§5.2), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
