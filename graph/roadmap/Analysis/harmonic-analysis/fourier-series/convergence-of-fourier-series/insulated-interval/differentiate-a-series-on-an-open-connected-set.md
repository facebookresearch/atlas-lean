# Differentiating a series on a preconnected open set

Let $K$ be a nontrivially normed field with a compatible real or complex scalar field structure in the sense of `IsRCLikeNormedField`, and let $E$ be a Banach space over $K$. Let $V\subseteq K$ be open and preconnected, and let $I$ be any index set. Suppose that for all $i\in I$ the function $g_i:K\to E$ has derivative $g_i'(y)$ at every $y\in V$, and that some summable $b:I\to\mathbb R$ satisfies $\|g_i'(y)\|\le b_i$ for all $i\in I$ and $y\in V$. If $(g_i(y_0))_{i\in I}$ is summable at one $y_0\in V$, then at each $y\in V$ the map

$$
z\longmapsto\sum_{i\in I}g_i(z)
$$

has derivative $\sum_{i\in I}g_i'(y)$. Sums here are taken over finite subsets directed by inclusion.

## Sources

- Mathlib, [`hasDerivAt_tsum_of_isPreconnected`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/SmoothSeries.lean#L89-L96).
