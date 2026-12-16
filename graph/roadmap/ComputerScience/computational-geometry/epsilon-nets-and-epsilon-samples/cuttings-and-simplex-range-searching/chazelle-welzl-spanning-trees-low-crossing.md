# Chazelle–Welzl spanning trees with low crossing number

Every n-point set in general position in d-space has a spanning tree, and a spanning path, crossed by every hyperplane at most O(n^(1−1/d)) times, which gives simplex range searching with linear storage in the arithmetic model.

**Theorem (Chazelle and Welzl, 1989).** Fix $d \ge 2$. For a finite $X \subset \mathbb{R}^d$ and a graph $T$ on $X$, a closed halfspace $h$ *crosses* an edge $\{x, y\}$ if $|h \cap \{x, y\}| = 1$; the *crossing number* of $T$ is the maximum over closed halfspaces $h$ of the number of edges of $T$ crossed by $h$. There is $C_d$ such that every set $X$ of $n \ge 2$ points in general position in $\mathbb{R}^d$ (no $d+1$ on a hyperplane) has a spanning tree with crossing number at most $C_d n^{1 - 1/d}$, and also a spanning path with crossing number at most $2C_d n^{1 - 1/d}$.

Consequence (same paper): in the semigroup arithmetic model, simplex range searching on $n$ points in $\mathbb{R}^d$ can be done with $O(n)$ storage and query time $O(n^{1-1/d}\alpha(n))$, where $\alpha$ is an inverse of Ackermann's function; the factor $\alpha(n)$ comes from answering the $O(n^{1-1/d})$ interval queries along the path. For general set systems whose dual shatter function is $O(m^d)$, Welzl's earlier theorem gives crossing number $O(n^{1-1/d}\log n)$; removing the logarithm in that generality needs the later packing lemma of Haussler and is not part of this statement.

## Expansion

Iterative reweighting. Use a finite test set of hyperplanes representing all combinatorially distinct ways of splitting $X$, each with weight $1$. Build the tree edge by edge: among the points not yet connected, the cutting lemma (or an ε-net argument) applied to the weighted test hyperplanes shows that when $k$ points remain, some pair of them is separated by test hyperplanes of total weight at most an $O(k^{-1/d})$ fraction of the total; add that edge and double the weight of every test hyperplane crossing it. The total weight stays at most $W_0 \prod_k (1 + O(k^{-1/d})) = W_0 e^{O(n^{1-1/d})}$, while a hyperplane crossing $\kappa$ edges has weight $2^\kappa$, so $\kappa = O(\log W_0 + n^{1 - 1/d}) = O(n^{1 - 1/d})$ as $W_0$ is polynomial in $n$.

A spanning path is obtained from a depth-first traversal of the tree, shortcutting repeated vertices: each path edge is crossed only if one of the tree edges on the corresponding walk is crossed, and each tree edge is walked twice, so the crossing number at most doubles.

Key unstated prerequisites needed before this node is ready for formalization:

- The cutting lemma or the ε-net theorem for weighted hyperplanes
- Multiplicative reweighting over a finite test set of hyperplanes
- Converting spanning trees into spanning paths by shortcutting a traversal

## Depends on

- [ε-net theorem](../epsilon-net-theorem.md)
- [Point–line duality](../../arrangements-and-duality/point-line-duality.md)

## Proof depends on

- [ε-net theorem](../epsilon-net-theorem.md)
- [Point–line duality](../../arrangements-and-duality/point-line-duality.md)

## Sources

- B. Chazelle and E. Welzl, "Quasi-optimal range searching in spaces of finite VC-dimension", *Discrete & Computational Geometry* 4 (1989), 467–489, [https://doi.org/10.1007/bf02187743](https://doi.org/10.1007/bf02187743) (main theorems: spanning trees with crossing number O(n^{1-1/d}) for points and hyperplanes, and the arithmetic-model range searching bounds).
- J. Matoušek, "Geometric range searching", *ACM Computing Surveys* 26(4) (1994), 422–461, [https://doi.org/10.1145/197405.197408](https://doi.org/10.1145/197405.197408) (Sections 3–5 and the summary table of simplex range searching bounds).
