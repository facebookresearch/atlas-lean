# Resolution of Erdős Problem 133, second question

It is not the case that for every real $K$ and all sufficiently large $n$, every triangle-free simple graph on $\{0, \dots, n-1\}$ in which any two distinct vertices are adjacent or have a common neighbour (diameter at most $2$) has a vertex of degree at least $K\sqrt{n}$. Equivalently, for some real $K$ there are infinitely many $n$ with a triangle-free graph on $\{0, \dots, n-1\}$ of diameter at most $2$ whose degrees are all below $K\sqrt{n}$. That is, the proposition [Erdős Problem 133, second question](triangle-free-diameter-two-degree-super.md) is false.

## Remarks

Write $f(n)$ for the least maximum degree of a triangle-free graph on $n$ vertices with diameter $2$. Erdős and Pach asked whether $f(n)/\sqrt{n} \to \infty$. The answer is no: Bloom records that Hanson and Seyffarth (1984) proved $f(n) \le (\sqrt{2} + o(1))\sqrt{n}$, using a Cayley graph on $\mathbb{Z}/n\mathbb{Z}$ whose generating set is a symmetric complete sum-free set of size $\sim \sqrt{n}$. For the order of $f(n)$, the Moore bound, from counting the vertices within distance $2$ of one vertex, gives $f(n) \ge (1 - o(1))\sqrt{n}$, and Füredi and Seress (1994) sharpened the upper bound to $(2/\sqrt{3} + o(1))\sqrt{n}$. Bloom records the precise asymptotic of $f(n)$ as open.

## Sources

- T. F. Bloom, Erdős Problems, Problem #133, https://www.erdosproblems.com/133.
- D. Hanson and K. Seyffarth, k-saturated graphs of prescribed maximum degree, Congr. Numer. 44 (1984), 127–138.
- Z. Füredi and Á. Seress, Maximal triangle-free graphs with restrictions on the degrees, J. Graph Theory 18 (1994), 11–24.
