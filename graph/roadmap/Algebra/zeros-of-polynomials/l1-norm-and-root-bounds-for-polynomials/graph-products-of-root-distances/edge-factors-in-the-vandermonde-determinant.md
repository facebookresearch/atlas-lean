# Edge factors in the Vandermonde determinant

Let $v_1,\ldots,v_r$ be the distinct roots of a complex polynomial of positive degree, with $r\ge2$ and $|v_1|\le\cdots\le|v_r|$. Let $G$ be a simple undirected graph on these roots with edge set $E$. For $1\le j\le r$ let $I_j=\{i<j:\{v_i,v_j\}\in E\}$, using indices $1\le i\le r$, and let $h_j=|I_j|$. Put $F(z)=(1,z,\ldots,z^{r-1})$ for $z\in\mathbb C$. List each $I_j$ in a fixed order as $i_1,\ldots,i_{h_j}$. Let $W$ have rows $F(v_j)$ and $B$ have rows $F[v_{i_1},\ldots,v_{i_{h_j}},v_j]$, with a singleton argument when $h_j=0$. Then

$$
\det W=\det B\prod_{j=1}^r\prod_{i\in I_j}(v_j-v_i).
$$

Each empty product equals one.

## Depends on

- [Divided-difference matrix on the graph](divided-difference-matrix-on-the-graph.md)
- [Vandermonde determinant](vandermonde-determinant.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Vector divided differences as linear combinations](divided-difference-as-a-linear-combination.md)
- [Determinant after replacing a row by a linear combination](determinant-after-a-row-combination.md)

## Sources

- P. Escorcielo and D. Perrucci, [*On the Davenport–Mahler bound*](https://arxiv.org/pdf/1606.06572v1), arXiv:1606.06572v1, proof of Theorem 3, equation (3), p. 4.
- Journal edition: [*Journal of Complexity* **41** (2017), 72–81](https://doi.org/10.1016/j.jco.2016.12.001) (not read; unverified).
