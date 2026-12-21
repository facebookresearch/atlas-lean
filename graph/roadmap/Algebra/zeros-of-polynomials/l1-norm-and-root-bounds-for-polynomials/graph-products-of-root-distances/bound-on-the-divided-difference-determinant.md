# Bound on the divided-difference determinant

Let $v_1,\ldots,v_r$ be the distinct roots of a complex polynomial of positive degree, with $r\ge2$ and $|v_1|\le\cdots\le|v_r|$. Let $G$ be a simple undirected graph on these roots with edge set $E$. For $1\le j\le r$ let $I_j=\{i<j:\{v_i,v_j\}\in E\}$, using indices $1\le i\le r$, and let $h_j=|I_j|$. Put $F(z)=(1,z,\ldots,z^{r-1})$ for $z\in\mathbb C$. List each $I_j$ in a fixed order as $i_1,\ldots,i_{h_j}$. Let $B$ be the square matrix with row $j$ equal to $F[v_{i_1},\ldots,v_{i_{h_j}},v_j]$, interpreted as $F(v_j)$ when $h_j=0$. Then

$$
|\det B|\le\left(\frac r{\sqrt 3}\right)^{|E|} r^{r/2}
\prod_{j=1}^r\max\{1,|v_j|\}^{r-1-h_j}.
$$

## Depends on

- [Divided-difference matrix on the graph](divided-difference-matrix-on-the-graph.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [Euclidean length of a divided-difference row](bound-on-a-divided-difference-row.md)
- [Hadamard's determinant inequality](../../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/hadamard-s-inequality-and-determinant-bounds-for/hadamard-s-determinant-inequality/hadamard-determinant-inequality.md)

## Sources

- P. Escorcielo and D. Perrucci, [*On the Davenport–Mahler bound*](https://arxiv.org/pdf/1606.06572v1), arXiv:1606.06572v1, proof of Theorem 3, equation (4), p. 5.
- Journal edition: [*Journal of Complexity* **41** (2017), 72–81](https://doi.org/10.1016/j.jco.2016.12.001) (not read; unverified).
