# Euclidean length of a divided-difference row

Let $v_1,\ldots,v_r$ be the distinct roots of a complex polynomial of positive degree, with $r\ge2$ and $|v_1|\le\cdots\le|v_r|$. Let $G$ be a simple undirected graph on these roots with edge set $E$. For $1\le j\le r$ let $I_j=\{i<j:\{v_i,v_j\}\in E\}$, using indices $1\le i\le r$, and let $h_j=|I_j|$. Put $F(z)=(1,z,\ldots,z^{r-1})$ for $z\in\mathbb C$. List each $I_j$ in a fixed order as $i_1,\ldots,i_{h_j}$. For every $j$, the row $B_j=F[v_{i_1},\ldots,v_{i_{h_j}},v_j]$ satisfies

$$
\|B_j\|_2\le\left(\frac r{\sqrt 3}\right)^{h_j}\sqrt r\,\max\{1,|v_j|\}^{r-1-h_j}.
$$

Here $\|B_j\|_2$ is the square root of the sum of the squared moduli of its entries. The bound includes $h_j=0$, with $B_j=F(v_j)$.

## Depends on

- [Divided-difference matrix on the graph](divided-difference-matrix-on-the-graph.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Divided difference of a complex monomial](complex-monomial-divided-difference.md)
- [Number of multisets of a fixed size](number-of-multisets-of-a-fixed-size.md)
- [Bound for a sum of squared binomial coefficients](sum-of-squared-binomial-coefficients.md)

## Sources

- P. Escorcielo and D. Perrucci, [*On the Davenport–Mahler bound*](https://arxiv.org/pdf/1606.06572v1), arXiv:1606.06572v1, proof of Theorem 3, pp. 4–5, estimate preceding (4).
- Journal edition: [*Journal of Complexity* **41** (2017), 72–81](https://doi.org/10.1016/j.jco.2016.12.001) (not read; unverified).
