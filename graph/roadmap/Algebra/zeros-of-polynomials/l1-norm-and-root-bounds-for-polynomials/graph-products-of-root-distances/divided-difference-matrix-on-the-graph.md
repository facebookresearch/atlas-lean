# Divided-difference matrix on the graph

Let $v_1,\ldots,v_r$ be the distinct roots of a complex polynomial of positive degree, with $r\ge2$ and $|v_1|\le\cdots\le|v_r|$. Let $G$ be a simple undirected graph on these roots with edge set $E$. For $1\le j\le r$ let $I_j=\{i<j:\{v_i,v_j\}\in E\}$, using indices $1\le i\le r$, and let $h_j=|I_j|$. Put $F(z)=(1,z,\ldots,z^{r-1})$ for $z\in\mathbb C$. List each $I_j$ in a fixed order as $i_1,\ldots,i_{h_j}$. Define the $r\times r$ complex matrix $B$ by taking row $j$ to be

$$
B_j=F[v_{i_1},\ldots,v_{i_{h_j}},v_j].
$$

When $I_j$ is empty the row is $F(v_j)$. The order on indices breaks any ties in modulus.

## Depends on

- [An irreflexive symmetric relation](../../../../GraphTheory/graphs-subgraphs-homomorphisms/simple-graphs-and-adjacency/an-irreflexive-symmetric-relation.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Scalar and vector divided differences at complex nodes](complex-divided-differences.md)

## Sources

- P. Escorcielo and D. Perrucci, [*On the Davenport–Mahler bound*](https://arxiv.org/pdf/1606.06572v1), arXiv:1606.06572v1, proof of Theorem 3, pp. 3–4, construction of $W_1$.
- Journal edition: [*Journal of Complexity* **41** (2017), 72–81](https://doi.org/10.1016/j.jco.2016.12.001) (not read; unverified).
