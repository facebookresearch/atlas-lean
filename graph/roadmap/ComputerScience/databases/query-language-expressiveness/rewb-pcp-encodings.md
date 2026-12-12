# Encoding a Post correspondence solution around a binding witness

Fix $i\geq 1$ and an instance $P=((u_1,v_1),\ldots,(u_N,v_N))$ of the Post correspondence problem over a finite alphabet $\Sigma$. Introduce tile markers $M_1,\ldots,M_N$ and a delimiter $\#$, distinct from the tile letters and from the letters of the binding witness $r_i$ of Definition 3.1. The paper writes the tile markers as indexed dollar signs.

Let $\ell_1,\ldots,\ell_m$ be a nonempty solution: the top and bottom concatenations along these indices are the same word, of length $r$. Its encodings are the data words

$$
\theta_1\,(\#,d_1)\,z\,(\#,d_2)\,\theta_2, \qquad z\in L(r_i),
$$

with the following labels and data:

- The letter projections of $\theta_1$ and $\theta_2$ are respectively the concatenations of the blocks $M_{\ell_j}u_{\ell_j}$ and $M_{\ell_j}v_{\ell_j}$, in order for $j=1,\ldots,m$.
- The $j$-th marker carries the same datum $h_j$ on both sides. Count non-marker letters independently of tile boundaries: the $p$-th such letter on each side carries the same datum $c_p$.
- The data $c_1,\ldots,c_r,d_1,d_2,h_1,\ldots,h_m$ are arbitrary pairwise-distinct values. Appendix A.3 writes $1,\ldots,r$ for the $c_p$: the numbers name these distinct position data up to renaming, not fixed numerical constants that a word must contain. The middle word $z$ is constrained by $L(r_i)$, not by a pairing of its positions with the two sides.

## Expansion

The projection onto tiles and the pairing of positions use different indices: the two sides agree at corresponding markers and at corresponding positions in the concatenated word, not necessarily at the ends of corresponding tile words.

## Depends on

- [A solution of a Post correspondence instance](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)
- [Data words and the binding witnesses of Definition 3.1](regular-expressions-with-binding-and-levels.md)

## Proof depends on

None (definition).

## Sources

- M. Praveen and B. Srivathsan, [*Nesting Depth of Operators in Graph Database Queries: Expressiveness vs. Evaluation Complexity*](https://doi.org/10.4230/LIPIcs.ICALP.2016.117), ICALP 2016, Definition 3.1 (p. 117:5) and the encoding in the proof idea of Theorem 3.4 (p. 117:7). The [full version](https://arxiv.org/abs/1603.00658v2), Appendix A.3, p. 16, gives the two block sequences and the distinctness condition.
