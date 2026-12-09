# Generalized Dowling geometry of a group presentation

A *triangle matroid* has rank three and a basis $B=\{b^{(1)},b^{(2)},b^{(3)}\}$ such that every element lies on a line spanned by two members of $B$. Kühne and Yashfe use the three sides to encode a group presentation by a multiplicative von Staudt construction.

Let $\langle S\mid R\rangle$ be the finite presentation in the construction, with each relator a word of length three. Put one copy of each label $e$, $s$ and $s^{-1}$ ($s\in S$) on each side, where $e$ is the identity label. Write $a^{(i)}$ for the copy of $a$ on the side through $b^{(i)}$ and $b^{(i+1)}$, with indices cyclic modulo three. These labeled points and the three vertices form the ground set of the generalized Dowling geometry $N_{S,R}$.

Its dependent rank-two flats are specified by the following list (Definition 4.3):

- Each side contains its two vertices and all its labeled points.
- For every $s\in S$ and every permutation $(i,j,k)$ of $(1,2,3)$, the points $s^{(i)},(s^{-1})^{(j)},e^{(k)}$ form a line.
- The three identity points $e^{(1)},e^{(2)},e^{(3)}$ form a line.
- Each relator $xyz\in R$ gives the line through $x^{(2)},y^{(1)},z^{(3)}$, in that side order.

## Depends on

- [Matroids](matroids-given-by-rank-functions.md)
- [Finitely presented group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)

## Proof depends on

None.

## Sources

- L. Kühne and G. Yashfe, “Representability of matroids by $c$-arrangements is undecidable”, *Israel Journal of Mathematics* 252 (2022), 95–147, [doi:10.1007/s11856-022-2345-z](https://doi.org/10.1007/s11856-022-2345-z). In [arXiv:1912.06123v2](https://arxiv.org/abs/1912.06123v2): §2, first paragraph (the multiplicative von Staudt construction); Definition 3.9 and Lemma 3.10 (presentation and length-three relators); Definitions 4.1 and 4.3 (triangle and generalized Dowling geometry).
