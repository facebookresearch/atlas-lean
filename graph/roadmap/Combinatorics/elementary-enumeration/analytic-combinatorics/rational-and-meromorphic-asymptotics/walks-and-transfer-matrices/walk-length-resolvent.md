# Walk length generating functions

Let $G$ be a weighted adjacency matrix on $k$ vertices indexed by $\mathrm{Fin}\,k$, with entries in a commutative ring $R$. A step from $i$ to $j$ has weight $G_{ij}$, with weight zero for an absent edge; loops are permitted. Let $[z^n]F_{ij}(z)$ be the sum of the product weights of all $n$-step vertex sequences from $i$ to $j$. The constant coefficient of $F$ is the identity matrix. In formal series,

$$F(z)=\sum_{n\ge0}z^nG^n=(I-zG)^{-1}=\frac{\operatorname{adj}(I-zG)}{\det(I-zG)},$$

that is, $\det(I-zG)\cdot F(z) = \operatorname{adj}(I-zG)$. The weights can be real or independent indeterminates, and the determinant in this quotient has constant coefficient one.

## Expansion

Proof prerequisites:

- [Powers of a weighted adjacency matrix sum the weights of walks](../../../../../GraphTheory/algebraic-graph-theory/part-01/adj-matrix-pow-weighted-walk-sum.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§V.5.1, (78)–(79), Proposition V.6(i), (80) and proof (adjugate convention), printed pp. 336–338](https://ac.cs.princeton.edu/home/AC.pdf).
- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, [§12.4, opening transfer-matrix identity before Example 12.10, printed p. 410](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=410).
