# Kekule Count of Parallelogram Benzenoids

The parallelogram-shaped benzenoid built from $m$ rows of $n$ linearly annelated hexagons has exactly $\binom{m+n}{n}$ Kekule structures.

Fix the regular hexagonal tiling of the plane and two translation vectors $e_1,e_2$, each joining the centres of two edge-adjacent hexagons, with angle $60^\circ$ between them. For positive integers $m,n$ let $P(m,n)$ be the benzenoid graph formed by the vertices and edges of the $mn$ hexagons centred at $c_0+ie_1+je_2$ for integers $0\le i\le n-1$ and $0\le j\le m-1$, where $c_0$ is a fixed hexagon centre. Thus each of the $m$ rows is a linear chain of $n$ hexagons, and consecutive rows are shifted by $e_2$. Let $K(G)$ be the number of perfect matchings (Kekule structures) of a graph $G$.

Theorem. For all positive integers $m,n$,

$$
K\bigl(P(m,n)\bigr)=\binom{m+n}{n}=\frac{(m+n)!}{m!\,n!}.
$$

For $m=1$ this recovers the count $n+1$ for the linear acene with $n$ rings, and $P(2,2)$ is pyrene with $6$ Kekule structures.

## Context

Parallelogram benzenoids interpolate between the acenes and compact pericondensed hydrocarbons, and their Kekule counts are among the earliest closed formulas of resonance theory. The binomial form reflects a lattice-path structure of Kekule structures that is used throughout benzenoid enumeration.

## Depends on

None.

## Proof depends on

- [MacMahon Kekule Count of Hexagon-Shaped Benzenoids](macmahon-hexagonal-benzenoid-kekule.md)

## Expansion

The benzenoid $P(m,n)$ is the triangle-adjacency graph of the semiregular hexagon with sides $n,m,1,n,m,1$ in the triangular lattice, whose $nm$ interior lattice points form an $n\times m$ rhombus, so it coincides with the hexagon-shaped benzenoid $O(n,m,1)$. MacMahon's formula with $c=1$ collapses to $\prod_{i=1}^{n}\prod_{j=1}^{m}\frac{i+j}{i+j-1}=\prod_{i=1}^{n}\frac{i+m}{i}=\binom{m+n}{n}$. Alternatively, Kekule structures correspond to families of non-intersecting lattice paths, or one proves the recursion $K(P(m,n))=K(P(m-1,n))+K(P(m,n-1))$ by conditioning on the bonds of a corner hexagon. Prerequisites: lattice coordinates for hexagon centres, the identification of $P(m,n)$ with $O(n,m,1)$ as graphs, the telescoping product evaluation, and the binomial identity.

## Sources

- S. J. Cyvin, I. Gutman, Kekule Structures in Benzenoid Hydrocarbons, Lecture Notes in Chemistry 46, Springer (1988), parallelogram class. [doi:10.1007/978-3-662-00892-8](https://doi.org/10.1007/978-3-662-00892-8)
