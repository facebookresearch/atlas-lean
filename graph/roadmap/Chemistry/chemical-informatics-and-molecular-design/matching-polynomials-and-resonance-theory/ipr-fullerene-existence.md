# Isolated-Pentagon Fullerene Existence Theorem

An isolated-pentagon fullerene with $n$ vertices exists exactly when $n=60$ or $n$ is an even number at least $70$, and the truncated icosahedron is the only one on $60$ vertices.

A fullerene graph is a finite $3$-connected $3$-regular plane graph every face of which (including the outer face) is bounded by a pentagon or a hexagon. By Euler's formula every fullerene graph has exactly $12$ pentagonal faces, an even number $n$ of vertices, and $n\ge 20$. A fullerene graph satisfies the isolated-pentagon rule (is IPR) if no two pentagonal faces share an edge.

Theorem. (i) For an integer $n$, there exists an IPR fullerene graph with $n$ vertices if and only if

$$
n=60\quad\text{or}\quad\bigl(n\ \text{even and}\ n\ge 70\bigr).
$$

(ii) Up to isomorphism, the unique IPR fullerene graph with $60$ vertices is the graph of the truncated icosahedron. In particular no IPR fullerene graph has $62$, $64$, $66$ or $68$ vertices.

## Context

The isolated-pentagon rule is the empirical stability criterion for carbon cages, since abutting pentagons create strain and antiaromatic destabilization. The theorem explains why buckminsterfullerene and the $70$-atom cage are the smallest stable fullerenes observed.

## Depends on

None.

## Proof depends on

None.

## Expansion

Let $h$ be the number of hexagons; Euler's formula gives $n=20+2h$. In an IPR fullerene each pentagon has five hexagonal neighbours and each hexagon has at most three pentagonal neighbours (they must occupy non-adjacent sides), so $5\cdot 12\le 3h$, hence $h\ge 20$ and $n\ge 60$; equality forces every hexagon to alternate pentagon and hexagon neighbours, which determines the truncated icosahedron. The non-existence for $62\le n\le 68$ is established by exhaustive enumeration of fullerene isomers (spiral or generation algorithms), and existence for all even $n\ge 70$ follows from explicit constructions that extend tubular IPR cages by hexagon belts together with finitely many sporadic examples. Prerequisites: fullerene graphs as $3$-connected plane cubic maps with Euler's formula and the $12$-pentagon count, face-adjacency counting, a rigidity lemma reconstructing the truncated icosahedron from the equality case, a certified enumeration for $n\in\lbrace 62,64,66,68\rbrace$, and verified infinite families covering every even $n\ge 70$.

## Sources

- P. W. Fowler, D. E. Manolopoulos, An Atlas of Fullerenes, Oxford University Press (1995); Dover reprint (2006), Ch. 2. [Dover edition](https://store.doverpublications.com/products/9780486453620)
- D. J. Klein, X. Liu, Theorems for carbon cages, Journal of Mathematical Chemistry 11 (1992) 199-205. [doi:10.1007/BF01164204](https://doi.org/10.1007/BF01164204)
