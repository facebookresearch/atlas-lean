# Benzenoid Vertex and Edge Count Identities

For a benzenoid with $h$ hexagons and $n_i$ internal vertices, the numbers of vertices, edges and degree-$2$ (hydrogen-bearing) vertices are $4h+2-n_i$, $5h+1-n_i$ and $2h+4-n_i$.

A benzenoid graph $B$ is the plane graph formed by a cycle $Z$ of the regular hexagonal lattice together with all lattice vertices and edges lying on or inside $Z$; its bounded faces are the $h\ge 1$ lattice hexagons enclosed by $Z$, and $Z$ is its perimeter. Every vertex of $B$ has degree $2$ or $3$. Let $n$ and $m$ be the numbers of vertices and edges of $B$, let $n_i$ be the number of internal vertices (vertices not on $Z$), and let $s$ and $t$ be the numbers of vertices of degree $2$ and $3$.

Theorem. For every benzenoid graph $B$,

$$
n=4h+2-n_i,\qquad m=5h+1-n_i,\qquad s=2h+4-n_i,\qquad t=2h-2.
$$

Consequently the perimeter has length $n-n_i=4h+2-2n_i$, and the corresponding benzenoid hydrocarbon has molecular formula $\mathrm{C}_n\mathrm{H}_s$ with $n=4h+2-n_i$ and $s=2h+4-n_i$.

## Context

These identities show that the molecular formula of a benzenoid hydrocarbon is determined by its numbers of rings and internal carbons, which is the basis of Dias' formula periodic table of polycyclic aromatic hydrocarbons. They are used constantly to translate between structural and formula-level descriptions.

## Depends on

None.

## Proof depends on

None.

## Expansion

Let $b$ be the number of degree-$3$ vertices on $Z$, so $n=s+b+n_i$ and $t=b+n_i$. Euler's formula with $h+1$ faces gives $m=n+h-1$, and the handshake identity gives $2m=2s+3(b+n_i)$; combining them yields $b+n_i=2h-2$. In a $2$-connected plane graph the corners at a vertex lie in distinct faces, so a degree-$2$ vertex lies on exactly one hexagon, a degree-$3$ perimeter vertex on two and an internal vertex on three, and counting vertex-hexagon incidences gives $6h=s+2b+3n_i$, hence $s=2h+4-n_i$, $n=4h+2-n_i$ and $m=5h+1-n_i$. Prerequisites: benzenoid graphs as finite $2$-connected plane subgraphs of the hexagonal lattice, the facts that degree-$2$ vertices lie on the perimeter and internal vertices lie on three hexagons, Euler's formula for connected plane graphs, the handshake lemma, and incidence double counting.

## Sources

- I. Gutman, S. J. Cyvin, Introduction to the Theory of Benzenoid Hydrocarbons, Springer (1989), Ch. 2. [doi:10.1007/978-3-642-87143-6](https://doi.org/10.1007/978-3-642-87143-6)
- J. R. Dias, A periodic table for polycyclic aromatic hydrocarbons, Accounts of Chemical Research 18 (1985) 241-248. [doi:10.1021/ar00116a003](https://doi.org/10.1021/ar00116a003)
