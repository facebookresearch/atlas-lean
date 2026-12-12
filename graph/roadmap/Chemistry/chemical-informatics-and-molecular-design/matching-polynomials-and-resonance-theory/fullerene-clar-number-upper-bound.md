# Zhang-Ye Upper Bound on the Clar Number of Fullerenes

Every fullerene graph on $n$ vertices has Clar number at most $\lfloor (n-12)/6\rfloor$, and infinitely many fullerenes attain this bound.

A fullerene graph is a finite $3$-connected $3$-regular plane graph all of whose faces are pentagons or hexagons; it has $n\ge 20$ vertices, $n$ even. A resonant set of a fullerene graph $F$ is a set $\mathcal{S}$ of pairwise vertex-disjoint hexagonal faces such that the graph $F-\bigcup_{H\in\mathcal{S}}V(H)$ has a perfect matching (the graph with no vertices counts as having one). The Clar number $\operatorname{Cl}(F)$ is the maximum size of a resonant set.

Theorem. For every fullerene graph $F$ with $n$ vertices,

$$
\operatorname{Cl}(F)\le\Bigl\lfloor\frac{n-12}{6}\Bigr\rfloor.
$$

Moreover there are infinitely many fullerene graphs for which equality holds; for example the truncated icosahedron ($n=60$) has Clar number $8$.

## Context

The Clar number counts the maximum number of aromatic sextets in a resonance structure and is a standard predictor of stability among fullerene isomers. The bound shows that the twelve pentagons always cost at least twelve carbon atoms outside any Clar structure.

## Depends on

None.

## Proof depends on

None.

## Expansion

Given a resonant set $\mathcal{S}$ of size $k$, the remaining graph has $n-6k$ vertices, so the bound is equivalent to showing that at least $12$ vertices remain uncovered by the hexagons of $\mathcal{S}$. Each pentagonal face keeps at least one uncovered vertex, since any face containing a vertex of a pentagon shares an edge with it and two vertex-disjoint such hexagons cover at most four of its five vertices; a refined charging argument, using the perfect matching of the remainder and the fact that two pentagons sharing an uncovered vertex force further uncovered vertices, raises the total to at least $12$. Integrality then gives $k\le\lfloor (n-12)/6\rfloor$, and explicit infinite families (including leapfrog-type fullerenes) attain equality. Prerequisites: fullerene graphs as plane cubic maps with $12$ pentagons, face intersection properties in $3$-connected plane graphs, the charging lemma for uncovered vertices, and constructions of extremal families with certified Clar structures.

## Sources

- H. Zhang, D. Ye, An upper bound for the Clar number of fullerene graphs, Journal of Mathematical Chemistry 41 (2007) 123-133. [doi:10.1007/s10910-006-9061-5](https://doi.org/10.1007/s10910-006-9061-5)
