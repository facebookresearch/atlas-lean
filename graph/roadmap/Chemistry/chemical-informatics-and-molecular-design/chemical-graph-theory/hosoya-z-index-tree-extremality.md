# Hosoya's $Z$-index tree extremality theorem

Among trees with $n$ vertices, the Hosoya index (the total number of matchings, the empty one included) is minimized exactly by the star, with value $n$, and maximized exactly by the path, with value the Fibonacci number $F_{n+1}$.

For a finite simple graph $G$ let $m(G,k)$ be the number of $k$-matchings (sets of $k$ pairwise disjoint edges), with $m(G,0)=1$, and let $Z(G)=\sum_{k\ge0}m(G,k)$ be the Hosoya index. Let $F_1=F_2=1$, $F_{j+1}=F_j+F_{j-1}$. For every tree $T$ on $n\ge1$ vertices,

$$n=Z(K_{1,n-1})\le Z(T)\le Z(P_n)=F_{n+1}.$$

For $n\ge4$, equality on the left holds iff $T\cong K_{1,n-1}$ and on the right iff $T\cong P_n$; for $n\le3$ the star and the path coincide (with $Z=1,2,3$).

## Context

Graduate chemical graph theory. Hosoya introduced $Z$ to characterize branching in saturated hydrocarbon isomers; for a tree, $Z$ is the sum of absolute values of coefficients of its characteristic polynomial, because the latter equals the matching polynomial. The same extremal trees occur for the energy of trees.

## Depends on

- [The matching polynomial of a graph](../../../GraphTheory/algebraic-graph-theory/interlacing-families-and-ramanujan-lifts/matching-polynomial-of-a-graph.md)

## Proof depends on

- [The matching polynomial of a graph](../../../GraphTheory/algebraic-graph-theory/interlacing-families-and-ramanujan-lifts/matching-polynomial-of-a-graph.md)

## Expansion

Lower bound: $m(T,1)=n-1$, so $Z(T)\ge n$, with equality iff $T$ has no two disjoint edges, i.e. all edges share a vertex, i.e. $T$ is a star. Upper bound: prove the stronger claim that every forest $F$ on $k\ge0$ vertices has $Z(F)\le F_{k+1}$, with equality iff $F$ is a path (or $k\le1$). Use the edge recursion $Z(G)=Z(G-e)+Z(G-u-v)$ for $e=uv$; for a leaf $v$ with neighbour $u$, $Z(F)=Z(F-v)+Z(F-u-v)\le F_k+F_{k-1}=F_{k+1}$ by induction, and an edgeless forest has $Z=1$. Equality needs $F-v$ and $F-u-v$ to be paths; removing an interior vertex of a path leaves two nonempty paths, which is strict because $Z$ is multiplicative over components and $F_{a+b+1}=F_{a+1}F_{b+1}+F_aF_b$, so $u$ is an end and $F$ is a path. Lean ingredients: $k$-matchings, the edge recursion, multiplicativity of $Z$ over disjoint unions, and the Fibonacci identity.

## Sources

- Haruo Hosoya, *Topological Index. A Newly Proposed Quantity Characterizing the Topological Nature of Structural Isomers of Saturated Hydrocarbons*, Bulletin of the Chemical Society of Japan 44(9) (1971) 2332–2339. <https://doi.org/10.1246/bcsj.44.2332>
- Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986. <https://doi.org/10.1007/978-3-642-70982-1>
