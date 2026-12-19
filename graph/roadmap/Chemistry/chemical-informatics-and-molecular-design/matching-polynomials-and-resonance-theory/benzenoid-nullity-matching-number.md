# Fajtlowicz-John-Sachs Benzenoid Nullity Theorem

For every benzenoid graph the multiplicity of $0$ as an adjacency eigenvalue equals the number of vertices left unmatched by a maximum matching, so its non-bonding Huckel orbitals are counted combinatorially.

A benzenoid graph $B$ is the plane graph formed by a cycle $Z$ of the regular hexagonal lattice together with all lattice vertices and edges lying on or inside $Z$; its bounded faces are the $h\ge 1$ lattice hexagons enclosed by $Z$. Let $n=|V(B)|$, let $A(B)$ be its adjacency matrix, let $\eta(B)=\dim\ker A(B)$ be the nullity (the multiplicity of the eigenvalue $0$), and let $\nu(B)$ be the matching number, the maximum number of edges in a matching of $B$.

Theorem. For every benzenoid graph $B$,

$$
\eta(B)=n-2\nu(B).
$$

Equivalently $\operatorname{rank}A(B)=2\nu(B)$. In particular $B$ has a perfect matching (is Kekulean) if and only if $A(B)$ is nonsingular.

## Context

In Huckel molecular orbital theory the zero eigenvalues of $A(B)$ are the non-bonding orbitals, whose number governs open-shell and radical character of benzenoid hydrocarbons. For every bipartite graph $\eta\ge n-2\nu$ holds; the theorem says benzenoids always attain equality, confirming a conjecture of the Graffiti program.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $B$ is bipartite with colour classes $V_1,V_2$, its adjacency matrix has the block form with biadjacency matrix $C$, so $\eta(B)=n-2\operatorname{rank}C$. The inequality $\operatorname{rank}C\le\nu(B)$ holds for every bipartite graph because a nonzero $r\times r$ minor of $C$ forces a perfect matching between the chosen rows and columns, giving $\eta\ge n-2\nu$. The converse needs a $\nu\times\nu$ submatrix of $C$ with nonzero determinant: one selects the vertex set of a suitable maximum matching (using the Gallai-Edmonds or Dulmage-Mendelsohn decomposition) and proves that every perfect matching of the induced subgraph contributes the same sign to the determinant, which for the hexagonal lattice follows from the Dewar-Longuet-Higgins sign rule that faces of length $2\pmod 4$ make all Kekule structures equally signed. Prerequisites: benzenoid graphs as finite subgraphs of the hexagonal lattice, the block form and rank of bipartite adjacency matrices, the minor-matching inequality, the Dewar-Longuet-Higgins sign lemma, and the structural selection lemma that controls the faces of the induced subgraph.

## Sources

- S. Fajtlowicz, P. E. John, H. Sachs, On maximum matchings and eigenvalues of benzenoid graphs, Croatica Chemica Acta 78 (2005) 195-201. [Hrcak journal portal](https://hrcak.srce.hr/)
