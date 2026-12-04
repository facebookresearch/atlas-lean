# A Sullivan homotopy gives a polynomial path

For a positive relative ordered free source $M/B$, every Sullivan homotopy relative to the base yields a polynomial homotopy relative to the same base map.

## Proof sketch

Apply the constant-diagonal path construction to $C=C_B(M)$. Its endpoint map $P_q\to C\times_M C$ is a surjective quasi-isomorphism. The map $(i_0,i_1):M\to C\times_M C$ and the constant base lift admit an exact relative free lift $M\to P_q$. This is a polynomial path in $C$ from $i_0$ to $i_1$. Postcompose it with the given homotopy $H:C\to A$, tensor the receiving map with the interval identity, and obtain a polynomial path from $Hi_0$ to $Hi_1$. The base was constant throughout.

## Depends on

- [Sullivan homotopy relative to the base](../homotopy-and-lifting/source-cochain-algebra-homotopy.md)
- [Polynomial paths in a cochain algebra](polynomial-path-cochain-algebra.md)

## Proof depends on

- [The acyclic kernel of constant-diagonal paths](cylinder-path-pullback-kernel.md)
- [Exact lifting across a surjective quasi-isomorphism](../homotopy-and-lifting/relative-free-lift-surjective-quasi-isomorphism.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §3 p283, polynomial paths; Proposition 3.2/Definition 3.1 pp283–284 and lifting Proposition 3.5 pp284–285; explicit contraction/lift comparison.
