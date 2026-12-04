# Homotopy classes across a surjective quasi-isomorphism

For a positive relative ordered free source $M/B$ and a degreewise surjective quasi-isomorphism $p:E\to A$, postcomposition gives a bijection on Sullivan homotopy classes of maps with fixed compatible base maps.

## Proof sketch

Exact relative lifting gives surjectivity. For injectivity, let $f_0,f_1:M\to E$ have a homotopy between their composites in $A$. The combined endpoint map to $E$ is defined on the two source copies amalgamated over $B$. Relative to those two copies, the cylinder is an ordered free extension by the suspension generators, all of nonnegative degree. Apply exact relative lifting to its map into $A$, retaining that endpoint map. The lifted cylinder homotopy connects $f_0$ and $f_1$. The established homotopy laws make this a bijection of classes.

## Depends on

- [Sullivan homotopy relative to the base](source-cochain-algebra-homotopy.md)
- [Quasi-isomorphisms of homological complexes](../../../../../../CategoryTheory/homological-algebra/unbounded-injective-complexes/quasi-isomorphism-of-complexes.md)

## Proof depends on

- [Exact lifting across a surjective quasi-isomorphism](relative-free-lift-surjective-quasi-isomorphism.md)
- [An algebraic cylinder for a positive free extension](../cylinders-and-contractible-pairs/sullivan-algebraic-cylinder.md)
- [Composing two Sullivan homotopies](sullivan-homotopy-transitivity.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Corollary 3.6 and its lifting proof p285, with the surjective-map case made explicit.
