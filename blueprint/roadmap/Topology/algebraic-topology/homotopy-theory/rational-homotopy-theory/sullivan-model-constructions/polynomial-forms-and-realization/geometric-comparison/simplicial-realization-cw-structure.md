# The CW structure of a simplicial realization

For every simplicial set K, |K| has a specified CW structure with one open n-cell for each nondegenerate n-simplex. Its n-skeleton is |K^n|, and the characteristic map is the corresponding standard-simplex map.

## Proof sketch

Write realization as the quotient of the disjoint union of K_n×Δ[n]. Unique nondegenerate decomposition identifies each open simplex with exactly one nondegenerate interior. Its boundary maps into the preceding skeleton. Degenerate simplex maps factor through their nondegenerate simplex, so the quotient topology is the weak topology from these characteristic maps. Finite face sets and the skeletal attaching construction give the CW presentation. This argument constructs the CW structure; it does not invoke cellular approximation.

## Depends on

- [The unique nondegenerate decomposition of a simplex](../../../../../../simplicial-homotopy-theory/simplicial-chain-models/nondegenerate-simplex-decomposition.md)
- [Geometric realization of a simplicial set](../../../../../../simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/classical-space-models/geometric-realization.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §7, semisimplicial example, p298: cells are nondegenerate simplices, literally on Milnor realization.
- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Chapter0 cell-complex construction; AppendixA skeletal quotient and weak topology, pp519–520.
