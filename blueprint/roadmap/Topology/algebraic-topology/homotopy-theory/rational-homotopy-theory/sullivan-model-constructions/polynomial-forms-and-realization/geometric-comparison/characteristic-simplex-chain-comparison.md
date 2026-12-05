# Characteristic simplices compare simplicial and singular chains

For every K, the characteristic simplicial map η:K→Sing|K| induces a quasi-isomorphism C_*(K;Q)→C_*(Sing|K|;Q). This is the actual map induced by the characteristic simplices, not merely existence of some homology isomorphism.

## Proof sketch

Compare the long exact sequences of the pairs K^n,K^(n−1) and their realized CW skeleta. The preceding relative-class lemma identifies the relative map on every basis, so induction and the five lemma give a homology isomorphism at each finite skeleton. Pass to all skeleta: simplicial chains have finite simplex support, and each singular simplex has compact image contained in a finite CW subcomplex, hence in a finite skeleton. The two chain complexes are the corresponding filtered unions; cycles and bounding chains occur at finite stages, so their homology commutes with this union. This proves the specified chain map is a quasi-isomorphism for arbitrary dimension and cardinality.

## Depends on

- [The simplicial-chain bifunctor with arbitrary coefficients](../../../../../../simplicial-homotopy-theory/simplicial-chain-models/simplicial-chain-complex-functor.md)
- [The CW structure of a simplicial realization](simplicial-realization-cw-structure.md)
- [The singular simplicial set of a space](../../../../../../simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/classical-space-models/singular-simplicial-set.md)

## Proof depends on

- [The characteristic simplex represents its relative cell class](characteristic-relative-cell-class.md)
- [Compact subsets of CW complexes lie in finite subcomplexes](../../../../higher-homotopy-groups/classical-homotopy-constructions/whitehead-and-hurewicz/cw-compact-subset-finite-subcomplex.md)

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.1, Theorem 2.27, pp. 128–130, for characteristic simplices of Δ-complexes; §2.2, Lemma 2.34 and Theorem 2.35, pp. 137–140, for the CW skeletal argument; Appendix A, Proposition A.1, p. 520, for compact images in finite subcomplexes.
- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §7, Theorem7.1 and semisimplicial realization example, pp296–299.
