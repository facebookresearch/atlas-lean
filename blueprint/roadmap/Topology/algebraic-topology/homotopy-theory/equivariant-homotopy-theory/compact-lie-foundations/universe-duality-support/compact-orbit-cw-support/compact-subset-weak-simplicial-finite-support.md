# Compact subsets of a weak simplicial realization have finite support

Let |K| be the geometric realization of an abstract simplicial complex with the weak topology coherent with its closed simplices. Every compact C⊂|K| is contained in a finite subcomplex. In particular, if |K| is compact then K has only finitely many simplices. Here compactness means the finite-subcover property for open covers of the subset.

## Proof sketch

If C meets infinitely many distinct open simplices, choose one point in each. The set E of those points, and every subset of E, meets each closed simplex in finitely many points because a simplex has finitely many faces. The weak topology makes every subset of E closed in |K|. Thus E is a closed discrete subspace of compact C and is itself compact, which is impossible for an infinite discrete space. Hence C meets finitely many open simplices; their finite face closures form a finite subcomplex containing C. The source uses exactly this finite-support fact on π(C) in Lemma5.2; the explicit weak-topology proof is supplied here.

## Depends on

- [topological space](../../../../../../topological-spaces/topological-space.md)
- [The weak geometric realization of a simplicial complex](../source-model-interfaces/weak-simplicial-geometric-realization.md)

## Proof depends on

- [closed subset compact](../../../../../../compactness/closed-subset-compact.md)

## Sources

- S. Illman, The Equivariant Triangulation Theorem for Actions of Compact Lie Groups, Mathematische Annalen262 (1983),487–501 — [checked source](https://gdz.sub.uni-goettingen.de/mets/PPN235181684_0262.xml), Lemma5.2 proof p.497, compact orbit-image finite-simplex step; Definition5.1 pp.496–497, weak topology convention.

## Expansion

- Geometric weak simplicial realization and finite equivariant triangulation data: Represent the actual geometric weak realization of an abstract simplicial complex, or a precisely typed equivalent closed-simplex presentation; Supply the finite orbit triangulation and chart data required by I05; Keep the source proofs of compact finite support and orbit-disk characteristic maps; do not replace the geometric topology by the bare combinatorial complex or a simplicial-set carrier.
