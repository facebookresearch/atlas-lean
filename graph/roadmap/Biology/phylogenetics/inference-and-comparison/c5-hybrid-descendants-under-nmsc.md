# Quartet concordance factors identify hybrid descendants in an extended large-cycle bloblet

Let $N$ be a binary semidirected network on a finite labelled taxon set $X$ that is a $2$-blob extension of a bloblet with internal blob $B$ in $\mathcal C_5$ incident to at least three bridges. Identify $B$ with the corresponding internal blob of $N$. Use a binary rooted partner of $N$: its root has outdegree two, every other internal tree vertex has outdegree two, and every hybrid has indegree two and outdegree one. Give the tree edges positive lengths and the hybrid edges nonnegative lengths in coalescent units. At each hybrid, the incoming edges have positive inheritance probabilities summing to one. Sample one gene lineage per taxon under the network multispecies coalescent with independent inheritance: backwards in time, pairs of lineages in the same population coalesce at rate one in coalescent units, and lineages at a hybrid independently choose their parental edge according to its inheritance probability. Above the root, remaining lineages coalesce in a common ancestral population.

For each four-element subset of $X$, observe the three probabilities of its resolved unrooted gene-tree splits, obtained by restricting the random gene tree to those four labels and forgetting lengths and root location. These probabilities are the quartet concordance factors. For each fixed binary topology in this class, outside an exceptional set of Lebesgue measure zero in the edge lengths and the independent inheritance-probability coordinates, these factors determine the set of taxa descended from at least one hybrid in $B$. In particular, if two generic parameterized networks in the class on the same labelled taxa have identical quartet concordance factors, their sets of hybrid-descendant taxa in the internal blob are equal.

## Depends on

- [The large-cycle class of galled tree-child networks](large-cycle-galled-tree-child-class.md)

## Proof depends on

- [A five-taxon tree-of-blobs test for hybrid descendants](c5-bloblet-hybrid-taxon-criterion.md)
- [Identifiability of the tree of blobs under the network multispecies coalescent](../../coalescent-theory/multispecies-coalescent/tree-of-blobs-identifiability/identifiability-of-the-tree-of-blobs-under-nmsc.md)

## Sources

- E. S. Allman, C. Ané, H. Baños and J. A. Rhodes, "Beyond level-1: identifiability of a class of galled tree-child networks", Bulletin of Mathematical Biology (2025), doi:10.1007/s11538-025-01545-8, arXiv:2504.21116v1, Proposition 5.5, p. 19, independent-inheritance case; Definition 8 and Sections 5.2–5.3.1, pp. 15–17.
