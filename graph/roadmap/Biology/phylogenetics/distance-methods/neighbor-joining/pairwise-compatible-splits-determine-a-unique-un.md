# Pairwise compatible splits determine a unique unrooted X-tree

Let $X$ be a finite set with $|X|\ge2$. A split of $X$ is an unordered pair $\{A,X\setminus A\}$ with $A$ and $X\setminus A$ nonempty; it is trivial if one side is a singleton. Two splits $A\mid A^c$ and $B\mid B^c$ are [compatible](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/compatible.md) if at least one of $A\cap B$, $A\cap B^c$, $A^c\cap B$, $A^c\cap B^c$ is empty. An $X$-tree is a finite tree $T$ with a map $\iota:X\to V(T)$ whose image contains every vertex of degree at most $2$; each edge induces the split of $X$ into the taxa of the two components left by deleting it, and $\Sigma(T)$ denotes the set of these splits.

Let $\mathcal S$ be a set of nontrivial splits of $X$ that are pairwise compatible, and let $\mathcal S^+$ be $\mathcal S$ together with all trivial splits. Then there is an $X$-tree $T$ with $\Sigma(T)=\mathcal S^+$, and it is unique up to isomorphism: if $T'$ is another $X$-tree with $\Sigma(T')=\mathcal S^+$, there is a tree isomorphism $\phi:T\to T'$ with $\phi\circ\iota=\iota'$. Conversely, the splits of any $X$-tree are pairwise compatible. Two splits that are not compatible are never both splits of one $X$-tree.

## Depends on

- [Unordered splits of $X$, including splits with a singleton side](../../inference-and-comparison/tree-space-and-likelihood-supertrees/tree-space/is-split.md)
- [Finite systems of unordered splits](../../phylogenetic-diversity/is-split-system.md)
- [Compatible splits](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/compatible.md)
- [Taxa on one side of a tree edge](side.md)

## Proof depends on

- [Splits-equivalence theorem](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/splits-equivalence.md)
- [Splits of two tree edges are compatible](side-compat.md)
- [Complementary sets of taxa on opposite sides of a tree edge](side-swap.md)
- [Invariance of compatibility under complementation of the first side](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/compatible-compl-left.md)
- [Invariance of compatibility under complementation of the second side](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/compatible-compl-right.md)
- [Nesting or disjointness of compatible sides omitting a common taxon](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/compatible-iff-nested-or-disjoint.md)
- [Hierarchies on a finite set](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/is-hierarchy.md)
- [Completion of a nested-or-disjoint family to a hierarchy](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/is-hierarchy-completion.md)

## Expansion

A proof page must establish:

- exact realization of the trivial splits by the star tree for $|X|\ge3$ and by a single edge for $|X|=2$;
- the one-vertex refinement lemma: if an $X$-tree $T$ displays all trivial splits and a nontrivial split $\sigma\notin\Sigma(T)$ is compatible with every split in $\Sigma(T)$, there is an $X$-tree $T'$ with $\Sigma(T')=\Sigma(T)\cup\{\sigma\}$ that differs from $T$ only by the refinement of one vertex into two joined by a new edge;
- recovery of the vertices, edges and labels of an $X$-tree with split set $\mathcal S^+$, up to label-preserving isomorphism, from the hierarchy of sides of $\mathcal S^+$ omitting a fixed taxon.

The five-leaf checks are a one-vertex refinement and the rejection of the incompatible pair $\{1,2\}\mid\{3,4,5\}$ and $\{1,3\}\mid\{2,4,5\}$.

The [splits-equivalence theorem](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/splits-equivalence.md) states the existence of an unrooted binary tree whose splits contain $\mathcal S$; the result here is the exact, unique realization by a not necessarily binary $X$-tree.

## Sources

- C. Semple and M. Steel, *Phylogenetics*, Oxford University Press (2003) (splits-equivalence theorem).
- P. Buneman, *The recovery of trees from measures of dissimilarity*, in Mathematics in the Archaeological and Historical Sciences, Edinburgh University Press (1971), 387–395 (tree recovery; background).
