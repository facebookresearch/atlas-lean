# Recognizing k-lca vertices is NP-complete

**Setting.** $G=(V,E)$ is a DAG with leaf set $X$; clusters, the ancestor order, $\mathrm{LCA}_G(A)$ and $\mathrm{lca}_G(A)$ are as in the [characterization of lca-relevant DAGs](characterization-of-lca-relevant-dags-by-clusters.md). The $k$-lca and the $k$-LCA vertices of $G$, for a size $k$, are defined on the page [Pruning non-lca vertices](pruning-non-lca-vertices-and-complexity-of-k-lca-recognition.md).

**Statement.** *(Hardness with a size restriction.)* Given a DAG $G$, a vertex $v$ and an integer $1<k\le |X|$, deciding whether $v$ is a $k$-lca vertex, and likewise whether it is a $k$-LCA vertex, is NP-complete, even when $G$ is a [regular network](../clustering-systems-of-level-1-networks/unique-regular-and-cluster-networks-of-a-clustering-system.md).

The number $k$ is a part of the input.

## Depends on

- [Characterization of lca-relevant DAGs by clusters](characterization-of-lca-relevant-dags-by-clusters.md)
- [Pruning non-lca vertices](pruning-non-lca-vertices-and-complexity-of-k-lca-recognition.md), for $k$-lca and $k$-LCA vertices
- [Unique regular and cluster networks of a clustering system](../clustering-systems-of-level-1-networks/unique-regular-and-cluster-networks-of-a-clustering-system.md), for the definition of a regular network

## Proof depends on

- [VERTEX-COVER (exact size $k$) is NP-complete](../../../../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/vertex-cover-dec-np-complete.md), for the reduction from Vertex Cover

## Expansion

Hardness is a reduction from Vertex Cover: a gadget network encodes the graph so that a fixed vertex is the lca of some $k$-subset of leaves exactly when a small vertex cover exists.

## Sources

- Anna Lindeberg and Marc Hellmuth, ["Simplifying and Characterizing DAGs and Phylogenetic Networks via Least Common Ancestor Constraints"](README.md#sources).
