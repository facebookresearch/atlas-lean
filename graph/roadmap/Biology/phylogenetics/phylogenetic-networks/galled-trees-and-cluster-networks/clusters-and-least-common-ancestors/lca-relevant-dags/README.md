# LCA-relevant DAGs

Inferred phylogenetic networks often contain vertices that are not the least common ancestor of any set of taxa and so have no direct support in the data. A DAG is lca-relevant (resp. LCA-relevant) when every vertex is the unique (resp. a minimal) common ancestor of some taxon set. These DAGs are characterized through clusters, and the vertex-deletion operator $\ominus$ removes all unsupported vertices while preserving leaves, ancestry and least common ancestors; recognizing $k$-lca vertices for prescribed $k$ is NP-complete.

- [Minimal common ancestor](is-lca.md)
- [Unique minimal common ancestor](is-unique-lca.md)
- [Characterization of lca-relevant DAGs by clusters](characterization-of-lca-relevant-dags-by-clusters.md)
- [Pruning non-lca vertices](pruning-non-lca-vertices-and-complexity-of-k-lca-recognition.md)
- [Canonical pruning of a DAG under (PCC) or (CL)](canonical-pruning-of-a-dag-under-pcc-or-cl.md)
- [Testing lca-relevance in polynomial time](testing-lca-relevance-in-polynomial-time.md)
- [Recognizing k-lca vertices is NP-complete](recognizing-k-lca-vertices-is-np-complete.md)
- [Recognizing DAGs that are lca-relevant for given sizes is NP-complete](recognizing-lca-relevance-for-given-sizes-is-np-complete.md)

## Sources

- Anna Lindeberg and Marc Hellmuth, "Simplifying and Characterizing DAGs and Phylogenetic Networks via Least Common Ancestor Constraints", Bulletin of Mathematical Biology 87 (2025), 44, <https://doi.org/10.1007/s11538-025-01419-z>; numbering as in arXiv:2411.00708: Definition 5.2, Proposition 3.11, Corollary 3.12, Theorems 5.5 and 5.8, Corollary 6.3, Theorems 7.4, 7.5 and 7.12. These places together are the source of the pages on pruning, on testing lca-relevance and on the two recognition problems.
