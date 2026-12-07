# Orthology components have diameter at most two

This page concerns the orthology graph restricted to a taxonomic range when the pairwise orthologs are known without error. It asks how many edges can separate two genes in the same connected component. This bound motivates a stopping rule for splitting noisy orthology graphs.

Let $\mathcal F$ be a forest of rooted gene trees whose internal nodes are labelled *speciation* or *duplication* by reconciliation with the species tree (the genes below the two children of a speciation node lie in species on the two sides of a split of the species tree), whose leaves are distinct present-day genes, each gene lying in exactly one tree. Two genes are **orthologous** (in Fitch's sense) if their last common ancestral gene is a speciation node. Let $R$ be a taxonomic range, a monophyletic set of species in the species tree, and $\Gamma_R$ the present-day genes of species in $R$. Let $N_R$ be the set of topmost in-range speciation nodes: the speciation nodes $s$ all of whose descendant leaves are genes of species in $R$ and that have no proper ancestor with this property. For a node $s$ of $\mathcal F$, its leaf set $\mathcal L(s)$ is the set of present-day genes in the subtree of $\mathcal F$ rooted at $s$. For $s \in N_R$, the leaf set $\mathcal L(s)$ is a **hierarchical orthologous group** (HOG) for $R$.

The **orthology graph** has present-day genes as vertices and an edge for every orthologous pair. $O_R$ is its subgraph induced by $\Gamma_R$ with singletons removed. A connected component of $O_R$ is a maximal subgraph in which every two vertices are joined by a path. Its diameter is the largest number of edges on a shortest path between two of its vertices. Error-free orthology data means that the pairwise orthologs are identified correctly and exhaustively, so the edges of the graph are exactly the orthologous pairs.

**Lemma.** On error-free orthology data, every connected component of $O_R$ has diameter at most $2$.

## Expansion

The root of each HOG's subtree is a speciation node, so the genes below its two children are pairwise orthologous: they form a complete bipartite subgraph of $O_R$, which is connected and has diameter at most $2$. On noisy pairwise orthology predictions, components whose fraction of vertex pairs reachable in two steps is low are split by minimum cut, using the diameter-two property as the stopping criterion.

## Sources

- A. M. Altenhoff, M. Gil, G. H. Gonnet, C. Dessimoz, "Inferring hierarchical orthologous groups from orthologous gene pairs", PLoS ONE 8(1) (2013) e53786, Methods, Lemma 2, <https://doi.org/10.1371/journal.pone.0053786>, PMCID PMC3544860.
