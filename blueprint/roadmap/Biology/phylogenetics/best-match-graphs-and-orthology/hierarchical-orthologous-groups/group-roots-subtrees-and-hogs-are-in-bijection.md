# Group roots, subtrees and HOGs are in bijection

This page concerns a taxonomic range of species and the topmost speciation nodes of the gene trees that lie wholly inside it. It asks how these nodes, the gene subtrees they root, and the hierarchical orthologous groups they define correspond to one another.

Let $\mathcal F$ be a forest of rooted gene trees whose internal nodes are labelled *speciation* or *duplication* by reconciliation with the species tree (the genes below the two children of a speciation node lie in species on the two sides of a split of the species tree), whose leaves are distinct present-day genes, each gene lying in exactly one tree. Let $R$ be a taxonomic range, a monophyletic set of species in the species tree, and $\Gamma_R$ the present-day genes of species in $R$. Let $N_R$ be the set of topmost in-range speciation nodes: the speciation nodes $s$ all of whose descendant leaves are genes of species in $R$ and that have no proper ancestor with this property. The source describes $N_R$ as the minimal set of speciation nodes whose leaves "collectively include most genes in" $\Gamma_R$ without including genes of species outside $R$; in the absence of gene loss these are the ancestral genes in the last common ancestor of $R$. For a node $s$ of $\mathcal F$, its leaf set $\mathcal L(s)$ is the set of present-day genes in the subtree of $\mathcal F$ rooted at $s$. For $s \in N_R$, the leaf set $\mathcal L(s)$ is a **hierarchical orthologous group** (HOG) for $R$.

The maps in question send each node $s \in N_R$ to the subtree of $\mathcal F$ rooted at $s$, each node $s \in N_R$ to the HOG $\mathcal L(s)$, and each subtree rooted at a node of $N_R$ to its leaf set.

**Proposition.** The maps between $N_R$, the subtrees rooted at $N_R$, and the HOGs for $R$ are bijections.

## Sources

- A. M. Altenhoff, M. Gil, G. H. Gonnet, C. Dessimoz, "Inferring hierarchical orthologous groups from orthologous gene pairs", PLoS ONE 8(1) (2013) e53786, Methods, Proposition 2, <https://doi.org/10.1371/journal.pone.0053786>, PMCID PMC3544860.
