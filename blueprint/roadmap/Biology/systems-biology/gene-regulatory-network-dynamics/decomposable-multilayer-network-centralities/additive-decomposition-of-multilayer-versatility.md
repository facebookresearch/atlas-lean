# Additive decomposition of multilayer versatility

In a multilayer network with $L \ge 1$ layers of $n \ge 1$ nodes each ($N = nL$), let the supra-adjacency matrix split as $M = A + C$, where $A$ is block diagonal (within-layer edges), $C$ has zero diagonal blocks (between-layer edges), and $A, C \ge 0$ entrywise. Fix $0 \le p < 1$ with $\rho(pM) < 1$. Let $\mathbf{1}$ be the all-ones vector, $\mathbf{1}^{[i]}$ its restriction to layer $i$, $\mathbf{1}_{Q}$ the indicator of a set $Q$ of nodes of layer $i$, and $A^{[i]}$ the matrix $A$ with all column blocks except block $i$ set to zero. Let the versatility $x$, local centrality $l$, per-layer local centralities $l_i$, global centrality $g$, layer-specific centralities $g_i$, and, for sets $Q_k$ of nodes of layer $i$, the local-set and query-set vectors $l_i^{(k)}$, $g_i^{(k)}$ satisfy

$$x = pMx + \tfrac{1-p}{N}\mathbf{1}, \qquad l = pAl + \tfrac{1-p}{n}\mathbf{1}, \qquad l_i = pA^{[i]} l_i + \tfrac{1-p}{n}\mathbf{1}^{[i]},$$

$$g = p\big[(A + C)g + Cl\big] + \tfrac{1-p}{N}\mathbf{1}, \qquad g_i = p\big[(A + C)g_i + Cl_i\big] + \tfrac{1-p}{N}\mathbf{1}^{[i]},$$

$$l_i^{(k)} = pA^{[i]} l_i^{(k)} + \tfrac{1-p}{n}\mathbf{1}_{Q_k}, \qquad g_i^{(k)} = p\big[(A + C)g_i^{(k)} + Cl_i^{(k)}\big] + \tfrac{1-p}{N}\mathbf{1}_{Q_k}.$$

**Theorem (decomposability).**

1. Versatility splits into local and global centrality: $l + g = (L + 1)\, x$.
2. Global centrality splits over target layers: $\sum_{i=1}^{L} g_i = g$, and similarly $\sum_{i=1}^{L} l_i = l$.
3. If the sets $Q_1, \dots, Q_K$ partition the nodes of layer $i$, then $\sum_{k=1}^{K} l_i^{(k)} = l_i$ and $\sum_{k=1}^{K} g_i^{(k)} = g_i$.

## Expansion

Each identity follows from linearity and uniqueness of the fixed points. For (1), add the equations for $l$ and $g$: $l + g = p\big[Al + Cl + (A + C)g\big] + (1-p)\big(\tfrac1n + \tfrac1N\big)\mathbf{1} = pM(l + g) + \tfrac{(L+1)(1-p)}{N}\mathbf{1}$, using $1/n = L/N$; the unique solution is $(L+1)(I - pM)^{-1}\tfrac{1-p}{N}\mathbf{1} = (L+1)x$. For (2), summing the layer-specific equations over $i$ uses $\sum_i \mathbf{1}^{[i]} = \mathbf{1}$ and $\sum_i l_i = l$ (because $A$ is block diagonal), so the sum solves the equation for $g$. For (3), summing over a partition uses $\sum_k \mathbf{1}_{Q_k} = \mathbf{1}^{[i]}$, first for the local-set vectors and then for the query-set vectors. Because centralities are used only as rankings, the factor $L + 1$ in (1) is immaterial: the global centrality of a gene is exactly its versatility minus its purely within-tissue part, and it further splits into contributions toward each tissue and each query set.

Statement prerequisites:

- [Local and global PageRank centralities of multilayer networks](local-and-global-pagerank-centralities-of-multilayer-networks.md)

## Remarks

The source's claims beyond the statement above, quoted from Kumar et al. (2023):

- Methods, "Decomposability of MultiCens centrality measures", Theorem 2 (Decomposability of MultiCens): "In a multilayer network, versatility can be decomposed into local and global centrality, and global centrality into layer-specific centrality of all layers. Furthermore, layer-specific centrality of any layer can be decomposed into the query-set centrality of sets that collectively partition the nodes in the layer."

- Methods, proof of Lemma 5: "Since $l$, $g$, and $x$ are centrality vectors, they are scale-agnostic, so the constant factor $(L + 1)$ on the right side of the equation can be ignored."

- Methods, "Multilayer network representation": "In this work, we assume our multilayer network to be undirected; thus $M$, $A$, $C$, and $A[i,i]$ for each $i$ are symmetric matrices."

- Methods, proof of Lemma 1: "We know that $(A + C)$ is a row stochastic matrix and the product $(p(A + C))$ can have maximum eigenvalue, $|\lambda'| < 1$."

## Sources

- T. Kumar, R. Sethuraman, S. Mitra, B. Ravindran, M. Narayanan, "MultiCens: Multilayer network centrality measures to uncover molecular mediators of tissue-tissue communication", PLoS Computational Biology (2023), Methods: Eqs. 1-10 (supra-adjacency decomposition, versatility, local, global, layer-specific, local-set and query-set centralities), Lemmas 1-4 and Theorem 1 (convergence), Lemmas 5-8 and Theorem 2 (decomposability, Eqs. 11-14). <https://doi.org/10.1371/journal.pcbi.1011022> (PMC10159362)
