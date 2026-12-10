# Vertex-regular leaf-colored BMT-derived graphs

This page concerns Brownian motion tree models whose tree shares colors only among its leaves and has no zeroed nodes. It asks when the colored graph derived from such a tree is vertex-regular, in terms of the shape of the tree.

**Setting.** Let $T$ be a rooted phylogenetic tree with root leaf $0$, non-root leaves $1, \dots, n$ and internal nodes $\mathrm{Int}(T)$, its edges directed away from the root. The *parent* of a node $i$ is the internal node $j$ with a directed edge from $j$ to $i$, and $\mathrm{lca}(i,j)$ is the least common ancestor of leaves $i,j$ (with $\mathrm{lca}(i,i)=i$). Color the nodes by $\lambda_{\mathcal{T}}$ (leaves and internal nodes never share a color) and choose a set $Z(\mathcal{T}) \subseteq \mathrm{Int}(T)$ of zeroed nodes, giving the colored tree $\mathcal T$. The associated linear space of symmetric matrices is

$$L_{\mathcal{T}} = \{M \in \mathrm{Sym}_n(\mathbb{R}) : M_{ij} = 0 \text{ if } \mathrm{lca}(i,j) \in Z(\mathcal{T}),\ M_{ij} = t_{\lambda_{\mathcal{T}}(\mathrm{lca}(i,j))} \text{ otherwise}\},$$

with one parameter $t_\lambda$ per color $\lambda$. Reading $L_{\mathcal{T}}$ as concentration matrices gives a colored Gaussian graphical model on the *BMT-derived graph* $\mathcal{G}$. This is the colored graph on vertices $1, \dots, n$ in which vertices $i,j$ share a color if and only if leaves $i,j$ do. In it, $\{i,j\}$ is an edge if and only if $\mathrm{lca}(i,j) \notin Z(\mathcal T)$, so $\mathcal G$ is complete when $Z(\mathcal T)=\emptyset$. Edges $\{i,j\}$ and $\{k,\ell\}$ share a color if and only if $\mathrm{lca}(i,j)=\mathrm{lca}(k,\ell)$. A colored graph is *vertex-regular* if vertices of the same color are adjacent to edges of the same colors, counting multiplicity.

**Proposition.** If only leaves are colored ($Z(\mathcal{T}) = \emptyset$ and distinct internal colors), the complete BMT-derived graph is *vertex-regular* (equal vertex colors force equal colors on the corresponding edges) if and only if leaves of the same color have the same parent.

## Sources

- Emma Cardwell, Aida Maraj and Alvaro Ribot, "Toric multivariate Gaussian models from symmetries in a tree", Advances in Applied Mathematics 174 (2026), 103024, <https://doi.org/10.1016/j.aam.2025.103024>; numbering as in arXiv:2412.00895: Proposition 13 (Section 4.1).
