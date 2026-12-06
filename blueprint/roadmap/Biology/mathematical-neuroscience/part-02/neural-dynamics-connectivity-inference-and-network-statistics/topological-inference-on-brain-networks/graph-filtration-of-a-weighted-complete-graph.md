# Graph filtration of a weighted complete graph

Let $V$ be a finite set of $p\ge1$ nodes, and let $w$ assign to each unordered pair $\{i,j\}$ of distinct nodes a weight $w_{ij}>0$; write $\mathcal X=(V,w)$. For $\epsilon\ge0$ the **binary network** $\mathcal X_\epsilon$ is the graph with node set $V$ that has an edge $\{i,j\}$ exactly when $w_{ij}>\epsilon$. Since all weights are positive, $\mathcal X_0$ is the complete graph on $V$, and $\mathcal X_\epsilon\supseteq\mathcal X_{\epsilon'}$ whenever $0\le\epsilon\le\epsilon'$.

If the $q=p(p-1)/2$ weights are pairwise distinct, sort them as $w_{(1)}<\dots<w_{(q)}$ and put $w_{(0)}=0$. The **graph filtration** of $\mathcal X$ is the nested sequence

$$
\mathcal X_{w_{(0)}}\supseteq\mathcal X_{w_{(1)}}\supseteq\cdots\supseteq\mathcal X_{w_{(q)}} ,
$$

in which $\mathcal X_{w_{(k)}}$ is $\mathcal X_{w_{(k-1)}}$ with the edge of weight $w_{(k)}$ removed, and $\mathcal X_{w_{(q)}}$ has no edges.

Regard a graph $G$ as a simplicial complex of dimension at most one, with vertices and edges only. Use the [Betti numbers over the two-element field](../../../../../Topology/algebraic-topology/topological-data-analysis/persistent-homology-of-simplicial-filtrations/betti.md). Its Betti number $\beta_0(G)$ is the number of connected components, and $\beta_1(G)$ is its first Betti number, the number of independent cycles. The **Betti curves** of $\mathcal X$ are the functions $\epsilon\mapsto\beta_0(\mathcal X_\epsilon)$ and $\epsilon\mapsto\beta_1(\mathcal X_\epsilon)$ on $[0,\infty)$.

## Depends on

- [Betti number over the two-element field](../../../../../Topology/algebraic-topology/topological-data-analysis/persistent-homology-of-simplicial-filtrations/betti.md)

## Proof depends on

None.

## Sources

- M. K. Chung, H. Lee, A. DiChristofano, H. Ombao and V. Solo, “Exact topological inference of the resting-state brain networks in twins”, *Network Neuroscience* 3(3) (2019), 674–694, <https://doi.org/10.1162/netn_a_00091> (PMC6663192): section “Graph filtration”, Definition 1, the remark that a binary network is a simplicial complex of nodes and edges, and Eq. (2) with the assumption of distinct edge weights stated after it; section “Betti numbers”, first paragraph.
