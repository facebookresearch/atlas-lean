# Graph filtration of a weighted complete graph

Let $V$ be a finite set of $p\ge1$ nodes, and let $w$ assign to each unordered pair $\{i,j\}$ of distinct nodes a weight $w_{ij}>0$; write $\mathcal X=(V,w)$. For $\epsilon\ge0$ the **binary network** $\mathcal X_\epsilon$ is the graph with node set $V$ that has an edge $\{i,j\}$ exactly when $w_{ij}>\epsilon$. Since all weights are positive, $\mathcal X_0$ is the complete graph on $V$, and $\mathcal X_\epsilon\supseteq\mathcal X_{\epsilon'}$ whenever $0\le\epsilon\le\epsilon'$.

If the $q=p(p-1)/2$ weights are pairwise distinct, sort them as $w_{(1)}<\dots<w_{(q)}$ and put $w_{(0)}=0$. The **graph filtration** of $\mathcal X$ is the nested sequence

$$
\mathcal X_{w_{(0)}}\supseteq\mathcal X_{w_{(1)}}\supseteq\cdots\supseteq\mathcal X_{w_{(q)}} ,
$$

in which $\mathcal X_{w_{(k)}}$ is $\mathcal X_{w_{(k-1)}}$ with the edge of weight $w_{(k)}$ removed, and $\mathcal X_{w_{(q)}}$ has no edges. These $q+1$ graphs are all the binary networks: for $0\le k<q$ and $w_{(k)}\le\epsilon<w_{(k+1)}$ one has $\mathcal X_\epsilon=\mathcal X_{w_{(k)}}$, and $\mathcal X_\epsilon=\mathcal X_{w_{(q)}}$ for every $\epsilon\ge w_{(q)}$. In particular, if $p=1$ then $q=0$ and $\mathcal X_\epsilon$ is the single node for every $\epsilon\ge0$.

Regard a graph $G$ as a simplicial complex of dimension at most one, with vertices and edges only. Use the [Betti numbers over the two-element field](../../../../../Topology/algebraic-topology/topological-data-analysis/persistent-homology-of-simplicial-filtrations/betti.md). Its Betti number $\beta_0(G)$ is the number of connected components, and $\beta_1(G)$ is its first Betti number, the number of independent cycles. The **Betti curves** of $\mathcal X$ are the functions $\epsilon\mapsto\beta_0(\mathcal X_\epsilon)$ and $\epsilon\mapsto\beta_1(\mathcal X_\epsilon)$ on $[0,\infty)$. When the weights are pairwise distinct, each is a right-continuous step function: it is constant on each interval $[w_{(k)},w_{(k+1)})$ with $0\le k<q$ and on $[w_{(q)},\infty)$, so it is determined by its values at the $q+1$ levels $w_{(0)},\dots,w_{(q)}$.

## Depends on

- [Betti number over the two-element field](../../../../../Topology/algebraic-topology/topological-data-analysis/persistent-homology-of-simplicial-filtrations/betti.md)

## Proof depends on

None.

## Expansion

This is a derived proof, not part of the statement. For $w_{(k)}\le\epsilon<w_{(k+1)}$, the edge of weight $w_{(l)}$ satisfies $w_{(l)}>\epsilon$ exactly when $l>k$, and these are the edges of $\mathcal X_{w_{(k)}}$; for $\epsilon\ge w_{(q)}$ no edge remains. The threshold is strict, so the edge of weight $w_{(k+1)}$ is already absent at $\epsilon=w_{(k+1)}$: each interval contains its left endpoint. The Betti curves depend only on the graph $\mathcal X_\epsilon$, so they are constant on each interval. Over any coefficient field, $\beta_0$ of a graph with $p$ nodes, edge set $E$ and $c$ connected components is $c$. A graph has no $2$-simplices, so $\beta_1$ is the dimension of its cycle space, and the Euler relation of a graph gives $\beta_1=|E|-p+c$. Both Betti numbers are therefore independent of the coefficient field.

## Sources

- M. K. Chung, H. Lee, A. DiChristofano, H. Ombao and V. Solo, “Exact topological inference of the resting-state brain networks in twins”, *Network Neuroscience* 3(3) (2019), 674–694, <https://doi.org/10.1162/netn_a_00091> (PMC6663192): section “Graph filtration”, Definition 1, the remark that a binary network is a simplicial complex of nodes and edges, the remark that $\mathcal X_\infty$ is the node set, and Eq. (2) with the assumption of distinct edge weights stated after it; section “Betti numbers”, first paragraph, the proof of Theorem 1, in which the edges are deleted one at a time, and the paragraph after Theorem 1, which states that one plus the number of unique edge weights is the largest number of filtration levels needed to compute $\beta_0$.
