# Orchard networks and cherry picking

A (directed) **phylogenetic network** on a finite taxon set $X$ is a directed acyclic graph with no parallel arcs whose nodes are one root (indegree $0$, outdegree $1$), tree nodes (indegree $1$, outdegree $\ge2$), reticulations (indegree $\ge2$, outdegree $1$) and leaves (indegree $1$, outdegree $0$), with the leaves bijectively labelled by $X$. Networks need not be binary.

An ordered pair $(x,y)$ of distinct leaves is a **cherry** if $x$ and $y$ have a common parent, and a **reticulated cherry** if the parent $p_x$ of $x$ is a reticulation and $p_x$ and $y$ have a common parent $p_y$; either is a **reducible pair**. **Reducing** $(x,y)$ means: for a cherry, delete $x$ and its taxon; for a reticulated cherry, delete the arc $(p_y,p_x)$; in both cases then suppress every node of indegree $1$ and outdegree $1$ (delete it and add an arc from its parent to its child). A network is **orchard** if some sequence of reductions of reducible pairs turns it into the tree whose only nodes are its root and one leaf.

If $N$ is an orchard network on $X$ and $(x,y)$ is a reducible pair of $N$, then the network obtained by reducing $(x,y)$ is an orchard network on a subset of $X$.

## Remarks

The source's claims beyond the statement above.

- "A network where each tree node and each reticulation has a total degree (sum of indegree and outdegree) of exactly 3 is called a *binary* network." (van Iersel, Janssen, Jones and Murakami 2022, Section 2, after Definition 1)
- "It is easy to see that the graph obtained by reducing a pair from a network is still a network, precisely because we suppress indegree-1 and outdegree-1 nodes." (ibid., Section 2, after Definition 3)

## Sources

- L. van Iersel, R. Janssen, M. Jones, Y. Murakami, *Orchard networks are trees with additional horizontal arcs*, Bulletin of Mathematical Biology 84 (2022), <https://doi.org/10.1007/s11538-022-01037-z> (PMCID: PMC9213324). Section 2, Definitions 1–4; the order-independence of reductions is quoted there from Janssen and Murakami (2021) and Erdős et al. (2019).
