# Weak sparsity

A class $\mathcal C$ of finite simple graphs is **weakly sparse** if there is an integer $t\ge 1$ such that no member contains $K_{t,t}$ as a subgraph. The same $t$ must work for every graph in the class.

The forbidden subgraph need not be induced: two disjoint sets of $t$ vertices with every edge between them already give a biclique, regardless of edges inside either set. Thus the class of all complete graphs is not weakly sparse: $K_{2t}$ contains $K_{t,t}$ for every $t$.

## Depends on

- [Containing a biclique as a subgraph](../../../independence-and-domination/bicliques-and-the-biclique-number/contains-biclique.md)

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023; full version arXiv:2302.00352v3, §3.1 (graph classes and weak sparsity).
