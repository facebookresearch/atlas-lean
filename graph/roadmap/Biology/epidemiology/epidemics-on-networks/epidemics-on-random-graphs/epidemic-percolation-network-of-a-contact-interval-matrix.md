# Epidemic percolation network of a contact-interval matrix

Let $\tau = [\tau_{ij}]$ be the infectious contact interval matrix of an [SIR epidemic on $n$ persons](sir-epidemic-from-infectious-contact-intervals.md). Its **epidemic percolation network** is the semi-directed network on the nodes $1, \dots, n$ with

- a directed edge from $i$ to $j$ if and only if $\tau_{ij} < \infty$ and $\tau_{ji} = \infty$, and
- an undirected edge between $i$ and $j$ if and only if $\tau_{ij} < \infty$ and $\tau_{ji} < \infty$.

The **out-component** of a node $i$ consists of $i$ and all nodes that can be reached from $i$ by following a series of edges in the proper direction, undirected edges being bidirectional; the **in-component** of $i$ consists of $i$ and all nodes from which $i$ can be reached in this way. A node $i$ is in the in-component of $j$ if and only if $j$ is in the out-component of $i$.

## Depends on

- [SIR epidemic from importation times, recovery periods and infectious contact intervals](sir-epidemic-from-infectious-contact-intervals.md)

## Proof depends on

None.

## Sources

- E. Kenah and J. M. Robins, Second look at the spread of epidemics on networks, Phys. Rev. E 76 (2007), 036113, <https://doi.org/10.1103/PhysRevE.76.036113>; preprint <https://arxiv.org/abs/q-bio/0610057>, Appendix, Section A.3 (the epidemic percolation network of $\tau$), and Section 2.1 (out-components and in-components of semi-directed networks).
