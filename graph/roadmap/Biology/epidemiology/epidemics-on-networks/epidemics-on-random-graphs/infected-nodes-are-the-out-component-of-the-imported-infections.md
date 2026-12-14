# Epidemic percolation network for SIR epidemics

In an [SIR epidemic from importation times, recovery periods and infectious contact intervals](sir-epidemic-from-infectious-contact-intervals.md) that is [time-homogeneous](time-homogeneity-of-an-sir-contact-interval-model.md), with no tied finite infectious contact times, let $\tau$ be the infectious contact interval matrix. A node is infected if and only if it lies in the out-component of some node $i$ with $t^0_i < \infty$ in the [epidemic percolation network](epidemic-percolation-network-of-a-contact-interval-matrix.md) of $\tau$; equivalently, its in-component contains a node $i$ with $t^0_i < \infty$. Hence the final outcome of the epidemic depends only on the set $\{i : t^0_i < \infty\}$ of imported infections and the epidemic percolation network of $\tau$.

## Depends on

- [SIR epidemic from importation times, recovery periods and infectious contact intervals](sir-epidemic-from-infectious-contact-intervals.md)
- [Time homogeneity of an SIR contact-interval model](time-homogeneity-of-an-sir-contact-interval-model.md)
- [Epidemic percolation network of a contact-interval matrix](epidemic-percolation-network-of-a-contact-interval-matrix.md)

## Proof depends on

None.

## Sources

- E. Kenah and J. M. Robins, Second look at the spread of epidemics on networks, Phys. Rev. E 76 (2007), 036113, <https://doi.org/10.1103/PhysRevE.76.036113>; preprint <https://arxiv.org/abs/q-bio/0610057>, Appendix, Section A.5, Theorem 7.
