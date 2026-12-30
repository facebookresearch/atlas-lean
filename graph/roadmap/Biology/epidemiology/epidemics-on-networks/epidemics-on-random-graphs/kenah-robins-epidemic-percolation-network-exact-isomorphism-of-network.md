# Epidemic percolation network for SIR epidemics

This node covers the following result. Consider a stochastic SIR epidemic in a closed population of $n$ individuals specified by importation times $t^0_i \in [0, \infty]$, recovery periods $r_i$ and infectious contact intervals $\tau_{ij} \in (0, \infty]$, where $\tau_{ij}$ is the time from the infection of $i$ to its infectious contact with $j$ ($\infty$ if there is none), and assume that finite infectious contact times are never tied. Assume time homogeneity: the recovery periods do not depend on the importation times or on the history of the epidemic, and the distribution of the matrix $\tau$ does not depend on them either. The epidemic percolation network of $\tau$ has a directed edge $i \to j$ when $\tau_{ij} < \infty$ and $\tau_{ji} = \infty$, and an undirected edge between $i$ and $j$ when $\tau_{ij} < \infty$ and $\tau_{ji} < \infty$. Then a node is infected if and only if it lies in the out-component of some node $i$ with $t^0_i < \infty$; hence the final outcome of the epidemic depends only on the set of imported infections and the epidemic percolation network.

## Depends on

- [Infection times of an SIR epidemic with given contact intervals](infection-times-from-contact-intervals.md)
- [Out-components of an epidemic percolation network](out-components-of-an-epidemic-percolation-network.md)

## Proof depends on

- [Infection times of an SIR epidemic with given contact intervals](infection-times-from-contact-intervals.md)
- [Out-components of an epidemic percolation network](out-components-of-an-epidemic-percolation-network.md)

## Related topics

- [Epidemic percolation networks: further results](../../reproduction-numbers/household-reproduction-number-and-threshold/stochastic-epidemic-thresholds/kenah-robins-epidemic-percolation-network-exact-isomorphism-of-network-further-results.md): claims for large populations, which are not part of this page

## Sources

- E. Kenah and J. M. Robins, Second look at the spread of epidemics on networks, Phys. Rev. E 76 (2007), 036113. <https://doi.org/10.1103/PhysRevE.76.036113>
