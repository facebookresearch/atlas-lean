# Epidemic percolation networks: further results

Kenah and Robins (2007) state large-population consequences of the [epidemic percolation network](../../../epidemics-on-networks/epidemics-on-random-graphs/kenah-robins-epidemic-percolation-network-exact-isomorphism-of-network.md), a semi-directed random network on the population. (1) In the limit of a large population: the distribution of self-limited outbreak sizes equals the size distribution of small out-components; the epidemic threshold corresponds to the appearance of a giant strongly connected component; the probability of a large epidemic equals the probability that an initial infection lies in the giant in-component; and the relative final size of an epidemic equals the proportion of the network in the giant out-component. (2) For the SIR model studied by Newman, the epidemic percolation network gives the same mean outbreak size below threshold, the same threshold and the same final size as Newman's bond percolation model, but bond percolation gives the wrong outbreak size distribution and probability of an epidemic when the infectious period has a nondegenerate distribution. In the source these limit statements are argued informally, with self-limited outbreaks and epidemics defined by relative final size tending to zero or staying positive. This page records them as the source's informal claims; it states no limit theorem.

## Depends on


- [Epidemic percolation network for SIR epidemics](../../../epidemics-on-networks/epidemics-on-random-graphs/kenah-robins-epidemic-percolation-network-exact-isomorphism-of-network.md)
- [Outbreak size and epidemic probability under bond percolation on a configuration-model network](../../../epidemics-on-networks/stochastic-network-spatial-and-vector-models/bond-percolation-epidemics-on-configuration-networks/outbreak-size-and-epidemic-probability-under-bond-percolation.md)

## Expansion

1. Specify explicit sequences of finite random directed and semi-directed networks and prove the limiting behavior of their giant in-, out-, and strongly connected components and the limiting size distribution of small components.
2. Establish all four population limits in clause (1): the size distribution of self-limited outbreaks from small out-components, the identification of the epidemic threshold with the emergence of a giant strongly connected component, the epidemic probability from initial infections in the giant in-component, and the relative final size conditional on an epidemic from the giant out-component fraction.
3. Use the equality of the root in-component and bond-cluster generating functions to justify the three comparisons separately: the subcritical mean outbreak size via equality of mean in- and out-component sizes, the critical transmissibility via the common divergence threshold, and the relative final epidemic size via the limiting mass outside finite in-components.
4. State and prove the size-one probability discrepancy for the two-contact model with a two-point infectious-period law in Section 1. Give an explicit supercritical model with a nondegenerate infectious period and prove that both the outbreak-size distribution and the epidemic probability differ from their bond-percolation counterparts in that same model.

## Proof depends on

- [The root in-component and bond cluster have the same size generating function](root-in-component-bond-pgf.md)

## Sources

- E. Kenah and J. M. Robins, Second look at the spread of epidemics on networks, Phys. Rev. E 76 (2007), 036113. <https://doi.org/10.1103/PhysRevE.76.036113>
