# Kelleher-Etheridge-Veber-Barton spread of pedigree versus genetic ancestry in spatially distributed populations

In a spatially continuous biparental population, the pedigree ancestors of an individual spread as a travelling wave at linear speed, while its genetic ancestors spread only diffusively.

Consider a biparental version of the spatial $\Lambda$-Fleming-Viot model on $\mathbb R^d$ in which reproduction events of radius $r$ occur at constant intensity and offspring have two parents chosen from the event region, and let the genome have finite map length with Poisson crossovers. For a present individual let $P_t$ be the set of locations of its pedigree ancestors and $G_t$ the set of locations of its genetic ancestors $t$ generations back.

**Theorem (Kelleher, Etheridge, Véber and Barton, 2016).** The pedigree ancestry spreads as a travelling wave: there is a speed $v \gt 0$, determined by the event parameters, such that the radius of $P_t$ satisfies

$$
\frac{\operatorname{rad}(P_t)}{t} \to v \quad \text{in probability as } t \to \infty,
$$

whereas the genetic ancestors, whose number is limited by the linearly growing number of ancestral genomic segments, have locations that spread diffusively, with radius of order $\sqrt t$ up to logarithmic factors. Hence pedigree and genetic ancestral ranges separate over time.

## Depends on

- [Spatial Λ-Fleming–Viot lineages exist when ∫ u r^d ζ is finite](../../../coalescent-theory/structured-coalescent/slfv-dual-lineages-under-int-u-r-d-zeta-infinity.md)
- [Genome-wide IBD sharing between distant relatives](../../../quantitative-genetics/gene-dropping-and-identity-by-descent/genome-wide-ibd-sharing-between-distant-relatives.md)

## Proof depends on

- [Lineages of the spatial Λ-Fleming–Viot model with bounded event radius](../../../coalescent-theory/structured-coalescent/slfv-dual-lineages-bounded-radius-and-finite-eve.md)
- [Thinning of a Poisson process](../../../../Probability/point-processes/poisson-processes/thinning.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Spatial biparental reproduction events and the pedigree and genetic ancestral processes.
2. Comparison of the pedigree ancestral process with a Fisher-KPP-type growth process giving linear spread at speed $v$.
3. Diffusive spread of genetic ancestors limited by the number of genomic segments.

## Sources

- [Kelleher, Etheridge, Véber and Barton, *Spread of pedigree versus genetic ancestry in spatially distributed populations*, Theoretical Population Biology (2016)](https://doi.org/10.1016/j.tpb.2015.10.008)
