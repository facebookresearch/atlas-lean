# Two lineages at one reticulation

Consider two distinct lineages at the single reticulation $v$ of a
[phylogenetic network](../../../population-structure/admixture-graph-models/admixture-graphs/phylo-network.md).
Write $p,q$ for its distinct parents and $\gamma\in[0,1]$ for the inheritance probability from $p$.
The two lineages are the inputs to the routing step, not necessarily the original samples.

For an ordered pair $(u,w)$ of parents let $R(v,(u,w))$ be the probability that the first lineage
chooses $u$ and the second chooses $w$, independently. The four weights are

$$
\begin{aligned}
R(v,(p,p))&=\gamma^2, & R(v,(p,q))&=\gamma(1-\gamma),\\
R(v,(q,p))&=(1-\gamma)\gamma, & R(v,(q,q))&=(1-\gamma)^2.
\end{aligned}
$$

Their total is

$$
\gamma^2+\gamma(1-\gamma)+(1-\gamma)\gamma+(1-\gamma)^2=1.
$$

## Depends on

- [Reticulation node](../../../population-structure/admixture-graph-models/admixture-graphs/is-reticulation.md)
- [Inheritance probability of a parent](../../../population-structure/admixture-graph-models/admixture-graphs/inherit.md)
- [Routing kernel of a phylogenetic network](../../../population-structure/admixture-graph-models/admixture-graphs/route-prob-2.md)

## Proof depends on

- [Complementary inheritance probabilities at a two-parent node](../../../population-structure/admixture-graph-models/admixture-graphs/inherit-eq-one-sub.md)
- [Routing over parent assignments sums to one off the root](../../../population-structure/admixture-graph-models/admixture-graphs/sum-route-prob-parents-2.md)

## Sources

- C. Solís-Lemus and C. Ané, *Inferring Phylogenetic Networks with Maximum Pseudolikelihood under Incomplete Lineage Sorting*, PLOS Genetics 12 (2016), e1005896, [PMC4780787.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC4780787/), Models, quartet calculation immediately before Figure 3 (the two lineages that did not coalesce below the hybrid; the formula groups the two split choices together) (not read; unverified).
- [Independent routing](../../../population-structure/admixture-graph-models/admixture-graphs/route-prob-2.md) and [its row sum over parents](../../../population-structure/admixture-graph-models/admixture-graphs/sum-route-prob-parents-2.md) for two lineages. The four weights and their polynomial sum for all $\gamma\in[0,1]$ are also checked on the seven-node example in `library/tests/DomainsTest/Biology/PopulationGenetics/Coalescent/PhyloNetwork.lean`, first example, lines 79–91.
