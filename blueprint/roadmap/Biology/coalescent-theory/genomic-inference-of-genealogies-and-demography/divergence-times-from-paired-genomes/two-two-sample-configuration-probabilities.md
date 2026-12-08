# Sample-configuration probabilities for two gene copies per population

Two populations split from a panmictic ancestral population $t_1$ generations ago along branch 1 and $t_2$ generations ago along branch 2, with no migration afterwards and arbitrary size changes or structure within each daughter branch. Two gene copies are sampled from each population. For branch $k$ let $\alpha_k$ be the probability that its two lineages do not coalesce before reaching the ancestral population, and $\nu_k$ the expected coalescence time given that they do. Assume infinite sites with mutation rate $\mu$ per site per generation, independence of sites, and let $O_{i,j}$ be the event that $i$ of the copies from population 1 and $j$ from population 2 carry the derived allele, with $p_{i,j} = P(O_{i,j})$. Let $T_{4i}$ be the time the ancestral coalescent started from four lineages spends with $i$ lineages and $\tau_i = \mu E[T_{4i}]$.

The first-order terms of the seven probabilities $p_{i,j}$ are in [Observed first Order](../observed-first-order.md), the identity expressing $t_1 - t_2$ through those first-order terms in [Time difference](../time-difference.md), and the corresponding limit of the observed probabilities in [Observed contrast limit](../observed-contrast-limit.md).

## Sources

- P. Sjödin, J. McKenna and M. Jakobsson, "Estimating divergence times from DNA sequences", Genetics 217 (2021), iyab008, <https://doi.org/10.1093/genetics/iyab008> (PMC8049563). Section "Theory", Table 2 and Equations 1–2 (derivations in the Appendix).
