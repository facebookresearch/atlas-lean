# Sample-configuration probabilities for two gene copies per population

Two populations split from a panmictic ancestral population $t_1$ generations ago along branch 1 and $t_2$ generations ago along branch 2, with no migration afterwards and arbitrary size changes or structure within each daughter branch. Two gene copies are sampled from each population. For branch $k$ let $\alpha_k$ be the probability that its two lineages do not coalesce before reaching the ancestral population, and $\nu_k$ the expected coalescence time given that they do. Assume infinite sites with mutation rate $\mu$ per site per generation, independence of sites, and let $O_{i,j}$ be the event that $i$ of the copies from population 1 and $j$ from population 2 carry the derived allele, with $p_{i,j} = P(O_{i,j})$. Let $T_{4i}$ be the time the ancestral coalescent started from four lineages spends with $i$ lineages and $\tau_i = \mu E[T_{4i}]$.

Let $P$ be a probability measure under which both daughter ages and the ancestral times at 2, 3 and 4 lineages are measurable and integrable, and for each rate $\mu$ let one measurable scorer distribute all multiple-hit mass across the seven configurations and the residual.

**Proposition.** For each of the seven configurations, $p_{i,j}/\mu$ tends as $\mu \to 0^+$ to its first-order coefficient $c_{i,j}$, where, writing $h_i = E[T_{4i}]$,

$$\begin{aligned}
c_{1,0} &= 2(1-\alpha_1)\nu_1 + 2\alpha_1(t_1 + h_4) + \tfrac19\alpha_1(4-\alpha_2)(2h_2 + 3h_3) - \tfrac13\alpha_1 h_2,\\
c_{2,0} &= (1-\alpha_1)(t_1 + h_4 - \nu_1) + \tfrac1{18}(5 - 4\alpha_1 - \alpha_2 + \alpha_1\alpha_2)(2h_2 + 3h_3) + \tfrac16(\alpha_1 - \alpha_2)h_2,\\
c_{1,1} &= \tfrac29\alpha_1\alpha_2(2h_2 + 3h_3),\\
c_{2,1} &= \tfrac19\alpha_2(1-\alpha_1)(2h_2 + 3h_3) + \tfrac13\alpha_2 h_2,
\end{aligned}$$

and $c_{0,1}, c_{0,2}, c_{1,2}$ follow by exchanging the population labels.

## Context

The split-time identity $t_1 - t_2 = \tfrac12(c_{1,0} - c_{0,1}) + (c_{2,0} - c_{0,2}) + \tfrac12(c_{2,1} - c_{1,2})$ is [Time difference](../time-difference.md), and the corresponding limit of the observed probabilities is [Observed contrast limit](../observed-contrast-limit.md).

## Sources

- P. Sjödin, J. McKenna and M. Jakobsson, "Estimating divergence times from DNA sequences", Genetics 217 (2021), iyab008, <https://doi.org/10.1093/genetics/iyab008> (PMC8049563). Section "Theory", Table 2 and Equations 1–2 (derivations in the Appendix).
