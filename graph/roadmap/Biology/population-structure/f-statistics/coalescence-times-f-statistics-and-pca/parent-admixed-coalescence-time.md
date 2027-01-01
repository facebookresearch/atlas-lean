# Expected coalescence time between a parent and an admixed population

**Lemma (Peter, Methods and Results, “Population structure models,” “Admixture models,” Equation (33)).** Measure time backward from the present and let $0 \le t_1 < t_r$ and $\alpha \in [0,1]$. A single ancestral population splits into $P_1$ and $P_2$ at time $t_r$, and an instantaneous pulse forms $P_X$ from these two parents at time $t_1$. Backward in time, a lineage from $P_X$ enters $P_1$ at the pulse with probability $p_1 = \alpha$ and $P_2$ with probability $p_2 = 1-\alpha$. Apart from the pulse and the reunion of the parental branches at the split when traced backward, the populations are isolated, with no migration. Lineages in distinct populations cannot coalesce.

All populations, including the ancestral population, have size $1$. In the constant-size case of the coalescence-probability formula following Equation (22), two lineages sharing a population coalesce at constant rate $1$. This rate is the same on the parental branch and in the ancestral population. The additional waiting time from first sharing a population therefore has the exponential distribution $\mathrm{Exp}(1)$ with mean $1$, independent of the ancestry assignment at the pulse.

For $i \in \{1,2\}$, let $T_{iX}$ be the time back to coalescence of one present-day lineage from $P_i$ and one from $P_X$. Then

$$\mathbb{E}[T_{iX}] = p_i t_1 + (1-p_i)t_r + 1.$$

The lineages first share a population at $t_1$ if the lineage from $P_X$ enters $P_i$, and at $t_r$ if it enters the other parent. In either case the rate-$1$ coalescent adds a mean waiting time of $1$. Averaging over the two ancestry assignments gives the corresponding cross-population term in Equation (33).

## Sources

- B. M. Peter, Admixture, Population Structure, and F-Statistics, Genetics 202 (2016), 1485–1501. Methods and Results, “$F_3$ admixture test,” model statement before Equation (22) and coalescence-probability formula after it; “Population structure models,” “Admixture models,” Equation (33) and the $F_4$ calculation following Equations (33)–(34), which drops the within-population coalescence time of $1$. <https://doi.org/10.1534/genetics.115.183913>
