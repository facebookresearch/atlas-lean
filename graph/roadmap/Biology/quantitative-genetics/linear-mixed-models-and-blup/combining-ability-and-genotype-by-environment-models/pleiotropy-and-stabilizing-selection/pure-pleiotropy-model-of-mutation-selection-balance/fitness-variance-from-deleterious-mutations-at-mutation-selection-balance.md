# Variance in fitness from deleterious mutations at mutation–selection balance

Let $I$ be a finite nonempty set of sites. At each site $i \in I$, wild-type alleles mutate at rate $u_i > 0$ per generation to a deleterious, semidominant allele with genotype fitnesses $1$, $1 - s_i$ and $1 - 2s_i$, where $0 < s_i \le 1/2$. Fix a real constant $\varepsilon$ with $u_i \le \varepsilon s_i$ for every $i$ (no separate $0 < \varepsilon < 1$ hypothesis is needed; $u_i, s_i > 0$ already forces $\varepsilon > 0$). Ignoring drift, let $q_i \in [0, 1)$ be an equilibrium frequency of the deleterious allele under one generation of selection in Hardy–Weinberg proportions followed by mutation:

$$q_i = (1 - u_i)\, \frac{q_i \big(1 - s_i (1 - q_i) - 2 s_i q_i\big)}{1 - 2 q_i (1 - q_i) s_i - 2 s_i q_i^2} + u_i.$$

Let the dosage $k_i \in \{0, 1, 2\}$ of the deleterious allele at site $i$ have law $\mathrm{Bin}(2, q_i)$, independently across sites. Let $V_i$ be the variance of the fitness $1 - s_i k_i$, let $V$ be the variance of the additive fitness $1 - \sum_i s_i k_i$, and let $U = \sum_i u_i$ and $\bar s = \sum_i u_i s_i / U$. Then:

1. $q_i = u_i / \big(s_i (1 + u_i)\big)$ for every $i$;
2. for every $i$ and every $x \in [0, 1]$, if $k$ has law $\mathrm{Bin}(2, x)$ then $1 - s_i k$ has variance $2x(1 - x)s_i^2$;
3. $0 \le 2 u_i s_i - V_i \le 3 u_i^2$ for every $i$;
4. $V = \sum_i V_i$;
5. $\sum_i 2 u_i s_i = 2 U \bar s$;
6. $2 u_i s_i / u_i = 2 s_i$ for every $i$;
7. $0 \le 2 U \bar s - V$;
8. $2 U \bar s - V \le \tfrac{3}{2}\, \varepsilon \cdot 2 U \bar s$.

## Remarks

**The source's claims beyond the statement above.** Eyre-Walker, Results, the argument following Fig. 2: a mutation with selective strength *s*, at population frequency *x*, contributes variance $2x(1 - x)s^2$; a deleterious mutation stays rare, so this is about $2xs^2$; at equilibrium such a mutation has a mean frequency of about *u*/*s* in the population, so that such mutations contribute variance 2*us*; it follows that the variance depends on how high the mutation rate is and how strong selection is, and numerous or strongly selected classes of mutation tend to account for most of the fitness variance.

Eyre-Walker, Discussion: to first order, each class of mutations contributes the product of its overall mutation rate and the mean of its selection strengths.

## Related topics

- Compare [The frequency $U/s$ is an equilibrium](../../../../../population-genetics/mutation-selection-balance/diploid-step-mult-fixed.md) (multiplicative fitnesses).

## Sources

- A. Eyre-Walker, Genetic architecture of a complex trait and its implications for fitness and genome-wide association studies, *Proc. Natl. Acad. Sci. USA* 107 (2010), 1752–1756, <https://doi.org/10.1073/pnas.0906182107>, PMCID PMC2868283 (Results, the argument following Fig. 2; Discussion on categories of mutations).
