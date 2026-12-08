# Variance in fitness from deleterious mutations at mutation–selection balance

Let $I$ be a finite nonempty set of sites. At each site $i \in I$, wild-type alleles mutate at rate $u_i > 0$ per generation to a deleterious, semidominant allele with genotype fitnesses $1$, $1 - s_i$ and $1 - 2s_i$, where $0 < s_i \le 1/2$. Fix $0 < \varepsilon < 1$ with $u_i \le \varepsilon s_i$ for every $i$ (rare mutation). Ignoring drift, let $q_i \in [0, 1)$ be an equilibrium frequency of the deleterious allele under one generation of selection in Hardy–Weinberg proportions followed by mutation:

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

## Proof sketch

The fitness $1 - s_i k$ is affine in the dosage $k$, and $\mathrm{Bin}(2, x)$ has variance $2x(1 - x)$, so the variance at frequency $x$ is $2x(1 - x)s_i^2$. The mean fitness is $1 - 2 s_i q_i$, and multiplying the equilibrium equation by it and rearranging gives $(q_i - 1)\big(s_i (1 + u_i) q_i - u_i\big) = 0$; since $q_i < 1$, $q_i = u_i / (s_i(1 + u_i))$. Substituting, $2 u_i s_i - V_i = 2 u_i^2 s_i / (1 + u_i) + 2 u_i^2 / (1 + u_i)^2$, which is nonnegative and at most $u_i^2 + 2u_i^2 = 3u_i^2$ because $s_i \le 1/2$. Variances of independent sites add, so $V = \sum_i V_i$, and summing the site bounds with $3 u_i^2 \le 3 \varepsilon u_i s_i$ gives $0 \le 2 U \bar s - V \le \tfrac{3}{2}\varepsilon \cdot 2 U \bar s$.

## Remarks

**The source's claims beyond the statement above.** Eyre-Walker, Results, the argument following Fig. 2: "The variance contributed by a mutation of selective strength *s* at a frequency *x* in the population is … If the mutation is deleterious, it will be rare, so the variance is approximately … At equilibrium, the mean frequency of such a mutation in the population is approximately *u*/*s*, so the variance contributed by such mutations is 2*us*. The variance therefore depends upon the mutation rate and the strength of selection; hence categories of mutations that are numerous or are strongly selected tend to contribute most to the variance in fitness", where the two elided variances are $2x(1 - x)s^2$ and $2xs^2$.

Eyre-Walker, Discussion: "This is because, to a first approximation, the variance contributed by a category of mutations is the total mutation rate for the category multiplied by the mean strength of selection."

## Related topics

- Compare [The frequency $U/s$ is an equilibrium](../../../../../population-genetics/mutation-selection-balance/diploid-step-mult-fixed.md) (multiplicative fitnesses).

## Sources

- A. Eyre-Walker, Genetic architecture of a complex trait and its implications for fitness and genome-wide association studies, *Proc. Natl. Acad. Sci. USA* 107 (2010), 1752–1756, <https://doi.org/10.1073/pnas.0906182107>, PMCID PMC2868283 (Results, the argument following Fig. 2; Discussion on categories of mutations).
