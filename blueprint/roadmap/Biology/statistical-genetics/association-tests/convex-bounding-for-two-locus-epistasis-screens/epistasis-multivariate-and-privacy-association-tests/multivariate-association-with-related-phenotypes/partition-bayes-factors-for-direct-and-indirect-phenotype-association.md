# Partition Bayes factors for direct and indirect phenotype association

**Model.** Let $g$ be the genotype at a variant (treated as a randomized intervention) and $Y = (Y_1,\dots,Y_d)$ a vector of measured phenotypes. A **partition** $\gamma = (U, D, I)$ splits the phenotype indices into disjoint sets of **unassociated**, **directly associated** and **indirectly associated** traits, with the restriction that $I = \emptyset$ whenever $D = \emptyset$. The model attached to $\gamma$ satisfies

- (C1) $Y_U$ is independent of $g$;
- (C2) $Y_I$ is conditionally independent of $g$ given $(Y_U, Y_D)$,

so its likelihood factorizes as

$$p(Y \mid g, \gamma) = p(Y_U)\; p(Y_D \mid Y_U, g)\; p(Y_I \mid Y_U, Y_D).$$

The global null $H_0$ (no association) is $\gamma_0 = (\{1,\dots,d\}, \emptyset, \emptyset)$, with $p(Y \mid g, H_0) = p(Y_U)\,p(Y_D \mid Y_U)\,p(Y_I\mid Y_U, Y_D)$ for any split.

**Proposition (partitions are conditional tests).** With fully specified (prior-integrated) conditional distributions, the Bayes factor of $\gamma$ against $H_0$ is

$$\mathrm{BF}_\gamma = \frac{p(Y \mid g,\gamma)}{p(Y \mid g, H_0)} = \frac{p(Y_D \mid Y_U, g)}{p(Y_D \mid Y_U)},$$

the Bayes factor for association of $Y_D$ with $g$ controlling for $Y_U$ and ignoring $Y_I$. Univariate tests ($D$ one trait, others in $I$), conditional tests ($D$ one trait, others in $U$) and the full multivariate test ($D$ everything) are special cases.

**Model averaging.** With prior weights $w_\gamma \propto \pi(\gamma)$ over non-null partitions, normalized to sum to one, the overall evidence against the global null is

$$\mathrm{BF}_{\mathrm{av}} = \sum_{\gamma \ne \gamma_0} w_\gamma\, \mathrm{BF}_\gamma, \qquad \frac{\Pr(H_0^c \mid Y)}{\Pr(H_0 \mid Y)} = \frac{\pi_0^c}{\pi_0}\,\mathrm{BF}_{\mathrm{av}},$$

where $\mathrm{BF}_{\mathrm{av}} = \sum_{\gamma \ne \gamma_0} w_\gamma\, p(Y \mid g, \gamma) / p(Y \mid g, H_0)$ is the ratio of the mixture likelihood to the null likelihood. Under the posterior on $\gamma$ over all partitions, the null included (the null putting every trait in $U$), the marginal probabilities that a trait lies in $U$, in $D$ and in $I$ sum to $1$ for each trait.

**Hypotheses.** The traits and the family of non-null partitions averaged over are finite. At the observed data, for each partition in the family, $p(Y_U) > 0$, $p(Y_D \mid Y_U) > 0$, $p(Y_I \mid Y_U, Y_D) > 0$ and $p(Y_D \mid Y_U, g) \ge 0$, and the null likelihood $p(Y \mid g, H_0)$ takes the same value along every split. The weights $w_\gamma$ are nonnegative and sum to one, and the prior probabilities of the null and the alternative are $\pi_0 > 0$ and $\pi_0^c = 1 - \pi_0 > 0$.

## Expansion

The factors $p(Y_U)$ and $p(Y_I \mid Y_U, Y_D)$ are common to the alternative and the null and cancel in the ratio, leaving the conditional likelihood ratio.

## Sources

- M. Stephens, "A unified framework for association analysis with multiple related phenotypes", PLoS ONE 8(7) (2013) e65245, conditions C1–C2 and Eqs (1), (2), (5)–(9), <https://doi.org/10.1371/journal.pone.0065245>, PMCID PMC3702528; correction, PLoS ONE 14(3) (2019) e0213951 (to Eq (4), used in deriving Eq (7)).
