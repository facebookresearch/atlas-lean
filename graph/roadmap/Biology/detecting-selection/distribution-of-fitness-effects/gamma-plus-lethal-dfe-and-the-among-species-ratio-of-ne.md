# Gamma-plus-lethal DFE

Let $S = 4N_e s$ be the population-scaled selection coefficient of a new nonsynonymous mutation, with $s < 0$ for deleterious mutations.

**Gamma-plus-lethal model.** A fraction $p$ of nonsynonymous mutations is lethal, so they never segregate and carry no scaled coefficient. The others have deleterious effects $-S$ distributed as a gamma distribution with mean $\bar S$ and shape $\beta$. For real $p$, $\beta$ and $\bar S$ the model is the measure

$$(1 - p)^+ \cdot \Gamma_{\beta, \bar S}$$

on the scaled coefficients $S \in \mathbb{R}$ of the non-lethal mutations, where $(1 - p)^+ = \max(1 - p, 0)$ and $\Gamma_{\beta, \bar S}$ is the [gamma DFE](gamma-dfe.md) of shape $\beta$ and rate $\beta / \bar S$ (with $\beta / 0 = 0$); for $\beta, \bar S > 0$ it is the law of $S = -T$ with $T$ gamma distributed with shape $\beta$ and mean $\bar S$ ([gamma DFE with mean strength and shape](gamma-dfeof-mean.md)). The lethal mass $p$ is left out, and for $p > 1$ the measure is $0$.

## Remarks

With $p = 0$ the model is the [pure gamma model](gamma-lethal-dfe-zero.md). For $p \le 1$ the expected nonsynonymous spectrum is $1 - p$ times the [spectrum under the gamma DFE](dfe-sfs-gamma-dfe.md) ([spectrum under the gamma-plus-lethal DFE](dfe-sfs-gamma-lethal-dfe.md)), and for $\beta, \bar S > 0$ a lethal class placed at very negative $S$ drops out of the segregating classes in the limit ([lethal class as a limit](tendsto-dfe-sfs-add-dirac-at-bot.md)). Let two species have scaled coefficients $S = \kappa N_1 s$ and $S = \kappa N_2 s$. If they share a law of the unscaled coefficients $s$ with nonzero mean, and $\kappa \ne 0$, $N_2 \ne 0$, the ratio of their mean scaled coefficients is $N_1 / N_2$ ([ratio of drift power](integral-id-scaled-dfe-div.md)). For $\kappa, N_1, N_2 > 0$, lethal fractions below $1$ and positive shapes and means, a shared law whose scaled measures are both gamma-plus-lethal forces equal lethal fractions and shapes, with $\bar S^{(1)}/\bar S^{(2)} = N_1/N_2$ ([shared DFE](eq-and-div-eq-of-scaled-dfe-eq.md)); under the same conditions [different shapes rule out a shared DFE](not-exists-scaled-dfe-eq-of-ne.md).

The source's claims beyond the statement above. "The difference in log-likelihood between the one-β-per-species and shared-β models was substantially decreased under the Gamma + lethal model (191.0) compared to the Gamma model (281.9). Still, the one-β-per-species model significantly rejected the shared-β model in both cases" (Galtier and Rousselle 2020, Results, "Gamma + lethal DFE"). "Using the Gamma + lethal model and assuming that the mean deleterious effects of nonsynonymous mutations is shared among species, we estimate that the power of drift varies by a factor of at least 500 between large-Ne and small-Ne species of animals, i.e., an order of magnitude more than the among-species variation in genetic diversity." (Abstract.)

## Sources

- N. Galtier and M. Rousselle, "How Much Does Ne Vary Among Species?", *Genetics* 216 (2020), 559–572, <https://doi.org/10.1534/genetics.120.303622> (PMC7536855; section "Inference methods", Results and Discussion).
