# Gamma-plus-lethal DFE

Let $S = 4N_e s$ be the population-scaled selection coefficient of a new nonsynonymous mutation, with $s < 0$ for deleterious mutations.

**Gamma-plus-lethal model.** For $0 \le p \le 1$ and $\beta, \bar S > 0$, a fraction $p$ of nonsynonymous mutations is lethal, so they never segregate and carry no scaled coefficient, and the others have deleterious effects $-S$ distributed as a gamma distribution with mean $\bar S$ and shape $\beta$. Algebraically the definition extends to all real $p$, $\beta$ and $\bar S$, where this reading is lost; the model is the measure

$$(1 - p)^+ \cdot \Gamma_{\beta, \bar S}$$

on the scaled coefficients $S \in \mathbb{R}$ of the non-lethal mutations, where $(1 - p)^+ = \max(1 - p, 0)$ and $\Gamma_{\beta, \bar S}$ is the [gamma DFE](gamma-dfe.md) of shape $\beta$ and rate $\beta / \bar S$ (with $\beta / 0 = 0$); for $\beta, \bar S > 0$ it is the law of $S = -T$ with $T$ gamma distributed with shape $\beta$ and mean $\bar S$ ([gamma DFE with mean strength and shape](gamma-dfeof-mean.md)). The lethal mass $p$ is left out, and for $p > 1$ the measure is $0$.

## Remarks

With $p = 0$ the model is the [pure gamma model](gamma-lethal-dfe-zero.md). For $p \le 1$ the expected nonsynonymous spectrum is $1 - p$ times the [spectrum under the gamma DFE](dfe-sfs-gamma-dfe.md) ([spectrum under the gamma-plus-lethal DFE](dfe-sfs-gamma-lethal-dfe.md)), and for $\beta, \bar S > 0$ a lethal class placed at very negative $S$ drops out of the segregating classes in the limit ([lethal class as a limit](tendsto-dfe-sfs-add-dirac-at-bot.md)). Let two species have scaled coefficients $S = \kappa N_1 s$ and $S = \kappa N_2 s$. If they share a law of the unscaled coefficients $s$ with nonzero mean, and $\kappa \ne 0$, $N_2 \ne 0$, the ratio of their mean scaled coefficients is $N_1 / N_2$ ([ratio of drift power](integral-id-scaled-dfe-div.md)). For $\kappa, N_1, N_2 > 0$, lethal fractions below $1$ and positive shapes and means, a shared law whose scaled measures are both gamma-plus-lethal forces equal lethal fractions and shapes, with $\bar S^{(1)}/\bar S^{(2)} = N_1/N_2$ ([shared DFE](eq-and-div-eq-of-scaled-dfe-eq.md)); under the same conditions [different shapes rule out a shared DFE](not-exists-scaled-dfe-eq-of-ne.md).

The source's claims beyond the statement above. Galtier and Rousselle (2020) fit each model to the synonymous and nonsynonymous spectra together, with common nuisance parameters for demography and linked selection, in five species of primates and five of fruit flies. Under the pure gamma model the estimated shapes differ strongly between taxa, and one shape per species gains 281.9 in log-likelihood over a shared shape. With the lethal class the gain falls to 191.0. Both fits significantly reject a shared shape (Results, "Gamma DFE" and "Gamma + lethal DFE"). Assuming that species share the mean deleterious effect, they estimate that the power of drift differs by a factor of at least 500 between animal species of large and of small $N_e$, about ten times the variation of genetic diversity among species (Abstract).

## Expansion

Very strongly deleterious mutations have essentially zero probability of being seen as polymorphisms at realistic sample sizes, whatever $N_e$ is. A class of mutations whose fate does not scale with $N_e$ cannot be represented by a gamma law of $S = 4N_e s$ with an $N_e$-independent shape, so forcing it into a pure gamma fit distorts the shape estimate differently in small- and large-$N_e$ species. Modelling that class separately as lethal removes most of the distortion. At mutation-drift equilibrium the synonymous diversity is $\pi_S = 4N_e\mu$, with $\mu$ the mutation rate, so among species with equal $\mu$ it would vary as $N_e$ does. For the much smaller range of $\pi_S$ the source discusses different mutation rates, changes in population size, and selection at linked sites, which lowers diversity more in large populations (Discussion, "Estimating $N_e$: mutation load vs. diversity"). The wide estimated range of $N_e$ narrows the gap known as Lewontin's paradox, that genetic diversity varies far less among species than population size.

## Sources

- N. Galtier and M. Rousselle, "How Much Does Ne Vary Among Species?", *Genetics* 216 (2020), 559–572, <https://doi.org/10.1534/genetics.120.303622> (PMC7536855; section "Inference methods", Results and Discussion).
