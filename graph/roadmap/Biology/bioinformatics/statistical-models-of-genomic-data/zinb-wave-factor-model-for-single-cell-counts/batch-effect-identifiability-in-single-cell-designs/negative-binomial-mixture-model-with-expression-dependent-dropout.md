# Negative-binomial mixture model with expression-dependent dropout

Let there be $B$ batches, with $n_b$ cells in batch $b$, let there be $K$ cell types, and let $G$ genes be measured in every cell. The BUSseq model is the following law of the observed counts $Y_{big}$ of the genes $g = 1,\dots,G$ in the cells $i = 1,\dots,n_b$ of the batches $b = 1,\dots,B$.

**Parameters.** The [parameters](../params.md) $\Theta$ are

- cell-type proportions $\pi_{bk} \ge 0$, with $\sum_k \pi_{bk} = 1$ for every batch $b$;
- baseline expressions $\alpha_g$, cell-type effects $\beta_{gk}$ ($\beta_{g1} = 0$), location batch effects $\nu_{bg}$ ($\nu_{1g} = 0$) and size factors $\delta_{bi}$ ($\delta_{b1} = 0$);
- overdispersions $\phi_{bg} > 0$;
- dropout intercepts $\gamma_{b0}$ and log-odds ratios $\gamma_{b1}$.

All parameters are real. The three baseline equalities apply only when the corresponding first cell type, batch or cell exists; a batch may have no cells.

**Model.** The cells are independent. With cell-type indicator $W_{bi}$, true count $X_{big}$, dropout indicator $Z_{big}$ and observed count $Y_{big}$:

$$\Pr(W_{bi} = k) = \pi_{bk}, \qquad X_{big}\mid W_{bi} = k \sim \mathrm{NB}(\mu_{bigk},\phi_{bg}), \qquad \log\mu_{bigk} = \alpha_g + \beta_{gk} + \nu_{bg} + \delta_{bi},$$

$$Z_{big}\mid X_{big} = x \sim \mathrm{Bernoulli}(p_{big}), \quad \log\frac{p_{big}}{1-p_{big}} = \gamma_{b0} + \gamma_{b1}x, \qquad Y_{big} = X_{big}(1 - Z_{big}),$$

and, given the cell type of a cell, its genes are independent. Here $\mathrm{NB}(\mu,\phi)$ is the negative binomial law with the [mass function](../../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/negative-binomial/neg-binomial-real.md) $f_{\mathrm{NB}}(x;\mu,\phi) = \binom{\phi+x-1}{x}\big(\tfrac{\mu}{\mu+\phi}\big)^x\big(\tfrac{\phi}{\mu+\phi}\big)^\phi$.

**Law of the observed counts.** Let $\mathcal L_{bigk}$ be the [law of the observed count](../entry.md) $X_{big}(1 - Z_{big})$ of gene $g$ in cell $i$ of batch $b$ given the cell type $k$. The model gives the array $Y = (Y_{big})$ the law

$$P_\Theta = \bigotimes_{b=1}^B\bigotimes_{i=1}^{n_b}\Big[\sum_{k=1}^K \pi_{bk}\bigotimes_{g=1}^G \mathcal L_{bigk}\Big],$$

a product over the cells of [mixtures over the cell types](../cell-law.md). The probability $P_\Theta(\{y\})$ of an observed array $y$ [is](../data-law-real-singleton.md) the [observed-data likelihood](../likelihood.md) $L_o(\Theta \mid y)$.

## Related topics

- [Mean expression](../mean.md)
- [Logistic dropout probability](../dropout-prob.md)
- [Joint law of the true count and the dropout indicator](../latent-law.md)
- [Observed count](../observe.md)
- [Negative binomial mass in binomial-coefficient form](../neg-binomial-real-eq-choose.md)

## Sources

- F. Song, G. M. A. Chan, Y. Wei, "Flexible experimental designs for valid single-cell RNA-sequencing experiments allowing batch effects correction", Nature Communications 11 (2020) 3274, Methods (BUSseq model), Eq (1), <https://doi.org/10.1038/s41467-020-16905-2>, PMCID PMC7330047.
