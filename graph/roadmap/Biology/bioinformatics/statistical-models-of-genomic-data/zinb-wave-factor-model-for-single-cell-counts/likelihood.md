# Observed-data likelihood

Let $\Theta$ be [parameters](params.md) of the [BUSseq model](batch-effect-identifiability-in-single-cell-designs/negative-binomial-mixture-model-with-expression-dependent-dropout.md) for $B$ batches, with $n_b$ cells in batch $b$, for $K$ cell types and for $G$ genes. For an array $y = (y_{big})$ of observed counts, the *observed-data likelihood* is

$$L_o(\Theta \mid y) = \prod_{b=1}^B\prod_{i=1}^{n_b}\Big[\sum_{k=1}^K \pi_{bk}\prod_{g=1}^G \Pr(Y_{big} = y_{big} \mid W_{bi} = k, \Theta)\Big].$$

The factor of a cell is its [cell mass](cell-mass.md). Writing $\mu = e^{\alpha_g+\beta_{gk}+\nu_{bg}+\delta_{bi}}$, $\sigma(t) = e^t/(1+e^t)$ and $f_{\mathrm{NB}}(x;\mu,\phi)$ for the [negative binomial mass function](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/negative-binomial/neg-binomial-real.md), the [conditional probabilities](entry-mass.md) stand for the values

$$\Pr(Y_{big} = 0 \mid W_{bi} = k, \Theta) = f_{\mathrm{NB}}(0;\mu,\phi_{bg}) + \sum_{x \ge 1}\sigma(\gamma_{b0} + \gamma_{b1}x)\,f_{\mathrm{NB}}(x;\mu,\phi_{bg}),$$

$$\Pr(Y_{big} = y \mid W_{bi} = k, \Theta) = \big(1 - \sigma(\gamma_{b0}+\gamma_{b1}y)\big)\,f_{\mathrm{NB}}(y;\mu,\phi_{bg}), \quad y > 0.$$

With no batches or no cells, the likelihood is the empty product $1$. It is [the probability of the array $y$](data-law-real-singleton.md) in the model.

## Sources

- Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047.
