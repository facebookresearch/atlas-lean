# Stepping-stone estimator of the marginal likelihood

Let $\pi$ be a **proper** prior, a probability measure on the parameter space (for a phylogenetic model, $\theta$ includes the tree), and let $L(\theta) = p(D \mid \theta)$ be a likelihood: a measurable function with $L \ge 0$ and $\int L\, d\pi < \infty$. For a real $\beta$ define the **power posterior** $p_\beta$, the measure with density $L^\beta / Z_\beta$ with respect to $\pi$, and its normalizing constant

$$p_\beta(d\theta) = \frac{L(\theta)^\beta}{Z_\beta}\, \pi(d\theta), \qquad Z_\beta = \int L(\theta)^\beta\, \pi(d\theta),$$

where an integral whose integrand is not integrable is read as $0$, and a quotient by $0$ as $0$. Then $Z_1 = p(D)$ is the marginal likelihood. Fix a schedule $0 = \beta_0 \le \beta_1 \le \dots \le \beta_K = 1$, an $n \ge 1$, and for each $k = 1,\dots,K$ draws $\theta_{k-1,1},\dots,\theta_{k-1,n}$, random variables on a probability space. The **stepping-stone estimator** is

$$\widehat{Z}_1 = \prod_{k=1}^{K} \frac{1}{n}\sum_{m=1}^{n} L(\theta_{k-1,m})^{\beta_k - \beta_{k-1}} .$$

**Proposition.**

1. $Z_0 = 1$; for each $k$, $\displaystyle \frac{Z_{\beta_k}}{Z_{\beta_{k-1}}} = \int L(\theta)^{\beta_k - \beta_{k-1}}\, p_{\beta_{k-1}}(d\theta)$; and $Z_1 = \prod_{k=1}^K Z_{\beta_k}/Z_{\beta_{k-1}}$.
2. If every draw $\theta_{k-1,m}$ has law $p_{\beta_{k-1}}$ and the blocks $(\theta_{k-1,m})_{m \le n}$ for different $k$ are independent (draws within a block may be dependent, as those of a Markov chain are), then $\widehat Z_1$ has mean $Z_1$: it is unbiased.
3. (Path sampling.) If $L > 0$ $\pi$-almost everywhere and $\beta \mapsto \int |\ln L|\, dp_\beta$ is integrable on $[0, 1]$, then $\ln Z_1 = \int_0^1 \big(\int \ln L(\theta)\, p_\beta(d\theta)\big)\, d\beta$.

## Sources

- M. A. Suchard, P. Lemey, G. Baele, D. L. Ayres, A. J. Drummond and A. Rambaut, "Bayesian phylogenetic and phylodynamic data integration using BEAST 1.10", Virus Evolution 4 (2018) vey016, Section 3 ("Flexible model design", marginal likelihood estimation by path sampling, stepping-stone and generalized stepping-stone sampling), <https://doi.org/10.1093/ve/vey016>, PMCID PMC6007674.
- W. Xie, P. O. Lewis, Y. Fan, L. Kuo and M.-H. Chen, "Improving marginal likelihood estimation for Bayesian phylogenetic model selection", Systematic Biology 60 (2011) 150–160, Methods, "Steppingstone Sampling" (the power posterior, the product of the $K$ ratios, their importance-sampling estimates and the unbiasedness of the estimate) and "A Better Path", and Marginal Likelihood Estimation, "Thermodynamic Integration", <https://doi.org/10.1093/sysbio/syq085>. Items 1 and 2 for any probability measure and any schedule, and item 3, are derived here.
