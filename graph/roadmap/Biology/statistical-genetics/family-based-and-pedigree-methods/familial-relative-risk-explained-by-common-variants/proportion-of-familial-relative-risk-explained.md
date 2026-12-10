# Proportion of familial relative risk explained by a set of variants

For variants $i$ with minor allele frequencies $p_i$, estimates $\hat\beta_i$ of their per-allele log effects with standard errors $\tau_i$, and an overall familial relative risk $\lambda$ to first-degree relatives, taken as an external input, the estimate of the proportion of that familial relative risk explained by a finite set $\mathcal{V}$ of variants is

$$\hat\Pi(\mathcal{V}) = \frac{\sum_{i \in \mathcal{V}} p_i (1 - p_i)\big(\hat\beta_i^{2} - \tau_i^{2}\big)}{\ln \lambda}.$$

The intended domain is $0 < p_i < 1$ and $\lambda > 1$. Here $\ln \lambda$ is extended to every real $\lambda$ as $\ln |\lambda|$ for $\lambda \ne 0$ and $0$ at $\lambda = 0$, and division follows the convention $x / 0 = 0$.

## Remarks

**The source's claims beyond the statement above.**

> We estimated the proportion of the familial risk of breast cancer due to the identified variants, under a log-additive model, using the formula: $\sum_i p_i(1-p_i)(\beta_i^2-\tau_i^2)/\ln(\lambda)$, where $p_i$ is the MAF for variant *i*, $\beta_i$ is the log(OR) estimate for variant *i*, $\tau_i$ is the standard error of $\beta_i$ and λ=2 is the assumed overall familial relative risk.

— K. Michailidou, S. Lindström, J. Dennis et al., *Nature* 551 (2017), Methods, "Contribution of Identified Variants to the Familial Relative Risk of Breast Cancer".

## Related topics

- [Bias correction, sign and selection of the proportion of familial relative risk explained](../risch-recurrence-risk-ratios-for-multilocus-trai/familial-relative-risk-proportion-explai.md)
- [Log-risk score variance and log recurrence-risk ratio behind the proportion explained](../risch-recurrence-risk-ratios-for-multilocus-trai/familial-relative-risk-proportion-explai-2.md)

## Sources

- Michailidou K, Lindstrom S, Dennis J, et al. Association analysis identifies 65 new breast cancer risk loci. *Nature* 551:92-94 (2017), Methods, estimation of the proportion of familial risk explained. DOI <https://doi.org/10.1038/nature24284>. PMCID PMC5798588.
