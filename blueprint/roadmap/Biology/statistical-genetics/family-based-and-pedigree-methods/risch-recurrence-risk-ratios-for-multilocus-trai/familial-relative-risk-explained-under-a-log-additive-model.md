# Familial relative risk explained under a log-additive model

Let finitely many independent loci $i$ have counted-allele frequencies $p_i \in [0, 1]$ and Hardy–Weinberg genotype laws. Let the disease risk at $g \in \{0, 1, 2\}$ counted alleles be $c_i e^{\beta_i g}$, with $c_i > 0$ and $c_i e^{\beta_i g} \le 1$, so $\beta_i$ is the per-allele log relative risk (log-additive model). Let two relatives share $0$, $1$ or $2$ alleles identical by descent at each locus with probabilities $k_0, k_1, k_2$, where $k_1, k_2 \ge 0$, $k_0 + k_1 + k_2 = 1$ and $k_1 + 2 k_2 = 1$, as for a parent and child $(0, 1, 0)$ or full siblings $(1/4, 1/2, 1/4)$. The multilocus model takes products over the loci of the genotype laws, pair laws and risks. With $\lambda_i$ the recurrence-risk ratio of locus $i$:

1. the recurrence-risk ratio of the loci together is $\prod_i \lambda_i$;
2. $\ln \lambda_i = p_i (1 - p_i)\, \beta_i^2 + O(\beta_i^3)$ as $\beta_i \to 0$;
3. for estimates $\hat\beta_i$, square-integrable random variables on one probability space with mean $\beta_i$ and variance $\tau_i^2$, $E[\hat\beta_i^2 - \tau_i^2] = \beta_i^2$;
4. for every real $\lambda$, the estimate $\lambda_g = \sum_i p_i (1 - p_i)(\hat\beta_i^2 - \tau_i^2) / \ln \lambda$ of the proportion of a familial relative risk $\lambda$ explained by the loci has mean $\sum_i p_i (1 - p_i)\, \beta_i^2 / \ln \lambda$ (both are $0$ when $\ln \lambda = 0$).

## Sources

- E. L. Bao, S. K. Nandakumar, X. Liao, A. G. Bick, J. Karjalainen, M. Tabaka et al., "Inherited myeloproliferative neoplasm risk affects haematopoietic stem cells", Nature (2020), Methods "Contribution of variants to overall familial relative risk", <https://doi.org/10.1038/s41586-020-2786-7>, PMCID PMC7606745.
