# Annotation-informed hierarchical model for cis-eQTL fine-mapping

Let $\Theta$ be a set of parameters, and consider $K$ genes and $L$ binary annotations. Gene $k$ has $n_k$ individuals with expression vector $Y_k \in \mathbb{R}^{n_k}$ and $J_k$ candidate cis-SNPs; every gene $k$ has at least one candidate SNP, $0 < J_k$. Individual $i$ carries $g_{ijk} \in \{0, 1, 2\}$ copies of the minor allele of SNP $j$, and SNP $j$ carries annotation $l$ when $\delta_{jkl} = 1$. Gene $k$ has a mean $\mu_k \in \mathbb{R}$ and a residual precision $\tau_k > 0$, which do not depend on the parameter. A parameter $\theta \in \Theta$ gives a number $\Pi_0 = \Pi_0(\theta)$ with $0 \le \Pi_0(\theta)$ and $\Pi_0(\theta) \le 1$ for every $\theta$, annotation effects $\lambda_1, \dots, \lambda_L \in \mathbb{R}$, and for each SNP $j$ of gene $k$ an [effect prior](effect-prior.md) $A_{jk}$: a mixture of $M_k$ bivariate normal laws $N(m_r, S_r)$, with weights $w_r \ge 0$ summing to $1$, means $m_r \in \mathbb{R}^2$ and positive semidefinite covariances $S_r$, for the additive and dominance effects $b = (a, d)$.

Given SNP $j$ of gene $k$ and effects $b = (a, d)$, the expressions of the individuals are independent and normal, that of individual $i$ with [mean](expression-mean.md) $\mu_k + a\, g_{ijk} + d\, \mathbf 1(g_{ijk} = 1)$ and variance $1/\tau_k$; write $P(Y_k \mid b)$ for the resulting [sampling likelihood](sampling-likelihood.md). Write $P_0(Y_k)$ for the [likelihood](null-likelihood.md) of $Y_k$ when every mean is $\mu_k$ (no eQTN), $P_j(Y_k) = \sum_r w_r \int P(Y_k \mid b)\, dN(m_r, S_r)(b)$ for the [likelihood](alternative-likelihood.md) when SNP $j$ is the eQTN, $\mathrm{BF}_{jk} = P_j(Y_k) / P_0(Y_k)$ for its [Bayes factor](bayes-factor.md), $\eta_{jk} = \sum_l \lambda_l\, \delta_{jkl}$ for its [annotation score](annotation-score.md), and

$$\pi_{jk} = \frac{e^{\eta_{jk}}}{\sum_{j'=1}^{J_k} e^{\eta_{j'k}}}$$

for its [annotation prior](annotation-prior.md). The states of gene $k$ are "no eQTN", with [prior weight](state-weight.md) $\Pi_0$ and [likelihood](state-likelihood.md) $P_0(Y_k)$, and "SNP $j$ is the single eQTN", with prior weight $(1 - \Pi_0)\, \pi_{jk}$ and likelihood $P_j(Y_k)$. The [gene likelihood](gene-likelihood.md) $P(Y_k \mid \theta)$ is the sum over the states of prior weight times likelihood, and the [posterior weight](state-posterior.md) of a state is its prior weight times its likelihood divided by $P(Y_k \mid \theta)$, and $0$ when $P(Y_k \mid \theta) = 0$; write $P(j \mid Y_k)$ for that of SNP $j$. Let

$$R_k(\theta) = \Pi_0 + (1 - \Pi_0) \sum_{j=1}^{J_k} \pi_{jk}\, \mathrm{BF}_{jk},$$

all quantities being taken at $\theta$.

**Theorem.** For every $\theta \in \Theta$, every gene $k$ and all SNPs $j, j'$ of gene $k$:

1. $P_j(Y_k) = \sum_r w_r\, \varphi\big(Y_k;\ \mu_k \mathbf 1 + X_{jk} m_r,\ X_{jk} S_r X_{jk}^\top + \tau_k^{-1} I\big)$, where $X_{jk}$ is the $n_k \times 2$ [design matrix](design.md) with rows $(g_{ijk}, \mathbf 1(g_{ijk} = 1))$ and $\varphi(\cdot\,; m, \Sigma)$ is the density of $N(m, \Sigma)$ on $\mathbb{R}^{n_k}$;
2. $\mathrm{BF}_{jk} > 0$;
3. $\sum_{j=1}^{J_k} \pi_{jk} = 1$ and $\pi_{jk} > 0$;
4. $P(Y_k \mid \theta) / P_0(Y_k) = R_k(\theta)$;
5. $\log \prod_{k} P(Y_k \mid \theta) = \sum_k \log P_0(Y_k) + \sum_k \log R_k(\theta)$;
6. $\theta$ maximizes $\log \prod_k P(Y_k \mid \cdot)$ over $\Theta$ if and only if it maximizes $\sum_k \log R_k$ over $\Theta$;
7. the prior weights of the states of gene $k$ are nonnegative and sum to $1$, and the posterior weights are the [posterior inclusion probabilities](pip.md) of the states for these prior weights and the Bayes factors $1$ for "no eQTN" and $\mathrm{BF}_{jk}$ for SNP $j$; moreover $P(j \mid Y_k) = (1 - \Pi_0)\, \pi_{jk}\, \mathrm{BF}_{jk} / R_k(\theta)$, and the posterior weight of "no eQTN" is $\Pi_0 / R_k(\theta)$;
8. if $\mathrm{BF}_{jk} = \mathrm{BF}_{j'k}$, then $\eta_{jk} \le \eta_{j'k}$ implies $P(j \mid Y_k) \le P(j' \mid Y_k)$, and, when $\Pi_0 < 1$, $\eta_{jk} < \eta_{j'k}$ implies $P(j \mid Y_k) < P(j' \mid Y_k)$;
9. if $\Pi_0 = 1$, then $P(j \mid Y_k) = 0$.

## Remarks

**The source's claims beyond the statement above.** Veyrieras et al., Methods, "The Hierarchical Model": in the hierarchical model, crucially, the probability $\pi_{jk}$ that SNP $j$ is an eQTN may depend on where SNP $j$ lies relative to one anchor point or several, and on further annotations that are relevant (see Text S1). Results, "A Hierarchical Model of eQTLs in the cis-Candidate Region": by pooling over all genes what is learned about how signals are distributed, the hierarchical model can better weight which SNPs of a given gene are the likeliest eQTNs. For instance, take a hypothetical gene with two expression-associated SNPs in perfect LD ($r^2 = 1$), one lying very near the TSS and the other 30 kb upstream: a p-value analysis would give each SNP a weight of 50%, whereas the hierarchical model gives less weight to the upstream SNP, because the data as a whole show eQTNs to be far more common near the TSS, which suggests that the SNP close to the TSS is much the likelier source of the signal.

## Sources

- J.-B. Veyrieras, S. Kudaravalli, S. Y. Kim, E. T. Dermitzakis, Y. Gilad, M. Stephens and J. K. Pritchard, *High-resolution mapping of expression-QTLs yields insight into human gene regulation*, PLoS Genet. 4 (2008), e1000214, <https://doi.org/10.1371/journal.pgen.1000214>, PMCID PMC2556086, Methods, "Hierarchical Model": Eq. (2) (Bayesian regression model), Eq. (3) (Bayes factor), Eqs. (4)–(5) (zero-or-one eQTN mixture), Eqs. (6)–(7) (annotation-dependent logistic prior) and Eqs. (8)–(10) (likelihood and its maximization), and "Posterior Probabilities", Eq. (12); Results, "A Hierarchical Model of eQTLs in the cis-Candidate Region". The displayed formulas are written out from the verbal definitions there.
