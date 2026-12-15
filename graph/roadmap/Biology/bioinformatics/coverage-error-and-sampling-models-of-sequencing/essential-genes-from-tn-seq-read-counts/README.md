# Essential genes from Tn-Seq read counts

The FiTnEss model of B. E. Poulsen, R. Yang, A. E. Clatworthy et al., "Defining the core essential genome of *Pseudomonas aeruginosa*", Proceedings of the National Academy of Sciences USA 116 (2019), 10072–10080, [doi:10.1073/pnas.1900570116](https://doi.org/10.1073/pnas.1900570116) (PMC6525520), with its SI Appendix: the null law of the read total of a nonessential gene with a given number of TA insertion sites, lower-tail p-values of the genes' totals under it, and essential calls after a multiple-testing adjustment in two replicates.

The source's claims beyond the statements below. Of the transposon, the Results say: "We also tested a subset for their ability to be efficiently mutagenized by the Himar1-derived transposon MAR2xT7 (23–25)." ("Transposon Mutagenesis, Sequencing, and Mapping of Transposon Insertions."); its reference 23 is D. J. Lampe, T. E. Grant and H. M. Robertson, "Factors affecting transposition of the Himar1 mariner transposon in vitro", Genetics 149 (1998), 179–187. The SI Appendix states the mixing law as "$p_g^{-1} \sim \mathit{Lognormal}(\mu, \sigma)$" (Eq. (1), "A model for non-essential genes"), and the Results name its parameters "μ (the mean fitness for nonessential genes, as reflected in the mean reads per TA site in a gene) and σ (the variance of the fitness for nonessential genes)" ("FiTnEss: A Statistical Model to Identify Essential Genes"). The SI Appendix says: "Assuming a lognormal distribution of $1/p_g$, the model only requires two parameters, the mean and variance of this distribution, to be determined from the data." ("A model for non-essential genes"). The source gives no formula for the lognormal law, so it does not fix whether μ and σ are the mean and variance of $1/p_g$, as these passages describe them, or the parameters of its logarithm that the notation usually denotes. Of the site counts, the SI Appendix says: "We posited that the distribution of the number of reads at any TA site in a gene (the gene-specific distribution) is geometric with probability $p_g$, and that the expected number of reads ($1/p_g$) is only a function of the fitness of the bacteria when the gene function is lost." (same section). A geometric law with mean $1/p_g$ counts the trials up to the first success, on $\{1, 2, \dots\}$; the pages below count the failures before it, on $\{0, 1, \dots\}$, with mean $(1 - p_g)/p_g$. The SI Appendix adds: "A possible interpretation of this model is that there is a distribution among non-essential genes of the small fitness costs of disabling them." (same section). It calls the law of a gene total "the convolution of the lognormal and the negative binomial" and writes it as (Eq. (4), same section)

$$F^*_{n_g}(n) \equiv \mathit{Prob}(n_g \le n) = \int_0^{+\infty} f_{LN}\big(\tfrac{1}{p}; \mu, \sigma\big)\, F_{NB}(n; N_{TA}, p)\, d\big(\tfrac{1}{p}\big),$$

"where $f_{LN}$ is the probability density function of the lognormal distribution and $F_{NB}$ the negative binomial cumulative distribution function". On the range $1/p < 1$ of that integral, see [The cap binds under a lognormal law](log-normal-measure-site-success-prob-eq.md).

Of the fit, Materials and Methods say: "For each Tn-Seq dataset, a lognormal − negative binomial distribution was conservatively fit using genes with a median number of TA sites and the top 75% of reads per gene (nonessential genes) to identify parameters (μ,σ)." ("Determining Essential Genes from Tn-Seq Data Using FiTnEss"). The Results say: "We take only genes from the extreme right side of the distribution (top 75% of genes with the most reads, with 10 TA sites)." ("FiTnEss: A Statistical Model to Identify Essential Genes"). The SI Appendix says: "Model parameters are fitted by minimizing the distance between an expected distribution (given the parameters), and an empirical one." and "The parameters used for the results in this paper are based on fitting the distributions at $N_{TA} = 10$." ("Fitting model parameters", with Eqs. (5)–(6)). Of the null, Materials and Methods say: "Background distributions for these categories were obtained from numerical sampling of the theoretical distribution." ("Determining Essential Genes from Tn-Seq Data Using FiTnEss").

Of the data behind the model, the SI Appendix says, of the dataset it takes as its example (strain PA14 in LB medium): "The distribution of $n_g/N_{TA}$ across all genes in this dataset appears bimodal, with essential genes presumably on the far left and the bulk of the distribution (on the right) representing non-essential genes (Fig. S3A)." ("Motivation behind the model"). Of the model's agreement with data, the Results say: "The distribution of nonessential genes can be well fit by a model in which the read counts at TA sites in a gene follow a geometric distribution with probability pg, with 1/pg drawn from a log-normal distribution.", "This model requires one other assumption, that the fitness distribution does not depend on gene size or number of TA sites contained in a gene." and "We found that the numbers of reads at randomly sampled TA sites were independent of the numbers of TA sites in a gene (SI Appendix, Fig. S3D), confirming the validity of our assumption." ("FiTnEss: A Statistical Model to Identify Essential Genes"). The SI Appendix says: "Given the fitted parameters of the model, a specific dependence of the distribution of $n_g$ (and $n_g/N_{TA}$) on the number of TA sites was predicted, which agrees well with the actual data (red curves in Fig. S3B)." ("A model for non-essential genes"). These are comparisons with data, not proofs.

Of the error rates, the SI Appendix says: "In our analysis, we used Holm-Bonferroni method with type I error rate $\alpha = 0.05$, indicating that we have only 5% chance of obtaining even a single false positive call in the dataset." and "we used Benjamini-Hochberg procedure, which is a less strict approach controlling for false-discovery rate." ("Calling essential genes"). The Results say: "Virtually all maximal stringency calls are expected to be true essential genes, while among the high-stringency set, a small number of false-positive predictions are expected." ("FiTnEss: A Statistical Model to Identify Essential Genes"). The source proves neither rate. [Family-wise error of the maximal-stringency calls](measure-essential-calls-holm-rejections.md) gives the Holm bound when the first replicate's totals of the nonessential genes follow the null laws exactly, and [Benjamini–Hochberg FDR control for super-uniform nulls](../../../../Probability/hypothesis-testing/benjamini-hochberg-procedure/integral-false-discovery-proportion-bh-r-2.md) assumes independent p-values; the source verifies neither condition for its fitted parameters, sampled backgrounds and genes.

Of its results, the Results say: "To validate FiTnEss’s approach to predicting gene essentiality, we compared its predictions with actual viability and growth measurements for a set of PA14 mutants in which we cleanly deleted particular genes of interest." ("Validating FiTnEss Using Strain PA14."), and the Abstract: "We used transposon insertion sequencing (Tn-Seq) to define essential genes in nine strains of *Pseudomonas aeruginosa* on five different media and developed a statistical model, *FiTnEss*, to classify genes as essential versus nonessential across all strain–medium combinations. We defined a set of 321 core essential genes, representing 6.6% of the genome."

## The capped per-site success probability

- [Capped per-site success probability](site-success-prob.md)
- [Site Success Prob pos](site-success-prob-pos.md)
- [Site Success Prob le one](site-success-prob-le-one.md)
- [Site Success Prob of one le](site-success-prob-of-one-le.md)
- [Site Success Prob eq one iff](site-success-prob-eq-one-iff.md)
- [Continuous site Success Prob](continuous-site-success-prob.md)
- [The cap binds under a lognormal law](log-normal-measure-site-success-prob-eq.md)

## Negative binomial masses at a capped parameter

- [Neg Binomial PMF site Success Prob nonneg](neg-binomial-pmf-site-success-prob-nonne.md)

## The null law of a gene total

- [Null mass of a gene total](null-pmf.md)
- [Null law of a gene total](null-law.md)
- [Null PMF nonneg](null-pmf-nonneg.md)
- [Has Sum null PMF](has-sum-null-pmf.md)
- [Null Law singleton](null-law-singleton.md)
- [Null Law real singleton](null-law-real-singleton.md)
- [No sites, no reads](null-law-zero-sites.md)
- [No fitness variation](null-pmf-dirac.md)
- [The cap is invisible above one](null-pmf-eq-of-ae-one-le.md)
- [Null CDF](lower-tail-null-law.md)
- [Null mass of zero reads](null-pmf-zero.md)
- [Floor of every p-value](null-pmf-zero-le-lower-tail.md)
- [Null PMF zero pos](null-pmf-zero-pos.md)
- [More sites, smaller floor](antitone-null-pmf-zero.md)

## The hierarchical model

- [The FiTnEss hierarchical model of a gene](is-site-count-model.md)
- [Given the inverse fitness, the gene total is negative binomial](measure-inverse-fitness-mem-sum-site-cou.md)
- [The gene total has the null law](has-law-sum-site-count.md)
- [The inverse fitness has the mixing law](has-law-inverse-fitness.md)

## P-values and essential calls

- [Gene p-values](gene-pvalues.md)
- [Essential calls in both replicates](essential-calls.md)
- [Few sites, no Holm call](not-mem-essential-calls-holm-rejections.md)
- [Few sites, no Benjamini–Hochberg call](not-mem-essential-calls-bh-rejections.md)
- [Family-wise error of the maximal-stringency calls](measure-essential-calls-holm-rejections.md)
