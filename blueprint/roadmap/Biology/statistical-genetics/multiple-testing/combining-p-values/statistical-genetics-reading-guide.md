# Combining dependent p-values is not false-discovery control

A set test may combine several p-values for the same global null. For a merging rule valid under arbitrary dependence, the combined p-value must be super-uniform at each nominal level for every permitted joint law. Ordinary averaging does not automatically give this guarantee. Multiplicative calibration for generalized means and the Bonferroni minimum illustrate the cost of a worst-case statement.

The Cauchy combination statistic instead takes a weighted sum of transformed marginal p-values. Under the conditions of Liu and Xie, the ratio of its upper tail to a standard Cauchy tail tends to one at extreme thresholds. Tail equivalence is not exact calibration at every threshold. Neither claim is a guarantee on the fraction of false discoveries in a collection of rejected hypotheses; Storey’s positive false discovery rate answers that different question.

## Depends on

- [p-value merging functions](p-value-merging-function.md)
- [Critical region for Kolmogorov means of p-values](critical-region-for-kolmogorov-means-of-p-values.md)
- [Merging by power means is asymptotically precise](merging-by-power-means-is-asymptotically-precise.md)
- [Precision criterion for scaled power means](precision-criterion-for-scaled-power-means.md)
- [Precise power-mean merging functions for r ≥ 1](precise-power-mean-merging-functions-for-r-1.md)
- [Harmonic-mean and Bonferroni merging functions](harmonic-mean-and-bonferroni-merging.md)

## Sources

- [Cauchy Combination Test: A Powerful Test With Analytic p -Value Calculation Under Arbitrary Dependency Structures](<https://doi.org/10.1080/01621459.2018.1554485>), Section 2 (Null distribution), Equation (1) for $T$, Theorem 1 and the equivalent statement $\lim_{\alpha\to0}s_\alpha/\alpha=1$, with Equation (3) for the p-value. Cauchy combination statistic and tail approximation.
- [A Direct Approach to False Discovery Rates](<https://doi.org/10.1111/1467-9868.00346>), abstract (fix the rejection region and estimate its error rate; pFDR and the q-value). Positive false discovery rate for a rejection region.
- [mBAT-combo: A more powerful test to detect gene-trait associations from GWAS data](<https://doi.org/10.1016/j.ajhg.2022.12.006>), abstract (set-based tests that sum $\chi^2$ statistics ignore effect directions and lose power under masking effects, i.e. negative products of effects and LD correlation). Set testing by combining complementary association signals.

## Reading list

These 100 publications are ordered by year. A link to a mathematical article identifies a related result; the other citations are not additional graph nodes or proof dependencies.

### 2002

- [A Direct Approach to False Discovery Rates](<https://doi.org/10.1111/1467-9868.00346>). *Journal of the Royal Statistical Society Series B (Statistical Methodology)*. Cited on the roadmap: [Conjunction test for shared genetic association](../../association-tests/bayesian-rare-variant-detection/rare-variant-admixture-family-and-liability-tests/conjunction-test-for-shared-genetic-association.md).

### 2008

- [On the analysis of copy‐number variations in genome‐wide association studies: a translation of the family‐based association test](<https://doi.org/10.1002/gepi.20302>). *Genetic Epidemiology*.

### 2010

- [A variational Bayes algorithm for fast and accurate multiple locus genome-wide association analysis](<https://doi.org/10.1186/1471-2105-11-58>). *BMC Bioinformatics*.
- [A Bayesian Framework to Account for Complex Non-Genetic Factors in Gene Expression Levels Greatly Increases Power in eQTL Studies](<https://doi.org/10.1371/journal.pcbi.1000770>). *PLoS Computational Biology*. Cited on the roadmap: [VBQTL joint model of genetic, known and hidden factors](../../mixed-models-and-correction-for-confounding/hidden-factor-models-for-expression/vbqtl-joint-expression-model.md).
- [Robust relationship inference in genome-wide association studies](<https://doi.org/10.1093/bioinformatics/btq559>). *Bioinformatics*. Cited on the roadmap: [KING-robust kinship estimator](../../../quantitative-genetics/genomic-relationship-matrices/king-robust-kinship-estimator.md).
- [A Novel Adaptive Method for the Analysis of Next-Generation Sequencing Data to Detect Complex Trait Associations with Rare Variants Due to Gene Main Effects and Interactions](<https://doi.org/10.1371/journal.pgen.1001156>). *PLoS Genetics*.

### 2011

- [Testing for an Unusual Distribution of Rare Variants](<https://doi.org/10.1371/journal.pgen.1001322>). *PLoS Genetics*. Cited on the roadmap: [C-alpha test for rare-variant overdispersion](../../association-tests/bayesian-rare-variant-detection/rare-variant-admixture-family-and-liability-tests/c-alpha-test-for-rare-variant-overdispersion.md).
- [Enhanced Statistical Tests for GWAS in Admixed Populations: Assessment using African Americans from CARe and a Breast Cancer Consortium](<https://doi.org/10.1371/journal.pgen.1001371>). *PLoS Genetics*. Cited on the roadmap: [Case-only admixture association](../../association-tests/bayesian-rare-variant-detection/rare-variant-admixture-family-and-liability-tests/snp-and-admixture-association/case-only-admixture-association.md).
- [Gene-Based Tests of Association](<https://doi.org/10.1371/journal.pgen.1002177>). *PLoS Genetics*.
- [Bayesian variable selection regression for genome-wide association studies and other large-scale problems](<https://doi.org/10.1214/11-aoas455>). *The Annals of Applied Statistics*.

### 2012

- [Interpreting Meta-Analyses of Genome-Wide Association Studies](<https://doi.org/10.1371/journal.pgen.1002555>). *PLoS Genetics*.
- [Statistical colocalization of monocyte gene expression and genetic risk variants for type 1 diabetes](<https://doi.org/10.1093/hmg/dds098>). *Human Molecular Genetics*.
- [Genome-wide association mapping including phenotypes from relatives without genotypes](<https://doi.org/10.1017/s0016672312000274>). *Genetics Research*.
- [Optimal tests for rare variant effects in sequencing association studies](<https://doi.org/10.1093/biostatistics/kxs014>). *Biostatistics*.
- [Detecting Rare Variant Effects Using Extreme Phenotype Sampling in Sequencing Association Studies](<https://doi.org/10.1002/gepi.21699>). *Genetic Epidemiology*.

### 2013

- [A Unified Mixed‐Effects Model for Rare‐Variant Association in Sequencing Studies](<https://doi.org/10.1002/gepi.21717>). *Genetic Epidemiology*.
- [Adjusted Sequence Kernel Association Test for Rare Variants Controlling for Cryptic and Family Relatedness](<https://doi.org/10.1002/gepi.21725>). *Genetic Epidemiology*.
- [Power and sample size calculations for Mendelian randomization studies using one genetic instrument](<https://doi.org/10.1093/ije/dyt110>). *International Journal of Epidemiology*.
- [Integrated Model of De Novo and Inherited Genetic Variants Yields Greater Power to Identify Risk Genes](<https://doi.org/10.1371/journal.pgen.1003671>). *PLoS Genetics*. Cited on the roadmap: [Empirical-Bayes Bayes factor for rare-variant association](../../association-tests/bayesian-rare-variant-detection/rare-variant-admixture-family-and-liability-tests/transmission-and-de-novo-association/empirical-bayes-bayes-factor-for-rare-variants.md).
- [GEE‐Based SNP Set Association Test for Continuous and Discrete Traits in Family‐Based Association Studies](<https://doi.org/10.1002/gepi.21763>). *Genetic Epidemiology*.
- [Bayesian model selection in complex linear systems, as illustrated in genetic association studies](<https://doi.org/10.1111/biom.12112>). *Biometrics*. Cited on the roadmap: [Analytic Bayes factor for simultaneous multivariate linear regressions](../../association-tests/bayesian-rare-variant-detection/multiple-testing-and-bayesian-inference-for-genetic-data/bayes-factors-for-systems-of-multivariate-regressions/analytic-bayes-factor-for-simultaneous-multivariate-linear-regressions.md).

### 2014

- [Sequence Kernel Association Test for Survival Traits](<https://doi.org/10.1002/gepi.21791>). *Genetic Epidemiology*.
- [Efficient multivariate linear mixed model algorithms for genome-wide association studies](<https://doi.org/10.1038/nmeth.2848>). *Nature Methods*.
- [Identifying Causal Variants at Loci with Multiple Signals of Association](<https://doi.org/10.1534/genetics.114.167908>). *Genetics*.
- [A SUPER Powerful Method for Genome Wide Association Study](<https://doi.org/10.1371/journal.pone.0107684>). *PLoS ONE*.

### 2015

- [A Pleiotropy-Informed Bayesian False Discovery Rate Adapted to a Shared Control Design Finds New Disease Associations From GWAS Summary Statistics](<https://doi.org/10.1371/journal.pgen.1004926>). *PLoS Genetics*.
- [Using published data in Mendelian randomization: a blueprint for efficient identification of causal risk factors](<https://doi.org/10.1007/s10654-015-0011-z>). *European Journal of Epidemiology*. Cited on the roadmap: [Likelihood-based summary-data Mendelian randomization with correlated variants](../../mendelian-randomization/likelihood-based-summary-data-mr-with-correlated-variants.md).
- [Mendelian randomization with invalid instruments: effect estimation and bias detection through Egger regression](<https://doi.org/10.1093/ije/dyv080>). *International Journal of Epidemiology*.
- [Test for Rare Variants by Environment Interactions in Sequencing Association Studies](<https://doi.org/10.1111/biom.12368>). *Biometrics*.
- [Combining information on multiple instrumental variables in Mendelian randomization: comparison of allele score and summarized data methods](<https://doi.org/10.1002/sim.6835>). *Statistics in Medicine*.

### 2016

- [Improving power and accuracy of genome-wide association studies via a multi-locus mixed linear model methodology](<https://doi.org/10.1038/srep19444>). *Scientific Reports*.
- [Iterative Usage of Fixed and Random Effect Models for Powerful and Efficient Genome-Wide Association Studies](<https://doi.org/10.1371/journal.pgen.1005767>). *PLoS Genetics*. Cited on the roadmap: [FarmCPU: alternating fixed- and random-effect models for association testing](../../association-tests/two-stage-genome-wide-association-designs/genome-wide-scans-meta-analysis-and-multiple-testing/farmcpu-alternating-fixed-and-random-effect-models.md).
- [Control for Population Structure and Relatedness for Binary Traits in Genetic Association Studies via Logistic Mixed Models](<https://doi.org/10.1016/j.ajhg.2016.02.012>). *The American Journal of Human Genetics*.
- [Consistent Estimation in Mendelian Randomization with Some Invalid Instruments Using a Weighted Median Estimator](<https://doi.org/10.1002/gepi.21965>). *Genetic Epidemiology*. Cited on the roadmap: [Simple median Mendelian randomization estimator](../../mendelian-randomization/simple-median-mr-estimator.md).
- [Transethnic Genetic-Correlation Estimates from Summary Statistics](<https://doi.org/10.1016/j.ajhg.2016.05.001>). *The American Journal of Human Genetics*.
- [On high-dimensional misspecified mixed model analysis in genome-wide association study](<https://doi.org/10.1214/15-aos1421>). *The Annals of Statistics*.
- [Bias due to participant overlap in two‐sample Mendelian randomization](<https://doi.org/10.1002/gepi.21998>). *Genetic Epidemiology*.
- [Improved methods for multi-trait fine mapping of pleiotropic risk loci](<https://doi.org/10.1093/bioinformatics/btw615>). *Bioinformatics*.

### 2017

- [Controlling bias and inflation in epigenome- and transcriptome-wide association studies using the empirical null distribution](<https://doi.org/10.1186/s13059-016-1131-9>). *Genome biology*.
- [Iterative sure independence screening EM-Bayesian LASSO algorithm for multi-locus genome-wide association studies](<https://doi.org/10.1371/journal.pcbi.1005357>). *PLoS Computational Biology*. Cited on the roadmap: [EM algorithm for the multi-locus Bayesian LASSO mixed model](../../association-tests/multi-locus-gwas-by-screening-and-em-bayesian-lasso/em-algorithm-for-the-bayesian-lasso-mixed-model.md).
- [Methodological implementation of mixed linear models in multi-locus genome-wide association studies](<https://doi.org/10.1093/bib/bbw145>). *Briefings in Bioinformatics*.
- [Integrating molecular QTL data into genome-wide genetic association analysis: Probabilistic assessment of enrichment and colocalization](<https://doi.org/10.1371/journal.pgen.1006646>). *PLoS Genetics*.
- [pLARmEB: integration of least angle regression with empirical Bayes for multilocus genome-wide association studies](<https://doi.org/10.1038/hdy.2017.8>). *Heredity*.
- [Phenome-wide heritability analysis of the UK Biobank](<https://doi.org/10.1371/journal.pgen.1006711>). *PLoS Genetics*.
- [Polygenic scores via penalized regression on summary statistics](<https://doi.org/10.1002/gepi.22050>). *Genetic Epidemiology*. Cited on the roadmap: [lassosum: the LASSO from summary statistics with a shrunk reference LD matrix](../../genomic-prediction-from-summary-statistics/lassosum-summary-statistic-lasso.md).
- [Leveraging functional annotations in genetic risk prediction for human complex diseases](<https://doi.org/10.1371/journal.pcbi.1005589>). *PLoS Computational Biology*. Cited on the roadmap: [Block-conditional likelihood of marginal association effects](../../annotation-informed-polygenic-risk-prediction/block-conditional-likelihood-of-marginal-effects.md).
- [Multiple Phenotype Association Tests Using Summary Statistics in Genome-wide Association Studies](<https://doi.org/10.1111/biom.12735>). *Biometrics*.
- [Robust inference in summary data Mendelian randomization via the zero modal pleiotropy assumption](<https://doi.org/10.1093/ije/dyx102>). *International Journal of Epidemiology*. Cited on the roadmap: [Mode-based estimate of a causal effect](../../mendelian-randomization/mode-based-estimate.md).
- [Bayesian large-scale multiple regression with summary statistics from genome-wide association studies](<https://doi.org/10.1214/17-aoas1046>). *The Annals of Applied Statistics*.
- [A unified framework for variance component estimation with summary statistics in genome-wide association studies](<https://doi.org/10.1214/17-aoas1052>). *The Annals of Applied Statistics*. Cited on the roadmap: [MINQUE variance components from summary statistics](../../greml-and-haseman-elston-estimation-of-snp-herit/minque-variance-components-from-summary-statistics.md).

### 2018

- [Multi-trait analysis of genome-wide association summary statistics using MTAG](<https://doi.org/10.1038/s41588-017-0009-4>). *Nature Genetics*.
- [Statistical properties of simple random-effects models for genetic heritability](<https://doi.org/10.1214/17-ejs1386>). *Electronic Journal of Statistics*.
- [Causal associations between risk factors and common diseases inferred from GWAS summary data](<https://doi.org/10.1038/s41467-017-02317-2>). *Nature Communications*. Cited on the roadmap: [HEIDI-outlier test for pleiotropic instruments](../../mendelian-randomization/heidi-outlier-test-for-pleiotropic-instruments.md).
- [A Bayesian framework for multiple trait colocalization from summary association statistics](<https://doi.org/10.1093/bioinformatics/bty147>). *Bioinformatics*.
- [Heritability enrichment of specifically expressed genes identifies disease-relevant tissues and cell types](<https://doi.org/10.1038/s41588-018-0081-4>). *Nature Genetics*.
- [Transcriptome‐wide association studies accounting for colocalization using Egger regression](<https://doi.org/10.1002/gepi.22131>). *Genetic Epidemiology*.
- [Interpretation and Potential Biases of Mendelian Randomization Estimates With Time-Varying Exposures](<https://doi.org/10.1093/aje/kwy204>). *American Journal of Epidemiology*.
- [SumHer better estimates the SNP heritability of complex traits from summary statistics](<https://doi.org/10.1038/s41588-018-0279-5>). *Nature Genetics*.

### 2019

- [Integrating predicted transcriptome from multiple tissues improves association detection](<https://doi.org/10.1371/journal.pgen.1007889>). *PLoS Genetics*. Cited on the roadmap: [Summary-MultiXcan chi-square test from single-tissue Z-scores](../../ld-score-regression-and-summary-statistics/imputation-of-association-summary-statistics/multi-tissue-transcriptome-association/summary-multixcan-chi-square-test.md).
- [A statistical framework for cross-tissue transcriptome-wide association analysis](<https://doi.org/10.1038/s41588-019-0345-7>). *Nature Genetics*. Cited on the roadmap: [Sparse group-lasso cross-tissue expression imputation](../../ld-score-regression-and-summary-statistics/imputation-of-association-summary-statistics/cross-tissue-transcriptome-wide-association/sparse-group-lasso-cross-tissue-expression-imputation.md).
- [Cauchy Combination Test: A Powerful Test With Analytic p -Value Calculation Under Arbitrary Dependency Structures](<https://doi.org/10.1080/01621459.2018.1554485>). *Journal of the American Statistical Association*. Cited on the roadmap: [mBAT-combo: Cauchy combination of set-based p-values](../../association-tests/skat-variance-component-test/mixed-model-set-based-and-ehr-association-tests/mbat-combo-cauchy-combination.md).
- [Mendelian randomization analysis using mixture models for robust and efficient estimation of causal effects](<https://doi.org/10.1038/s41467-019-09432-2>). *Nature Communications*. Cited on the roadmap: [MRMix normal-mixture Mendelian randomization estimator](../../mendelian-randomization/mrmix-normal-mixture-estimator.md).
- [Powerful three-sample genome-wide design and robust statistical inference in summary-data Mendelian randomization](<https://doi.org/10.1093/ije/dyz142>). *International Journal of Epidemiology*.
- [Robust methods in Mendelian randomization via penalization of heterogeneous causal estimates](<https://doi.org/10.1371/journal.pone.0222362>). *PLoS ONE*.
- [Improved polygenic prediction by Bayesian multiple regression on summary statistics](<https://doi.org/10.1038/s41467-019-12653-0>). *Nature Communications*. Cited on the roadmap: [Right-hand-side updating Gibbs sampler from summary statistics](../../genomic-prediction-from-summary-statistics/right-hand-side-updating-gibbs-sampler-from-summary-statistics.md).
- [Making the Most of Clumping and Thresholding for Polygenic Scores](<https://doi.org/10.1016/j.ajhg.2019.11.001>). *The American Journal of Human Genetics*.

### 2020

- [Selecting likely causal risk factors from high-throughput experiments using multivariable Mendelian randomization](<https://doi.org/10.1038/s41467-019-13870-3>). *Nature Communications*. Cited on the roadmap: [MR-BMA: Bayesian model averaging for multivariable Mendelian randomization](../../mendelian-randomization/mr-bma-bayesian-model-averaging-for-multivariable-mr.md).
- [A robust and efficient method for Mendelian randomization with hundreds of genetic variants](<https://doi.org/10.1038/s41467-019-14156-4>). *Nature Communications*. Cited on the roadmap: [Contamination mixture estimator for Mendelian randomization](../../mendelian-randomization/contamination-mixture-mr-estimator.md).
- [Improving the coverage of credible sets in Bayesian genetic fine-mapping](<https://doi.org/10.1371/journal.pcbi.1007829>). *PLoS Computational Biology*.
- [Mendelian randomization accounting for correlated and uncorrelated pleiotropic effects using genome-wide summary statistics](<https://doi.org/10.1038/s41588-020-0631-4>). *Nature Genetics*. Cited on the roadmap: [CAUSE marginal likelihood as a bivariate normal scale mixture](../../mendelian-randomization/cause-marginal-likelihood.md).
- [On Negative Heritability and Negative Estimates of Heritability](<https://doi.org/10.1534/genetics.120.303161>). *Genetics*. Cited on the roadmap: [Bias from truncating or discarding negative heritability estimates](../../greml-and-haseman-elston-estimation-of-snp-herit/truncation-bias-of-nonnegative-heritability-estimates.md).
- [Statistical inference in two-sample summary-data Mendelian randomization using robust adjusted profile score](<https://doi.org/10.1214/19-aos1866>). *The Annals of Statistics*. Cited on the roadmap: [Adjusted profile score for Mendelian randomization with systematic pleiotropy](../../mendelian-randomization/mr-raps-adjusted-profile-score.md).
- [Testing and controlling for horizontal pleiotropy with probabilistic Mendelian randomization in transcriptome-wide association studies](<https://doi.org/10.1038/s41467-020-17668-6>). *Nature Communications*.
- [Theoretical and empirical quantification of the accuracy of polygenic scores in ancestry divergent populations](<https://doi.org/10.1038/s41467-020-17719-y>). *Nature Communications*. Cited on the roadmap: [Relative accuracy of a polygenic score across ancestries](../../genomic-prediction-from-summary-statistics/relative-accuracy-of-a-polygenic-score-across-ancestries.md).
- [Bayesian Genome-wide TWAS Method to Leverage both cis- and trans-eQTL Information through Summary Statistics](<https://doi.org/10.1016/j.ajhg.2020.08.022>). *The American Journal of Human Genetics*. Cited on the roadmap: [Bayesian genetically regulated expression with cis- and trans-eQTL spike-and-slab priors](../../transcriptome-wide-association-studies/bayesian-genetically-regulated-expression.md).
- [PLEIO: a method to map and interpret pleiotropic loci with GWAS summary statistics](<https://doi.org/10.1016/j.ajhg.2020.11.017>). *The American Journal of Human Genetics*. Cited on the roadmap: [PLEIO variance-component model for multi-trait summary statistics](../../ld-score-regression-and-summary-statistics/pleiotropy-variance-component-test/pleio-variance-component-model.md).

### 2021

- [A fast and efficient colocalization algorithm for identifying shared genetic risk factors across multiple traits](<https://doi.org/10.1038/s41467-020-20885-8>). *Nature Communications*.
- [Population-specific causal disease effect sizes in functionally important regions impacted by selection](<https://doi.org/10.1038/s41467-021-21286-1>). *Nature Communications*. Cited on the roadmap: [Trans-ethnic LD score regression of z-score products](../../ld-score-regression-and-summary-statistics/stratified-ld-score-regression/stratified-trans-ethnic-genetic-correlation/trans-ethnic-ld-score-regression-of-z-score-products.md).
- [On Genetic Correlation Estimation With Summary Statistics From Genome-Wide Association Studies](<https://doi.org/10.1080/01621459.2021.1906684>). *Journal of the American Statistical Association*. Cited on the roadmap: [Overlapping-sample bias of cross-trait polygenic-score genetic correlation](../../genomic-prediction-from-summary-statistics/genetic-correlation-from-gwas-summary-statistics/overlapping-sample-bias-of-cross-trait-polygenic-scores.md).
- [Multitrait transcriptome‐wide association study (TWAS) tests](<https://doi.org/10.1002/gepi.22391>). *Genetic Epidemiology*.
- [Constrained maximum likelihood-based Mendelian randomization robust to both correlated and uncorrelated pleiotropic effects](<https://doi.org/10.1016/j.ajhg.2021.05.014>). *The American Journal of Human Genetics*. Cited on the roadmap: [Constrained maximum-likelihood Mendelian randomization (cML-MR)](../../mendelian-randomization/constrained-maximum-likelihood-mr-estimator.md).
- [The GENIUS Approach to Robust Mendelian Randomization Inference](<https://doi.org/10.1214/20-sts802>). *Statistical Science*.
- [Debiased inverse-variance weighted estimator in two-sample summary-data Mendelian randomization](<https://doi.org/10.1214/20-aos2027>). *The Annals of Statistics*.
- [Pleiotropy robust methods for multivariable Mendelian randomization](<https://doi.org/10.1002/sim.9156>). *Statistics in Medicine*. Cited on the roadmap: [MVMR-Median: least absolute deviations Mendelian randomization](../../mendelian-randomization/multivariable-mr-median-lad.md).
- [Combining the strengths of inverse-variance weighting and Egger regression in Mendelian randomization using a mixture of regressions model](<https://doi.org/10.1371/journal.pgen.1009922>). *PLoS Genetics*.
- [Fast estimation of genetic correlation for biobank-scale data](<https://doi.org/10.1016/j.ajhg.2021.11.015>). *The American Journal of Human Genetics*.
- [Simultaneous estimation of bi-directional causal effects and heritable confounding from GWAS summary statistics](<https://doi.org/10.1038/s41467-021-26970-w>). *Nature Communications*.
- [Large uncertainty in individual polygenic risk score estimation impacts PRS-based risk stratification](<https://doi.org/10.1038/s41588-021-00961-5>). *Nature Genetics*.

### 2022

- [Assortative mating biases marker-based heritability estimators](<https://doi.org/10.1038/s41467-022-28294-9>). *Nature Communications*.
- [Improving polygenic prediction in ancestrally diverse populations](<https://doi.org/10.1038/s41588-022-01054-7>). *Nature Genetics*. Cited on the roadmap: [PRS-CSx: coupled continuous shrinkage prior for cross-population polygenic prediction](../../genomic-prediction-from-summary-statistics/prs-csx-coupled-continuous-shrinkage-prior.md).
- [Comparing heritability estimators under alternative structures of linkage disequilibrium](<https://doi.org/10.1093/g3journal/jkac134>). *G3 Genes Genomes Genetics*.
- [Mendelian randomization for causal inference accounting for pleiotropy and sample structure using genome-wide summary statistics](<https://doi.org/10.1073/pnas.2106858119>). *Proceedings of the National Academy of Sciences*.
- [Identifying and correcting for misspecifications in GWAS summary statistics and polygenic scores](<https://doi.org/10.1016/j.xhgg.2022.100136>). *Human Genetics and Genomics Advances*.
- [SAIGE-GENE+ improves the efficiency and accuracy of set-based rare variant association tests](<https://doi.org/10.1038/s41588-022-01178-w>). *Nature Genetics*. Cited on the roadmap: [Collapsing ultra-rare variants in set-based tests](../../association-tests/bayesian-rare-variant-detection/rare-variant-admixture-family-and-liability-tests/collapsing-ultra-rare-variants/collapsed-pseudo-marker.md).

### 2023

- [mBAT-combo: A more powerful test to detect gene-trait associations from GWAS data](<https://doi.org/10.1016/j.ajhg.2022.12.006>). *The American Journal of Human Genetics*. Cited on the roadmap: [Quadratic-form set tests from GWAS summary statistics: fastBAT and mBAT](../../association-tests/skat-variance-component-test/mixed-model-set-based-and-ehr-association-tests/mbat-and-fastbat-set-based-tests.md).
- [Robust multivariable Mendelian randomization based on constrained maximum likelihood](<https://doi.org/10.1016/j.ajhg.2023.02.014>). *The American Journal of Human Genetics*. Cited on the roadmap: [Identifiability of multivariable Mendelian randomization under a plurality rule](../../mendelian-randomization/multivariable-mr-plurality-identifiability.md).
- [On the interpretation of transcriptome-wide association studies](<https://doi.org/10.1371/journal.pgen.1010921>). *PLoS Genetics*.

### 2024

- [High-Dimensional Asymptotic Behavior of Inference Based on Gwas Summary Statistics](<https://doi.org/10.5705/ss.202021.0060>). *Statistica Sinica*.
- [Discovering non-additive heritability using additive GWAS summary statistics](<https://doi.org/10.7554/elife.90459>). *eLife*.
- [Finemap-MiXeR: A variational Bayesian approach for genetic finemapping](<https://doi.org/10.1371/journal.pgen.1011372>). *PLoS Genetics*.
