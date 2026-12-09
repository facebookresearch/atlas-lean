# Pedigree expectations, realized sharing and marker covariance

A pedigree supplies an expected relationship. The proportion of the genome two relatives actually share by descent varies around that expectation. Full siblings have expected sharing one half in the usual autosomal model, but linkage makes sharing indicators at nearby loci dependent. Computing the variance of a chromosome average therefore requires two-locus covariances, not merely the variance at a single locus.

For more distant relatives, many pairs may share no detectable segment even though their expected sharing is positive. A relationship matrix estimated from marker data introduces another distinction: choice of centering, scale and shrinkage changes the estimator of genetic covariance. Realized variation and estimation error are separate quantities.

## Depends on

- [Variance of genome-wide IBD sharing between full siblings](../../../statistical-genetics/greml-and-haseman-elston-estimation-of-snp-herit/variance-of-genome-wide-ibd-sharing-between-full-sibs.md)
- [Genome-wide IBD sharing between distant relatives](genome-wide-ibd-sharing-between-distant-relatives.md)
- [Realized relationship matrix scaling and Ledoit–Wolf shrinkage](../genomic-relationship-matrices/realized-relationship-matrix-scaling-and-ledoit-wolf-shrinkage.md)

## Sources

- [Assumption-Free Estimation of Heritability from Genome-Wide Identity-by-Descent Sharing between Full Siblings](<https://doi.org/10.1371/journal.pgen.0020041>), Materials and Methods, "Variance of genome-wide IBD sharing" (two-locus covariance under Haldane's map; standard deviation about 0.039 at L = 35 Morgans). Variance of autosomal sharing among full siblings.
- [Shrinkage Estimation of the Realized Relationship Matrix](<https://doi.org/10.1534/g3.112.004259>), Equations (3)-(20): the scaling $\hat A=WW^{\top}/(2\sum_k p_kq_k)$ from $\langle A_{ii}\rangle=1+f$, and the Ledoit-Wolf shrinkage intensity toward $\langle S_{ii}\rangle I$. Scaling and shrinkage of a realized relationship matrix.

## Reading list

These 100 publications are ordered by year. A link to a mathematical article identifies a related result; the other citations are not additional graph nodes or proof dependencies.

### 2002

- [Improved Confidence Intervals in Quantitative Trait Loci Mapping by Permutation Bootstrapping](<https://doi.org/10.1093/genetics/160.4.1673>). *Genetics*.

### 2003

- [Bayesian Model Choice and Search Strategies for Mapping Interacting Quantitative Trait Loci](<https://doi.org/10.1093/genetics/165.2.867>). *Genetics*.

### 2004

- [Modifying the Schwarz Bayesian Information Criterion to Locate Multiple Interacting Quantitative Trait Loci](<https://doi.org/10.1534/genetics.103.021683>). *Genetics*.
- [Epistasis of Quantitative Trait Loci Under Different Gene Action Models](<https://doi.org/10.1534/genetics.103.020016>). *Genetics*.
- [Quantitative Genetic Models for Describing Simultaneous and Recursive Relationships Between PhenotypesThis article is dedicated to Arthur B. Chapman, teacher and mentor of numerous animal breeding students and disciple and friend of Sewall Wright](<https://doi.org/10.1534/genetics.103.025734>). *Genetics*.

### 2005

- [Mapping Multiple Quantitative Trait Loci by Bayesian Classification](<https://doi.org/10.1534/genetics.104.034181>). *Genetics*.
- [Mapping Quantitative Trait Loci Using Naturally Occurring Genetic Variance Among Commercial Inbred Lines of Maize (Zea mays L.)](<https://doi.org/10.1534/genetics.104.033217>). *Genetics*.
- [Bayesian Shrinkage Estimation of Quantitative Trait Loci Parameters](<https://doi.org/10.1534/genetics.104.039354>). *Genetics*.
- [A bivariate quantitative genetic model for a linear Gaussian trait and a survival trait](<https://doi.org/10.1186/1297-9686-38-1-45>). *Genetics Selection Evolution*.

### 2006

- [Assumption-Free Estimation of Heritability from Genome-Wide Identity-by-Descent Sharing between Full Siblings](<https://doi.org/10.1371/journal.pgen.0020041>). *PLoS Genetics*. Cited on the roadmap: [Variance of genome-wide IBD sharing between full siblings](../../../statistical-genetics/greml-and-haseman-elston-estimation-of-snp-herit/variance-of-genome-wide-ibd-sharing-between-full-sibs.md).
- [Mapping Quantitative Trait Loci for Longitudinal Traits in Line Crosses](<https://doi.org/10.1534/genetics.105.054775>). *Genetics*.

### 2007

- [A Unified Model for Functional and Statistical Epistasis and Its Application in Quantitative Trait Loci Analysis](<https://doi.org/10.1534/genetics.106.067348>). *Genetics*.
- [Bayesian Mapping of Genomewide Interacting Quantitative Trait Loci for Ordinal Traits](<https://doi.org/10.1534/genetics.107.071142>). *Genetics*.

### 2008

- [Reproducing Kernel Hilbert Spaces Regression Methods for Genomic Assisted Prediction of Quantitative Traits](<https://doi.org/10.1534/genetics.107.084285>). *Genetics*.
- [Bayesian LASSO for Quantitative Trait Loci Mapping](<https://doi.org/10.1534/genetics.107.085589>). *Genetics*.
- [Newton-type methods for REML estimation in genetic analysis of quantitative traits](<https://doi.org/10.3233/jcm-2008-81-203>). *Journal of Computational Methods in Sciences and Engineering*.
- [Bayesian Quantitative Trait Loci Mapping for Multiple Traits](<https://doi.org/10.1534/genetics.108.088427>). *Genetics*.

### 2009

- [Expression Quantitative Trait Loci Mapping With Multivariate Sparse Partial Least Squares Regression](<https://doi.org/10.1534/genetics.109.100362>). *Genetics*.
- [Statistical Estimation of Correlated Genome Associations to a Quantitative Trait Network](<https://doi.org/10.1371/journal.pgen.1000587>). *PLoS Genetics*.

### 2010

- [EM algorithm for Bayesian estimation of genomic breeding values](<https://doi.org/10.1186/1471-2156-11-3>). *BMC Genetics*.
- [Genomic prediction when some animals are not genotyped](<https://doi.org/10.1186/1297-9686-42-2>). *Genetics Selection Evolution*.
- [Generalized linear model for interval mapping of quantitative trait loci](<https://doi.org/10.1007/s00122-010-1290-0>). *Theoretical and Applied Genetics*.
- [Searching for Recursive Causal Structures in Multivariate Quantitative Genetics Mixed Models](<https://doi.org/10.1534/genetics.109.112979>). *Genetics*.
- [Using the realized relationship matrix to disentangle confounding factors for the estimation of genetic variance components of complex traits](<https://doi.org/10.1186/1297-9686-42-22>). *Genetics Selection Evolution*.
- [Best Linear Unbiased Prediction of Genomic Breeding Values Using a Trait-Specific Marker-Derived Relationship Matrix](<https://doi.org/10.1371/journal.pone.0012648>). *PLoS ONE*.

### 2011

- [Robust Association Tests Under Different Genetic Models, Allowing for Binary or Quantitative Traits and Covariates](<https://doi.org/10.1007/s10519-011-9450-9>). *Behavior Genetics*.
- [Extension of the bayesian alphabet for genomic selection](<https://doi.org/10.1186/1471-2105-12-186>). *BMC Bioinformatics*.
- [Fast empirical Bayesian LASSO for multiple quantitative trait locus mapping](<https://doi.org/10.1186/1471-2105-12-211>). *BMC Bioinformatics*.
- [Multiallelic models of genetic effects and variance decomposition in non-equilibrium populations](<https://doi.org/10.1007/s10709-011-9614-9>). *Genetica*.
- [Identifying quantitative trait loci via group-sparse multitask regression and feature selection: an imaging genetics study of the ADNI cohort](<https://doi.org/10.1093/bioinformatics/btr649>). *Bioinformatics*.

### 2012

- [Genomic Prediction of Breeding Values when Modeling Genotype × Environment Interaction using Pedigree and Dense Molecular Markers](<https://doi.org/10.2135/cropsci2011.06.0299>). *Crop Science*.
- [Estimation of pleiotropy between complex diseases using single-nucleotide polymorphism-derived genomic relationships and restricted maximum likelihood](<https://doi.org/10.1093/bioinformatics/bts474>). *Bioinformatics*.
- [Genome position specific priors for genomic prediction](<https://doi.org/10.1186/1471-2164-13-543>). *BMC Genomics*.
- [Shrinkage Estimation of the Realized Relationship Matrix](<https://doi.org/10.1534/g3.112.004259>). *G3 Genes Genomes Genetics*. Cited on the roadmap: [Realized relationship matrix scaling and Ledoit–Wolf shrinkage](../genomic-relationship-matrices/realized-relationship-matrix-scaling-and-ledoit-wolf-shrinkage.md).
- [Nonparametric Method for Genomics-Based Prediction of Performance of Quantitative Traits Involving Epistasis in Plant Breeding](<https://doi.org/10.1371/journal.pone.0050604>). *PLoS ONE*.
- [Improved Heritability Estimation from Genome-wide SNPs](<https://doi.org/10.1016/j.ajhg.2012.10.010>). *The American Journal of Human Genetics*. Cited on the roadmap: [LD-weighted genetic relationship matrix (LDAK)](../../../statistical-genetics/greml-and-haseman-elston-estimation-of-snp-herit/ld-weighted-relationship-matrix-ldak.md).

### 2013

- [A Bayesian method and its variational approximation for prediction of genomic breeding values in multiple traits](<https://doi.org/10.1186/1471-2105-14-34>). *BMC Bioinformatics*.
- [Empirical Bayesian LASSO-logistic regression for multiple binary trait locus mapping](<https://doi.org/10.1186/1471-2156-14-5>). *BMC Genetics*.
- [A Novel Generalized Ridge Regression Method for Quantitative Genetics](<https://doi.org/10.1534/genetics.112.146720>). *Genetics*.
- [Using Extended Genealogy to Estimate Components of Heritability for 23 Quantitative and Dichotomous Traits](<https://doi.org/10.1371/journal.pgen.1003520>). *PLoS Genetics*. Cited on the roadmap: [Thresholded-relatedness variance-component model for total and SNP heritability](../covariance-between-relatives/heritability-from-relatedness-classes/thresholded-relatedness-model-for-total-and-snp-heritability.md).
- [Genomic BLUP Decoded: A Look into the Black Box of Genomic Prediction](<https://doi.org/10.1534/genetics.113.152207>). *Genetics*.

### 2014

- [Mixed Model Methods for Genomic Prediction and Variance Component Estimation of Additive and Dominance Effects Using SNP Markers](<https://doi.org/10.1371/journal.pone.0087666>). *PLoS ONE*.
- [Statistical Power to Detect Genetic (Co)Variance of Complex Traits Using SNP Data in Unrelated Samples](<https://doi.org/10.1371/journal.pgen.1004269>). *PLoS Genetics*.
- [A single-step genomic model with direct estimation of marker effects](<https://doi.org/10.3168/jds.2014-7924>). *Journal of Dairy Science*.
- [Warped linear mixed models for the genetic analysis of transformed phenotypes](<https://doi.org/10.1038/ncomms5890>). *Nature Communications*.
- [Genomic prediction based on runs of homozygosity](<https://doi.org/10.1186/s12711-014-0064-6>). *Genetics Selection Evolution*.
- [Estimation of Epistatic Variance Components and Heritability in Founder Populations and Crosses](<https://doi.org/10.1534/genetics.114.170795>). *Genetics*.
- [A General Unified Framework to Assess the Sampling Variance of Heritability Estimates Using Pedigree or Marker-Based Relationships](<https://doi.org/10.1534/genetics.114.171017>). *Genetics*.
- [Measuring missing heritability: Inferring the contribution of common variants](<https://doi.org/10.1073/pnas.1419064111>). *Proceedings of the National Academy of Sciences*.
- [Marker-Based Estimation of Heritability in Immortal Populations](<https://doi.org/10.1534/genetics.114.167916>). *Genetics*.

### 2015

- [Massively expedited genome-wide heritability analysis (MEGHA)](<https://doi.org/10.1073/pnas.1415603112>). *Proceedings of the National Academy of Sciences*.
- [Efficient Multiple-Trait Association and Estimation of Genetic Correlation Using the Matrix-Variate Linear Mixed Model](<https://doi.org/10.1534/genetics.114.171447>). *Genetics*.
- [Increased Prediction Accuracy in Wheat Breeding Trials Using a Marker × Environment Interaction Genomic Selection Model](<https://doi.org/10.1534/g3.114.016097>). *G3 Genes Genomes Genetics*.
- [Joint prediction of multiple quantitative traits using a Bayesian multivariate antedependence model](<https://doi.org/10.1038/hdy.2015.9>). *Heredity*.
- [Genomic best linear unbiased prediction method including imprinting effects for genomic evaluation](<https://doi.org/10.1186/s12711-015-0091-y>). *Genetics Selection Evolution*.
- [Genomic Heritability: What Is It?](<https://doi.org/10.1371/journal.pgen.1005048>). *PLoS Genetics*.
- [A simple method to separate base population and segregation effects in genomic relationship matrices](<https://doi.org/10.1186/s12711-015-0130-8>). *Genetics Selection Evolution*.
- [Phylogenetic ANOVA: The Expression Variance and Evolution Model for Quantitative Trait Evolution](<https://doi.org/10.1093/sysbio/syv042>). *Systematic Biology*.
- [Modeling Epistasis in Genomic Selection](<https://doi.org/10.1534/genetics.115.177907>). *Genetics*.
- [Improving accuracy of genomic prediction by genetic architecture based priors in a Bayesian model](<https://doi.org/10.1186/s12863-015-0278-9>). *BMC Genetics*.
- [Multi-allelic haplotype model based on genetic partition for genomic prediction and variance component estimation using SNP markers](<https://doi.org/10.1186/s12863-015-0301-1>). *BMC Genetics*.

### 2016

- [Genomic Prediction Accounting for Residual Heteroskedasticity](<https://doi.org/10.1534/g3.115.022897>). *G3 Genes Genomes Genetics*.
- [Functional Regression Models for Epistasis Analysis of Multiple Quantitative Traits](<https://doi.org/10.1371/journal.pgen.1005965>). *PLoS Genetics*.
- [Using Genetic Distance to Infer the Accuracy of Genomic Prediction](<https://doi.org/10.1371/journal.pgen.1006288>). *PLoS Genetics*.
- [General Methods for Evolutionary Quantitative Genetic Inference from Generalized Mixed Models](<https://doi.org/10.1534/genetics.115.186536>). *Genetics*.
- [Genomic Prediction of Genotype × Environment Interaction Kernel Regression Models](<https://doi.org/10.3835/plantgenome2016.03.0024>). *The Plant Genome*.
- [Accounting for genetic differences among unknown parents in microevolutionary studies: how to include genetic groups in quantitative genetic animal models](<https://doi.org/10.1111/1365-2656.12597>). *Journal of Animal Ecology*.
- [The Genetic Architecture of Quantitative Traits Cannot Be Inferred from Variance Component Analysis](<https://doi.org/10.1371/journal.pgen.1006421>). *PLoS Genetics*.
- [Quantitative genetics theory for genomic selection and efficiency of genotypic value prediction in open-pollinated populations](<https://doi.org/10.1590/1678-992x-2015-0479>). *Scientia Agricola*.

### 2017

- [Bayesian Genomic Prediction with Genotype × Environment Interaction Kernel Models](<https://doi.org/10.1534/g3.116.035584>). *G3 Genes Genomes Genetics*.
- [Improving Response in Genomic Selection with a Population-Based Selection Strategy: Optimal Population Value Selection](<https://doi.org/10.1534/genetics.116.197103>). *Genetics*.
- [Modelling Mixed Types of Outcomes in Additive Genetic Models](<https://doi.org/10.1515/ijb-2017-0001>). *The International Journal of Biostatistics*.
- [Detecting epistasis with the marginal epistasis test in genetic mapping studies of quantitative traits](<https://doi.org/10.1371/journal.pgen.1006869>). *PLoS Genetics*.
- [A novel linkage-disequilibrium corrected genomic relationship matrix for SNP-heritability estimation and genomic prediction](<https://doi.org/10.1038/s41437-017-0023-4>). *Heredity*.
- [Multivariate generalized linear model for genetic pleiotropy](<https://doi.org/10.1093/biostatistics/kxx067>). *Biostatistics*.

### 2018

- [Large-scale genomic prediction using singular value decomposition of the genotype matrix](<https://doi.org/10.1186/s12711-018-0373-2>). *Genetics Selection Evolution*.
- [Genomic Prediction from Multiple-Trait Bayesian Regression Methods Using Mixture Priors](<https://doi.org/10.1534/genetics.118.300650>). *Genetics*.
- [A multi-trait Bayesian method for mapping QTL and genomic prediction](<https://doi.org/10.1186/s12711-018-0377-y>). *Genetics Selection Evolution*.
- [Prediction of Complex Traits: Robust Alternatives to Best Linear Unbiased Prediction](<https://doi.org/10.3389/fgene.2018.00195>). *Frontiers in Genetics*.
- [Bayesian Approximate Kernel Regression With Variable Selection](<https://doi.org/10.1080/01621459.2017.1361830>). *Journal of the American Statistical Association*.
- [A scalable estimator of SNP heritability for biobank-scale data](<https://doi.org/10.1093/bioinformatics/bty253>). *Bioinformatics*. Cited on the roadmap: [Hutchinson's randomized trace estimator](../../../statistical-genetics/greml-and-haseman-elston-estimation-of-snp-herit/hutchinson-randomized-trace-estimator.md).
- [Heritability estimation and differential analysis of count data with generalized linear mixed models in genomic sequencing studies](<https://doi.org/10.1093/bioinformatics/bty644>). *Bioinformatics*.
- [Genomic Prediction Using Multi-trait Weighted GBLUP Accounting for Heterogeneous Variances and Covariances Across the Genome](<https://doi.org/10.1534/g3.118.200673>). *G3 Genes Genomes Genetics*.

### 2019

- [A Gaussian process model and Bayesian variable selection for mapping function-valued quantitative traits with incomplete phenotypic data](<https://doi.org/10.1093/bioinformatics/btz164>). *Bioinformatics*.
- [Polygenic prediction via Bayesian regression and continuous shrinkage priors](<https://doi.org/10.1038/s41467-019-09718-5>). *Nature Communications*.
- [Realized Genome Sharing in Heritability Estimation Using Random Effects Models](<https://doi.org/10.1534/g3.119.0005>). *G3 Genes Genomes Genetics*.
- [Best Prediction of the Additive Genomic Variance in Random-Effects Models](<https://doi.org/10.1534/genetics.119.302324>). *Genetics*.
- [Pitfalls and Remedies for Cross Validation with Multi-trait Genomic Prediction Methods](<https://doi.org/10.1534/g3.119.400598>). *G3 Genes Genomes Genetics*.

### 2020

- [A Multiple-Trait Bayesian Lasso for Genome-Enabled Analysis and Prediction of Complex Traits](<https://doi.org/10.1534/genetics.119.302934>). *Genetics*. Cited on the roadmap: [Multivariate Laplace prior as a normal scale mixture](../../variance-components-blup-and-genomic-prediction/bayesian-alphabet-marker-effect-priors/multivariate-laplace-prior-scale-mixture.md).
- [Multiple QTL Mapping in Autopolyploids: A Random-Effect Model Approach with Application in a Hexaploid Sweetpotato Full-Sib Population](<https://doi.org/10.1534/genetics.120.303080>). *Genetics*.

### 2021

- [Genomic prediction of hybrid crops allows disentangling dominance and epistasis](<https://doi.org/10.1093/genetics/iyab026>). *Genetics*.
- [Genomic Prediction Using Bayesian Regression Models With Global–Local Prior](<https://doi.org/10.3389/fgene.2021.628205>). *Frontiers in Genetics*.
- [The value of genomic relationship matrices to estimate levels of inbreeding](<https://doi.org/10.1186/s12711-021-00635-0>). *Genetics Selection Evolution*.
- [Toward an Information Theory of Quantitative Genetics](<https://doi.org/10.1089/cmb.2020.0032>). *Journal of Computational Biology*. Cited on the roadmap: [Multi-information decomposition of additive and epistatic dependence](../../genetic-values-and-variance-decomposition/information-theoretic-quantitative-genetics/multi-information-decomposition-of-additive-and-epistatic-dependence.md).

### 2022

- [A Synthesis of Game Theory and Quantitative Genetic Models of Social Evolution](<https://doi.org/10.1093/jhered/esab064>). *Journal of Heredity*.
- [A new approach fits multivariate genomic prediction models efficiently](<https://doi.org/10.1186/s12711-022-00730-w>). *Genetics Selection Evolution*.
- [Random regression models for multi-environment, multi-time data from crop breeding selection trials](<https://doi.org/10.1071/cp21732>). *Australian Journal of Agricultural Research*.
- [Cross-trait assortative mating is widespread and inflates genetic correlation estimates](<https://doi.org/10.1126/science.abo2059>). *Science*.

### 2023

- [Bayesian additive regression trees for genotype by environment interaction models](<https://doi.org/10.1214/22-aoas1698>). *The Annals of Applied Statistics*.

### 2024

- [Confidence intervals for validation statistics with data truncation in genomic prediction](<https://doi.org/10.1186/s12711-024-00883-w>). *Genetics Selection Evolution*.
