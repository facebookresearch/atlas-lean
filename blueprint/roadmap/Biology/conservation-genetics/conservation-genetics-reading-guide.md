# Census size, effective size and what kin-pair and temporal estimators count

In conservation genetics a census number and an effective size answer different questions, and the sampling design of an estimator fixes which one it targets. Close-kin mark–recapture compares sampled adults with sampled juveniles. In a closed pool of $N_A$ adults that contains both parents of each of $n_J$ sampled juveniles, a uniform sample of $n_A$ adults gives $\mathbb E[H]=2n_An_J/N_A$ parent–offspring matches [Expected number of parent–offspring matches](kinship-and-spatial-abundance/expected-parent-offspring-matches.md). The denominator is the census number of adults. The identity uses only linearity of expectation, so siblings that share parents do not break it; but the moment estimator $2n_An_J/H$ exists only when $H>0$, and it is not unbiased for $N_A$ merely because $H$ is unbiased for its own mean.

Effective size is instead the size of an ideal Wright–Fisher population with the same rate of drift. In the neutral chain with $M$ gene copies, expected heterozygosity decays as $\mathbb E_iH(X_T)=H(i)(1-1/M)^T$ [Geometric decay of heterozygosity under Wright–Fisher drift](../population-genetics/genetic-drift-and-discrete-models/wright-fisher-markov-chain/sum-mat-pow-mul-heterozygosity.md), so keeping a fraction $1-\delta$ of it in expectation over $T$ generations requires $M\ge1/(1-(1-\delta)^{1/T})$, a threshold that grows linearly with the horizon rather than a fixed population-size rule [A heterozygosity-retention threshold depends on loss tolerance and horizon](model-dependent-population-size-requirements.md). Two populations with the same census size can drift at different rates, because drift depends on the variance of lifetime reproductive success. Within-cohort sibling pairs carry information about that variance, whereas parent–offspring pairs and cross-cohort half-sibling pairs inform abundance; this is why an effective-size estimate from kin data needs a different kind of pair than a census estimate.

Temporal methods estimate drift from the change in allele frequencies between two samples taken some generations apart. Finite sampling adds its own variance to the observed change, and the commonly applied estimators of drift are biased when samples are small or allele frequencies are highly skewed, as with many rare alleles at microsatellite or dense SNP loci. Weighting alleles differently removes that bias at the price of a larger standard deviation. A census estimate from kin matches, a sibling-based effective size and a temporal effective size therefore should be compared through their denominators and sampling designs, not through the shared phrase 'population size'.

## Related results

- [Haplotype-count estimator of the squared linkage disequilibrium](haplotype-count-estimator-of-squared-linkage-disequilibrium.md)
- [Unbiasedness of the haplotype-count estimator of the squared linkage disequilibrium](unbiasedness-of-the-haplotype-count-estimator-of-squared-linkage-disequilibrium.md)

## Depends on

- [Expected number of parent–offspring matches](kinship-and-spatial-abundance/expected-parent-offspring-matches.md)
- [Geometric decay of heterozygosity under Wright–Fisher drift](../population-genetics/genetic-drift-and-discrete-models/wright-fisher-markov-chain/sum-mat-pow-mul-heterozygosity.md)

## Sources

- [Close-Kin Mark-Recapture](<https://doi.org/10.1214/16-sts552>), Section 1 and Figure 1 (the elementary parent–offspring comparison); Section 3 for open-population models with age and survival. Kinship probabilities from pairwise comparisons; the expected number of parent–offspring matches is inversely proportional to the adult census number.
- [Estimating effective population size using close‐kin mark–recapture](<https://doi.org/10.1111/2041-210x.14419>), author abstract. Parent–offspring and different-cohort half-sibling pairs estimate census abundance, while within-cohort sibling pairs relate to the variance in offspring number and hence to effective population size.
- [Unbiased Estimator for Genetic Drift and Effective Population Size](<https://doi.org/10.1534/genetics.107.075481>), author abstract. Temporal estimators of drift are biased for small samples and skewed allele frequencies; an estimator that weights alleles differently is unbiased at the cost of a larger standard deviation.

## Reading list

These 100 publications are ordered by year. A link to a mathematical article identifies a related result; the other citations are not additional graph nodes or proof dependencies.

### 2002

- [A Model-Based Method for Identifying Species Hybrids Using Multilocus Genetic Data](<https://doi.org/10.1093/genetics/160.3.1217>). *Genetics*.
- [An Estimator for Pairwise Relatedness Using Molecular Markers](<https://doi.org/10.1093/genetics/160.3.1203>). *Genetics*.

### 2003

- [Bayesian Inference of Recent Migration Rates Using Multilocus Genotypes](<https://doi.org/10.1093/genetics/163.3.1177>). *Genetics*.
- [Maximum-Likelihood Estimation of Relatedness](<https://doi.org/10.1093/genetics/163.3.1153>). *Genetics*.
- [Estimation of Population Growth or Decline in Genetically Monitored Populations](<https://doi.org/10.1093/genetics/164.3.1139>). *Genetics*.
- [Inference of Population Structure Using Multilocus Genotype Data: Linked Loci and Correlated Allele Frequencies](<https://doi.org/10.1093/genetics/164.4.1567>). *Genetics*.

### 2004

- [Sibship Reconstruction From Genetic Data With Typing Errors](<https://doi.org/10.1093/genetics/166.4.1963>). *Genetics*.
- [Comparative Evaluation of a New Effective Population Size Estimator Based on Approximate Bayesian Computation](<https://doi.org/10.1534/genetics.103.026146>). *Genetics*.
- [Counting Alleles with Rarefaction: Private Alleles and Hierarchical Sampling Designs](<https://doi.org/10.1023/b:coge.0000041021.91777.1a>). *Conservation Genetics*.
- [ESTIMATING SURVIVAL AND TEMPORARY EMIGRATION IN THE MULTISTATE CAPTURE–RECAPTURE FRAMEWORK](<https://doi.org/10.1890/03-3110>). *Ecology*.
- [HETEROZYGOTE EXCESS IN SMALL POPULATIONS AND THE HETEROZYGOTE-EXCESS EFFECTIVE POPULATION SIZE](<https://doi.org/10.1111/j.0014-3820.2004.tb00477.x>). *Evolution*.
- [ESTIMATION OF SEX-SPECIFIC SURVIVAL FROM CAPTURE–RECAPTURE DATA WHEN SEX IS NOT ALWAYS KNOWN](<https://doi.org/10.1890/03-0578>). *Ecology*.

### 2005

- [Modeling Association among Demographic Parameters in Analysis of Open Population Capture–Recapture Data](<https://doi.org/10.1111/j.0006-341x.2005.030906.x>). *Biometrics*.
- [Detecting the number of clusters of individuals using the software structure: a simulation study](<https://doi.org/10.1111/j.1365-294x.2005.02553.x>). *Molecular Ecology*.
- [A Spatial Statistical Model for Landscape Genetics](<https://doi.org/10.1534/genetics.104.033803>). *Genetics*.
- [A STANDARDIZED GENETIC DIFFERENTIATION MEASURE](<https://doi.org/10.1111/j.0014-3820.2005.tb01814.x>). *Evolution*.

### 2006

- [A bias correction for estimates of effective population size based on linkage disequilibrium at unlinked gene loci*](<https://doi.org/10.1007/s10592-005-9100-y>). *Conservation Genetics*.
- [The Power of Single-Nucleotide Polymorphisms for Large-Scale Parentage Inference](<https://doi.org/10.1534/genetics.105.048074>). *Genetics*.
- [A Comparison of Rarefaction and Bayesian Methods for Predicting the Allelic Richness of Future Samples on the Basis of Currently Available Samples](<https://doi.org/10.1093/jhered/esl030>). *Journal of Heredity*.
- [Towards unbiased parentage assignment: combining genetic, behavioural and spatial data in a Bayesian framework](<https://doi.org/10.1111/j.1365-294x.2006.03050.x>). *Molecular Ecology*.

### 2007

- [Triadic IBD coefficients and applications to estimating pairwise relatedness](<https://doi.org/10.1017/s0016672307008798>). *Genetics Research*.
- [Unbiased Estimator for Genetic Drift and Effective Population Size](<https://doi.org/10.1534/genetics.107.075481>). *Genetics*.

### 2008

- [A New Bayesian Method to Identify the Environmental Factors That Influence Recent Migration](<https://doi.org/10.1534/genetics.107.082560>). *Genetics*.
- [COMPUTER PROGRAMS: on e samp : a program to estimate effective population size using approximate Bayesian computation](<https://doi.org/10.1111/j.1471-8286.2007.01997.x>). *Molecular Ecology Resources*.
- [TECHNICAL ADVANCES: A maximum‐likelihood relatedness estimator allowing for negative relatedness values](<https://doi.org/10.1111/j.1471-8286.2007.01940.x>). *Molecular Ecology Resources*.
- [Spatially Explicit Maximum Likelihood Methods for Capture–Recapture Studies](<https://doi.org/10.1111/j.1541-0420.2007.00927.x>). *Biometrics*.
- [Individual increase in inbreeding allows estimating effective sizes from pedigrees](<https://doi.org/10.1186/1297-9686-40-4-359>). *Genetics Selection Evolution*.
- [Estimation of effective number of breeders from molecular coancestry of single cohort sample](<https://doi.org/10.1111/j.1752-4571.2008.00015.x>). *Evolutionary Applications*.
- [A HIERARCHICAL MODEL FOR SPATIAL CAPTURE–RECAPTURE DATA](<https://doi.org/10.1890/07-0601.1>). *Ecology*.
- [G ST and its relatives do not measure differentiation](<https://doi.org/10.1111/j.1365-294x.2008.03887.x>). *Molecular Ecology*.
- [USING CIRCUIT THEORY TO MODEL CONNECTIVITY IN ECOLOGY, EVOLUTION, AND CONSERVATION](<https://doi.org/10.1890/07-1861.1>). *Ecology*.

### 2009

- [Modeling misidentification errors in capture–recapture studies using photographic identification of evolving marks](<https://doi.org/10.1890/08-0304.1>). *Ecology*.
- [A hierarchical model for estimating density in camera‐trap studies](<https://doi.org/10.1111/j.1365-2664.2008.01578.x>). *Journal of Applied Ecology*.
- [Parentage and Sibship Inference From Multilocus Genotype Data Under Polygamy](<https://doi.org/10.1534/genetics.108.100214>). *Genetics*.
- [A new method for estimating effective population sizes from a single sample of multilocus genotypes](<https://doi.org/10.1111/j.1365-294x.2009.04175.x>). *Molecular Ecology*.
- [Inferring weak population structure with the assistance of sample group information](<https://doi.org/10.1111/j.1755-0998.2009.02591.x>). *Molecular Ecology Resources*.
- [Bayesian inference in camera trapping studies for a class of spatial capture–recapture models](<https://doi.org/10.1890/08-1481.1>). *Ecology*.
- [Open Capture–Recapture Models with Heterogeneity: II. Jolly–Seber Model](<https://doi.org/10.1111/j.1541-0420.2009.01361.x>). *Biometrics*.
- [A simple method for estimating genetic diversity in large populations from finite sample sizes](<https://doi.org/10.1186/1471-2156-10-84>). *BMC Genetics*.

### 2010

- [ESTIMATION OF PARAMETERS OF INBREEDING AND GENETIC DRIFT IN POPULATIONS WITH OVERLAPPING GENERATIONS](<https://doi.org/10.1111/j.1558-5646.2010.00953.x>). *Evolution*.
- [Individual heterogeneity in studies on marked animals using numerical integration: capture–recapture mixed models](<https://doi.org/10.1890/09-1903.1>). *Ecology*.
- [Inferring landscape effects on gene flow: a new model selection framework](<https://doi.org/10.1111/j.1365-294x.2010.04745.x>). *Molecular ecology*.
- [Spurious correlations and inference in landscape genetics](<https://doi.org/10.1111/j.1365-294x.2010.04656.x>). *Molecular Ecology*.

### 2011

- [A capture–recapture model for exploring multi‐species synchrony in survival](<https://doi.org/10.1111/j.2041-210x.2010.00050.x>). *Methods in Ecology and Evolution*.
- [Estimation of effective population size from the rate of coancestry in pedigreed populations](<https://doi.org/10.1111/j.1439-0388.2010.00881.x>). *Journal of Animal Breeding and Genetics*.
- [Estimating Divergence Time and Ancestral Effective Population Size of Bornean and Sumatran Orangutan Subspecies Using a Coalescent Hidden Markov Model](<https://doi.org/10.1371/journal.pgen.1001319>). *PLoS Genetics*.
- [A new method for estimating animal abundance with two sources of data in capture–recapture studies](<https://doi.org/10.1111/j.2041-210x.2011.00091.x>). *Methods in Ecology and Evolution*.
- [Estimating survival in photographic capture–recapture studies: overcoming misidentification error](<https://doi.org/10.1111/j.2041-210x.2011.00106.x>). *Methods in Ecology and Evolution*.
- [sGD: software for estimating spatially explicit indices of genetic diversity](<https://doi.org/10.1111/j.1755-0998.2011.03035.x>). *Molecular Ecology Resources*.
- [Using probability modelling and genetic parentage assignment to test the role of local mate availability in mating system variation](<https://doi.org/10.1111/j.1365-294x.2011.05252.x>). *Molecular Ecology*.
- [Estimating Contemporary Effective Population Size on the Basis of Linkage Disequilibrium in the Face of Migration](<https://doi.org/10.1534/genetics.111.132233>). *Genetics*.

### 2012

- [Computationally Efficient Sibship and Parentage Assignment from Multilocus Marker Data](<https://doi.org/10.1534/genetics.111.138149>). *Genetics*.
- [A new analytical approach to landscape genetic modelling: least-cost transect analysis and linear mixed models](<https://doi.org/10.1111/j.1365-294x.2012.05687.x>). *Molecular ecology*.
- [Circuit Theory and Model-Based Inference for Landscape Connectivity](<https://doi.org/10.1080/01621459.2012.724647>). *Journal of the American Statistical Association*.
- [An accurate formula to calculate exclusion power of marker sets in parentage assignment](<https://doi.org/10.1186/1297-9686-44-36>). *Genetics Selection Evolution*.
- [Accounting for missing data in the estimation of contemporary genetic effective population size (Ne)](<https://doi.org/10.1111/1755-0998.12049>). *Molecular Ecology Resources*.

### 2013

- [Re-Evaluating Causal Modeling with Mantel Tests in Landscape Genetics](<https://doi.org/10.3390/d5010051>). *Diversity*.
- [Integrating resource selection information with spatial capture–recapture](<https://doi.org/10.1111/2041-210x.12039>). *Methods in Ecology and Evolution*.
- [Using multilevel models to identify drivers of landscape-genetic structure among management areas](<https://doi.org/10.1111/mec.12359>). *Molecular ecology*.
- [A spatial capture–recapture model to estimate fish survival and location from linear continuous monitoring arrays](<https://doi.org/10.1139/cjfas-2013-0198>). *Canadian Journal of Fisheries and Aquatic Sciences*.
- [Estimating true instead of apparent survival using spatial C ormack– J olly– S eber models](<https://doi.org/10.1111/2041-210x.12134>). *Methods in Ecology and Evolution*.
- [Hierarchical spatial capture–recapture models: modelling population density in stratified populations](<https://doi.org/10.1111/2041-210x.12135>). *Methods in Ecology and Evolution*.
- [Separating mortality and emigration: modelling space use, dispersal and survival with robust‐design spatial capture–recapture data](<https://doi.org/10.1111/2041-210x.12133>). *Methods in Ecology and Evolution*.

### 2014

- [Hierarchical modelling of population growth rate from individual capture–recapture data](<https://doi.org/10.1111/2041-210x.12194>). *Methods in Ecology and Evolution*.
- [Detecting past changes of effective population size](<https://doi.org/10.1111/eva.12170>). *Evolutionary Applications*.
- [Effects of Overlapping Generations on Linkage Disequilibrium Estimates of Effective Population Size](<https://doi.org/10.1534/genetics.114.164822>). *Genetics*.
- [Maximum likelihood estimation for model Mt,α for capture–recapture data with misidentification](<https://doi.org/10.1111/biom.12195>). *Biometrics*.
- [MEMGENE: Spatial pattern detection in genetic distance data](<https://doi.org/10.1111/2041-210x.12240>). *Methods in Ecology and Evolution*.
- [Quantitative analysis of low-density SNP data for parentage assignment and estimation of family contributions to pooled samples](<https://doi.org/10.1186/s12711-014-0051-y>). *Genetics Selection Evolution*.
- [A general framework for animal density estimation from acoustic detections across a fixed microphone array](<https://doi.org/10.1111/2041-210x.12291>). *Methods in Ecology and Evolution*.
- [Probit models for capture–recapture data subject to imperfect detection, individual heterogeneity and misidentification](<https://doi.org/10.1214/14-aoas783>). *The Annals of Applied Statistics*.
- [Allelic Richness following Population Founding Events – A Stochastic Modeling Framework Incorporating Gene Flow and Genetic Drift](<https://doi.org/10.1371/journal.pone.0115203>). *PLoS ONE*.

### 2015

- [Estimating Effective Population Size from Temporally Spaced Samples with a Novel, Efficient Maximum-Likelihood Algorithm](<https://doi.org/10.1534/genetics.115.174904>). *Genetics*.
- [Spatial capture–recapture models allowing Markovian transience or dispersal](<https://doi.org/10.1007/s10144-015-0524-z>). *Population Ecology*.

### 2016

- [Close-Kin Mark-Recapture](<https://doi.org/10.1214/16-sts552>). *Statistical Science*.
- [Trace-Contrast Models for Capture–Recapture Without Capture Histories](<https://doi.org/10.1214/16-sts551>). *Statistical Science*.

### 2017

- [Pedigree reconstruction from SNP data: parentage assignment, sibship clustering and beyond](<https://doi.org/10.1111/1755-0998.12665>). *Molecular Ecology Resources*.
- [Developing approaches for linear mixed modeling in landscape genetics through landscape‐directed dispersal simulations](<https://doi.org/10.1002/ece3.2825>). *Ecology and Evolution*.
- [Contribution of spatial heterogeneity in effective population sizes to the variance in pairwise measures of genetic differentiation](<https://doi.org/10.1111/2041-210x.12820>). *Methods in Ecology and Evolution*.
- [Estimating pairwise relatedness in a small sample of individuals](<https://doi.org/10.1038/hdy.2017.52>). *Heredity*.

### 2018

- [A fast likelihood solution to the genetic clustering problem](<https://doi.org/10.1111/2041-210x.12968>). *Methods in Ecology and Evolution*.
- [Integrating telemetry data into spatial capture–recapture modifies inferences on multi‐scale resource selection](<https://doi.org/10.1002/ecs2.2203>). *Ecosphere*.
- [A local evaluation of the individual state‐space to scale up Bayesian spatial capture–recapture](<https://doi.org/10.1002/ece3.4751>). *Ecology and Evolution*.

### 2019

- [Open Population Maximum Likelihood Spatial Capture-Recapture](<https://doi.org/10.1111/biom.13078>). *Biometrics*.
- [Fast evaluation of study designs for spatially explicit capture–recapture](<https://doi.org/10.1111/2041-210x.13239>). *Methods in Ecology and Evolution*.
- [Unbiased Estimation of Linkage Disequilibrium from Unphased Data](<https://doi.org/10.1093/molbev/msz265>). *Molecular Biology and Evolution*. Cited on the roadmap: [Unbiased squared LD from unphased genotypes](unbiased-squared-linkage-disequilibrium-from-unphased-genotypes.md).

### 2020

- [Multiple observation processes in spatial capture–recapture models: How much do we gain?](<https://doi.org/10.1002/ecy.3030>). *Ecology*.
- [A spatial capture–recapture model to estimate call rate and population density from passive acoustic surveys](<https://doi.org/10.1111/2041-210x.13522>). *Methods in Ecology and Evolution*.

### 2021

- [Efficient estimation of large‐scale spatial capture–recapture models](<https://doi.org/10.1002/ecs2.3385>). *Ecosphere*.
- [Optimal sampling design for spatial capture–recapture](<https://doi.org/10.1002/ecy.3262>). *Ecology*.
- [Evaluating and integrating spatial capture–recapture models with data of variable individual identifiability](<https://doi.org/10.1002/eap.2405>). *Ecological Applications*.
- [A spatial capture–recapture model for group‐living species](<https://doi.org/10.1002/ecy.3576>). *Ecology*.

### 2022

- [Modeling minimum viable population size with multiple genetic problems of small populations](<https://doi.org/10.1111/cobi.13940>). *Conservation Biology*.
- [Estimating animal abundance at multiple scales by spatially explicit capture–recapture](<https://doi.org/10.1002/eap.2638>). *Ecological Applications*.
- [A flexible and efficient B ayesian implementation of point process models for spatial capture–recapture data](<https://doi.org/10.1002/ecy.3887>). *Ecology*.

### 2023

- [Modelling spatially autocorrelated detection probabilities in spatial capture-recapture using random effects](<https://doi.org/10.1016/j.ecolmodel.2023.110324>). *Ecological Modelling*.

### 2024

- [Ghostbusting—Reducing bias due to identification errors in spatial capture‐recapture histories](<https://doi.org/10.1111/2041-210x.14326>). *Methods in Ecology and Evolution*.
- [Estimating effective population size using close‐kin mark–recapture](<https://doi.org/10.1111/2041-210x.14419>). *Methods in Ecology and Evolution*.

### 2025

- [Genomic Prediction of Individual Inbreeding Levels for the Management of Genetic Diversity in Populations With Small Effective Size](<https://doi.org/10.1111/1755-0998.14068>). *Molecular Ecology Resources*.
- [Mechanistic home range capture–recapture models for the estimation of population density and landscape connectivity](<https://doi.org/10.1002/ecy.70046>). *Ecology*.
