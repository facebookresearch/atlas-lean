# Compositional measurement of microbial communities: closure, scale and multiplicative bias

Sequencing measures relative abundances $R_j=A_j/\sum_kA_k$, so between two conditions every observed fold change is the absolute fold change multiplied by one unknown factor: $R_j^{(2)}/R_j^{(1)}=(A_j^{(2)}/A_j^{(1)})\cdot(\sum_kA_k^{(1)}/\sum_kA_k^{(2)})$. Ratios of fold changes and their order are identified. Absolute fold changes are recovered only by dividing by a reference set of taxa that do not change, and if fewer than half of the taxa change, the unchanged ones are exactly those at the median relative fold change [Reference taxa recover absolute fold changes from relative abundances](../bioinformatics/networks-gene-sets-and-microbial-communities/omics-imaging-and-network-data-analysis/reference-taxa-differential-abundance/reference-taxa-recover-absolute-fold-changes.md). The centred log-ratio transform keeps exactly the scale-free information: it is invariant under rescaling, and two positive compositions have the same transform if and only if they are proportional [Centred log-ratio transform of compositional data](../../Probability/linear-models-multivariate/centred-log-ratio-transform-of-compositional-dat/README.md).

The [multiplicative measurement model](../bioinformatics/statistical-models-of-genomic-data/compositional-and-microbiome-data/community-composition-measurement/multiplicative-measurement.md) gives each taxon a sample-independent relative efficiency. A proportion depends on the sample-wide normalization, whereas that normalization drops out of a ratio of two taxa. Between two samples measured with the same efficiencies, [the change in a taxon ratio matches its underlying change](../bioinformatics/statistical-models-of-genomic-data/compositional-and-microbiome-data/community-composition-measurement/invariance-of-ratio-fold-changes.md), but the change in a single taxon’s proportion need not.

Absolute-abundance models face the same scale problem through sampling: the abundance observed in a sample relates to the absolute abundance through an unknown sample-specific sampling fraction, and differences in these fractions bias naive differential-abundance comparisons unless they are estimated or modelled. In each case a composition determines ratios, a consistent multiplicative bias cancels only from between-sample contrasts of ratios, and any statement about absolute change needs external information: invariant reference taxa, calibration controls of known composition, or an explicit model of scale.

## Related results

- [Invariance of changes in taxon ratios](../bioinformatics/statistical-models-of-genomic-data/compositional-and-microbiome-data/community-composition-measurement/invariance-of-ratio-fold-changes.md)
- [When relative efficiencies are identifiable from controls](../bioinformatics/statistical-models-of-genomic-data/compositional-and-microbiome-data/community-composition-measurement/connected-controls-identify-efficiencies.md)
- [Balance at a tree split](../bioinformatics/statistical-models-of-genomic-data/compositional-and-microbiome-data/community-composition-measurement/balance-at-a-community-tree-split.md)
- [Permutation variance of a branch contrast](../bioinformatics/statistical-models-of-genomic-data/compositional-and-microbiome-data/community-composition-measurement/permutation-variance-of-a-branch-contrast.md)
- [Mean and variance of rooted phylogenetic diversity under rarefaction](../phylogenetics/phylogenetic-diversity/rooted-phylogenetic-diversity-under-rarefaction.md)

## Depends on

- [Multiplicative measurement of a community composition](../bioinformatics/statistical-models-of-genomic-data/compositional-and-microbiome-data/community-composition-measurement/multiplicative-measurement.md)
- [Reference taxa recover absolute fold changes from relative abundances](../bioinformatics/networks-gene-sets-and-microbial-communities/omics-imaging-and-network-data-analysis/reference-taxa-differential-abundance/reference-taxa-recover-absolute-fold-changes.md)
- [Null case of differential abundance](../bioinformatics/networks-gene-sets-and-microbial-communities/omics-imaging-and-network-data-analysis/reference-taxa-differential-abundance/null-case-of-differential-abundance.md)
- [Order preservation of abundance fold changes](../bioinformatics/networks-gene-sets-and-microbial-communities/omics-imaging-and-network-data-analysis/reference-taxa-differential-abundance/order-preservation-of-abundance-fold-changes.md)
- [Median rule for non-DA taxa](../bioinformatics/networks-gene-sets-and-microbial-communities/omics-imaging-and-network-data-analysis/reference-taxa-differential-abundance/median-rule-for-non-da-taxa.md)

## Sources

- [ADAPT: Analysis of Microbiome Differential Abundance by Pooling Tobit Models](<https://doi.org/10.1093/bioinformatics/btae661>), Section 2.2, Propositions 1–4. Relative fold changes equal absolute fold changes times a common factor; a reference set of non-differentially-abundant taxa recovers absolute fold changes, order is preserved, and with a minority of changed taxa the unchanged ones sit at the median.
- [Consistent and correctable bias in metagenomic sequencing experiments](<https://doi.org/10.7554/elife.46923>), Equations (2)–(7). Consistent multiplicative bias O ~ A·B: constant fold error in taxon ratios, composition-dependent fold error in proportions, and bias-invariant between-sample fold changes in ratios.
- [Analysis of compositions of microbiomes with bias correction](<https://doi.org/10.1038/s41467-020-17041-7>), author abstract. Differences in unknown sample-specific sampling fractions bias differential-abundance analysis; estimating the sampling fractions corrects the bias in a linear model for absolute abundance.

## Reading list

These 100 publications are ordered by year. A link to a mathematical article identifies a related result; the other citations are not additional graph nodes or proof dependencies.

### 2005

- [Groups of Parts and Their Balances in Compositional Data Analysis](<https://doi.org/10.1007/s11004-005-7381-9>). *Mathematical Geology*.
- [UniFrac: a New Phylogenetic Method for Comparing Microbial Communities](<https://doi.org/10.1128/aem.71.12.8228-8235.2005>). *Applied and Environmental Microbiology*.

### 2006

- [Modeling taxa-abundance distributions in microbial communities using environmental sequence data](<https://doi.org/10.1007/s00248-006-9141-x>). *Microbial ecology*.

### 2011

- [Variance adjusted weighted UniFrac: a powerful beta diversity measure for comparing communities based on phylogeny](<https://doi.org/10.1186/1471-2105-12-118>). *BMC Bioinformatics*.

### 2012

- [Associating microbiome composition with environmental covariates using generalized UniFrac distances](<https://doi.org/10.1093/bioinformatics/bts342>). *Bioinformatics*.
- [Hypothesis Testing and Power Calculations for Taxonomic-Based Human Microbiome Data](<https://doi.org/10.1371/journal.pone.0052078>). *PLoS ONE*.
- [Phylogenetic Diversity Theory Sheds Light on the Structure of Microbial Communities](<https://doi.org/10.1371/journal.pcbi.1002832>). *PLoS Computational Biology*.

### 2013

- [A Logistic Normal Multinomial Regression Model for Microbiome Compositional Data Analysis](<https://doi.org/10.1111/biom.12079>). *Biometrics*.
- [Abundance-weighted phylogenetic diversity measures distinguish microbial community states and are robust to sampling depth](<https://doi.org/10.7717/peerj.157>). *PeerJ*.
- [Robust estimation of microbial diversity in theory and in practice](<https://doi.org/10.1038/ismej.2013.10>). *The ISME Journal*.
- [The mean and variance of phylogenetic diversity under rarefaction](<https://doi.org/10.1111/2041-210x.12042>). *Methods in Ecology and Evolution*. Cited on the roadmap: [Unrooted rarefaction moments](../phylogenetics/phylogenetic-diversity/unrooted-phylogenetic-diversity-under-rarefaction.md).

### 2015

- [Analysis of composition of microbiomes: a novel method for studying microbial composition](<https://doi.org/10.3402/mehd.v26.27663>). *Microbial Ecology in Health and Disease*.
- [BioMiCo: a supervised Bayesian model for inference of microbial community structure](<https://doi.org/10.1186/s40168-015-0073-x>). *Microbiome*.
- [CCLasso: correlation inference for compositional data through Lasso](<https://doi.org/10.1093/bioinformatics/btv349>). *Bioinformatics (Oxford, England)*.
- [Estimating and mapping ecological processes influencing microbial community assembly](<https://doi.org/10.3389/fmicb.2015.00370>). *Frontiers in Microbiology*.
- [Neutral Models of Microbiome Evolution](<https://doi.org/10.1371/journal.pcbi.1004365>). *PLoS Computational Biology*.
- [Power and sample-size estimation for microbiome studies using pairwise distances and PERMANOVA](<https://doi.org/10.1093/bioinformatics/btv183>). *Bioinformatics*.
- [Small Sample Kernel Association Tests for Human Genetic and Microbiome Association Studies](<https://doi.org/10.1002/gepi.21934>). *Genetic Epidemiology*.
- [Sparse and Compositionally Robust Inference of Microbial Ecological Networks](<https://doi.org/10.1371/journal.pcbi.1004226>). *PLoS Computational Biology*.

### 2016

- [A small-sample multivariate kernel machine test for microbiome association studies](<https://doi.org/10.1002/gepi.22030>). *Genetic Epidemiology*.
- [A two-part mixed-effects model for analyzing longitudinal microbiome compositional data](<https://doi.org/10.1093/bioinformatics/btw308>). *Bioinformatics*.
- [An adaptive association test for microbiome data](<https://doi.org/10.1186/s13073-016-0302-3>). *Genome Medicine*.

### 2017

- [A Bayesian method for detecting pairwise associations in compositional data](<https://doi.org/10.1371/journal.pcbi.1005852>). *PLoS computational biology*.
- [A GLM-based Latent Variable Ordination Method for Microbiome Samples](<https://doi.org/10.1111/biom.12775>). *Biometrics*.
- [A powerful microbiome-based association test and a microbial taxa discovery framework for comprehensive association mapping](<https://doi.org/10.1186/s40168-017-0262-x>). *Microbiome*.
- [An omnibus test for differential distribution analysis of microbiome sequencing data](<https://doi.org/10.1093/bioinformatics/btx650>). *Bioinformatics*.
- [Balance Trees Reveal Microbial Niche Differentiation](<https://doi.org/10.1128/msystems.00162-16>). *mSystems*.
- [gCoda: Conditional Dependence Network Inference for Compositional Data](<https://doi.org/10.1089/cmb.2017.0054>). *Journal of computational biology : a journal of computational molecular cell biology*.
- [Mapping the ecological networks of microbial communities](<https://doi.org/10.1038/s41467-017-02090-2>). *Nature Communications*.
- [Modeling time-series data from microbial communities](<https://doi.org/10.1038/ismej.2017.107>). *The ISME Journal*.
- [Models of microbiome evolution incorporating host and microbial selection](<https://doi.org/10.1186/s40168-017-0343-x>). *Microbiome*.
- [Negative binomial mixed models for analyzing microbiome count data](<https://doi.org/10.1186/s12859-016-1441-7>). *BMC Bioinformatics*.

### 2018

- [A highly adaptive microbiome-based association test for survival traits](<https://doi.org/10.1186/s12864-018-4599-8>). *BMC Genomics*.
- [A marginalized two-part Beta regression model for microbiome compositional data](<https://doi.org/10.1371/journal.pcbi.1006329>). *PLoS Computational Biology*.
- [A zero‐inflated beta‐binomial model for microbiome data analysis](<https://doi.org/10.1002/sta4.185>). *Stat*.
- [Generalized Linear Models With Linear Constraints for Microbiome Compositional Data](<https://doi.org/10.1111/biom.12956>). *Biometrics*.
- [On the Use of Diversity Measures in Longitudinal Sequencing Studies of Microbial Communities](<https://doi.org/10.3389/fmicb.2018.01037>). *Frontiers in Microbiology*.
- [PERFect: PERmutation Filtering test for microbiome data](<https://doi.org/10.1093/biostatistics/kxy020>). *Biostatistics*.
- [Predictive Modeling of Microbiome Data Using a Phylogeny-Regularized Generalized Linear Mixed Model](<https://doi.org/10.3389/fmicb.2018.01391>). *Frontiers in Microbiology*.
- [Zero-inflated generalized Dirichlet multinomial regression model for microbiome compositional data analysis](<https://doi.org/10.1093/biostatistics/kxy025>). *Biostatistics*.

### 2019

- [A Bayesian zero-inflated negative binomial regression model for the integrative analysis of microbiome data](<https://doi.org/10.1093/biostatistics/kxz050>). *Biostatistics*.
- [An expectation-maximization algorithm enables accurate ecological modeling using longitudinal microbiome sequencing data](<https://doi.org/10.1186/s40168-019-0729-z>). *Microbiome*.
- [Bayesian Graphical Compositional Regression for Microbiome Data](<https://doi.org/10.1080/01621459.2019.1647212>). *Journal of the American Statistical Association*.
- [Consistent and correctable bias in metagenomic sequencing experiments](<https://doi.org/10.7554/elife.46923>). *eLife*.
- [MDiNE: a model to estimate differential co-occurrence networks in microbiome studies](<https://doi.org/10.1093/bioinformatics/btz824>). *Bioinformatics*.
- [Microbial Networks in SPRING - Semi-parametric Rank-Based Correlation and Partial Correlation Estimation for Quantitative Microbiome Data](<https://doi.org/10.3389/fgene.2019.00516>). *Frontiers in Genetics*.
- [MIMIX: A Bayesian Mixed-Effects Model for Microbiome Data From Designed Experiments](<https://doi.org/10.1080/01621459.2019.1626242>). *Journal of the American Statistical Association*.
- [New statistical method identifies cytokines that distinguish stool microbiomes](<https://doi.org/10.1038/s41598-019-56397-9>). *Scientific Reports*.
- [Phylogenetic tree-based microbiome association test](<https://doi.org/10.1093/bioinformatics/btz686>). *Bioinformatics*.
- [Prediction Analysis for Microbiome Sequencing Data](<https://doi.org/10.1111/biom.13061>). *Biometrics*.
- [Untangling the dynamics of persistence and colonization in microbial communities](<https://doi.org/10.1038/s41396-019-0488-7>). *The ISME Journal*.

### 2020

- [An empirical Bayes approach to normalization and differential abundance testing for microbiome data](<https://doi.org/10.1186/s12859-020-03552-z>). *BMC Bioinformatics*.
- [Analysis of compositions of microbiomes with bias correction](<https://doi.org/10.1038/s41467-020-17041-7>). *Nature Communications*.
- [Bayesian mixed effects models for zero-inflated compositions in microbiome data analysis](<https://doi.org/10.1214/19-aoas1295>). *The Annals of Applied Statistics*.
- [Compositional knockoff filter for high‐dimensional regression analysis of microbiome data](<https://doi.org/10.1111/biom.13336>). *Biometrics*.
- [Compositional zero-inflated network estimation for microbiome data](<https://doi.org/10.1186/s12859-020-03911-w>). *BMC Bioinformatics*.
- [Hill-based dissimilarity indices and null models for analysis of microbial community assembly](<https://doi.org/10.1186/s40168-020-00909-7>). *Microbiome*.
- [MODELING MICROBIAL ABUNDANCES AND DYSBIOSIS WITH BETA-BINOMIAL REGRESSION](<https://doi.org/10.1214/19-aoas1283>). *The annals of applied statistics*.
- [Regression Models for Compositional Data: General Log-Contrast Formulations, Proximal Optimization, and Microbiome Data Applications](<https://doi.org/10.1007/s12561-020-09283-2>). *Statistics in Biosciences*.

### 2021

- [A rarefaction-based extension of the LDM for testing presence–absence associations in the microbiome](<https://doi.org/10.1093/bioinformatics/btab012>). *Bioinformatics*.
- [A statistical model for describing and simulating microbial community profiles](<https://doi.org/10.1371/journal.pcbi.1008913>). *PLoS Computational Biology*.
- [A Zero-Inflated Latent Dirichlet Allocation Model for Microbiome Studies](<https://doi.org/10.3389/fgene.2020.602594>). *Frontiers in Genetics*.
- [IFAA: Robust Association Identification and Inference for Absolute Abundance in Microbiome Analyses](<https://doi.org/10.1080/01621459.2020.1860770>). *Journal of the American Statistical Association*.
- [Model-Based Microbiome Data Ordination: A Variational Approximation Approach](<https://doi.org/10.1080/10618600.2021.1882467>). *Journal of Computational and Graphical Statistics*.
- [Multivariate log‐contrast regression with sub‐compositional predictors: Testing the association between preterm infants' gut microbiome and neurobehavioral outcomes](<https://doi.org/10.1002/sim.9273>). *Statistics in Medicine*.
- [Powerful and robust non-parametric association testing for microbiome data via a zero-inflated quantile approach (ZINQ)](<https://doi.org/10.1186/s40168-021-01129-3>). *Microbiome*.
- [Rank normalization empowers at-test for microbiome differential abundance analysis while controlling for false discoveries](<https://doi.org/10.1093/bib/bbab059>). *Briefings in Bioinformatics*.
- [Robust logistic zero-sum regression for microbiome compositional data](<https://doi.org/10.1007/s11634-021-00465-4>). *Advances in Data Analysis and Classification*.
- [Testing microbiome association using integrated quantile regression models](<https://doi.org/10.1093/bioinformatics/btab668>). *Bioinformatics*.
- [Transformation and differential abundance analysis of microbiome data incorporating phylogeny](<https://doi.org/10.1093/bioinformatics/btab543>). *Bioinformatics*.

### 2022

- [A rarefaction-without-resampling extension of PERMANOVA for testing presence–absence associations in the microbiome](<https://doi.org/10.1093/bioinformatics/btac399>). *Bioinformatics*.
- [An adaptive direction-assisted test for microbiome compositional data](<https://doi.org/10.1093/bioinformatics/btac361>). *Bioinformatics*.
- [Approximation of a Microbiome Composition Shift by a Change in a Single Balance Between Two Groups of Taxa](<https://doi.org/10.1128/msystems.00155-22>). *mSystems*.
- [ARZIMM: A Novel Analytic Platform for the Inference of Microbial Interactions and Community Stability from Longitudinal Microbiome Study](<https://doi.org/10.3389/fgene.2022.777877>). *Frontiers in Genetics*.
- [Batch effects removal for microbiome data via conditional quantile regression](<https://doi.org/10.1038/s41467-022-33071-9>). *Nature Communications*.
- [Bayesian Hierarchical Compositional Models for Analysing Longitudinal Abundance Data from Microbiome Studies](<https://doi.org/10.1155/2022/4907527>). *Complexity*.
- [Estimating diversity in networked ecological communities](<https://doi.org/10.1093/biostatistics/kxaa015>). *Biostatistics (Oxford, England)*.
- [Linear and nonlinear correlation estimators unveil undescribed taxa interactions in microbiome data](<https://doi.org/10.1038/s41467-022-32243-x>). *Nature Communications*.
- [LOCOM: A logistic regression model for testing differential abundance in compositional microbiome data with false discovery rate control](<https://doi.org/10.1073/pnas.2122788119>). *Proceedings of the National Academy of Sciences*.
- [MiRKAT-MC: A Distance-Based Microbiome Kernel Association Test With Multi-Categorical Outcomes](<https://doi.org/10.3389/fgene.2022.841764>). *Frontiers in Genetics*.
- [Phylogeny-guided microbiome OTU-specific association test (POST)](<https://doi.org/10.1186/s40168-022-01266-3>). *Microbiome*.
- [Testing microbiome associations with survival times at both the community and individual taxon levels](<https://doi.org/10.1371/journal.pcbi.1010509>). *PLoS Computational Biology*.

### 2023

- [Assessing mechanisms for microbial taxa and community dynamics using process models](<https://doi.org/10.1002/mlf2.12076>). *mLife*.
- [Compositional analysis of microbiome data using the linear decomposition model (LDM)](<https://doi.org/10.1093/bioinformatics/btad668>). *Bioinformatics*.
- [Multigroup analysis of compositions of microbiomes with covariate adjustments and repeated measures](<https://doi.org/10.1038/s41592-023-02092-7>). *Nature methods*.
- [Relative abundance data can misrepresent heritability of the microbiome](<https://doi.org/10.1186/s40168-023-01669-w>). *Microbiome*.
- [Simple and flexible sign and rank-based methods for testing for differential abundance in microbiome studies](<https://doi.org/10.1371/journal.pone.0292055>). *PLoS ONE*.
- [Testing latent classes in gut microbiome data using generalized Poisson regression models](<https://doi.org/10.1002/sim.9944>). *Statistics in Medicine*.

### 2024

- [ADAPT: Analysis of Microbiome Differential Abundance by Pooling Tobit Models](<https://doi.org/10.1093/bioinformatics/btae661>). *Bioinformatics*.
- [Compositionally aware estimation of cross-correlations for microbiome data](<https://doi.org/10.1371/journal.pone.0305032>). *PLoS ONE*.
- [Investigating macroecological patterns in coarse-grained microbial communities using the stochastic logistic model of growth](<https://doi.org/10.7554/elife.89650.3>). *eLife*.
- [Zero is not absence: censoring-based differential abundance analysis for microbiome data](<https://doi.org/10.1093/bioinformatics/btae071>). *Bioinformatics*.

### 2025

- [Incorporating scale uncertainty in microbiome and gene expression analysis as an extension of normalization](<https://doi.org/10.1186/s13059-025-03609-3>). *Genome biology*.
- [Integrative Analysis of Microbial 16S Gene and Shotgun Metagenomic Sequencing Data Improves Statistical Efficiency in Testing Differential Abundance](<https://doi.org/10.1080/01621459.2025.2516205>). *Journal of the American Statistical Association*.
- [Investigating statistical power of differential abundance studies](<https://doi.org/10.1371/journal.pone.0318820>). *PLoS ONE*.
- [Microbial network inference for longitudinal microbiome studies with LUPINE](<https://doi.org/10.1186/s40168-025-02041-w>). *Microbiome*.
- [Power-enhanced two-sample mean tests for high-dimensional microbiome compositional data](<https://doi.org/10.1093/biomtc/ujaf034>). *Biometrics*.

### 2026

- [A Tree‐Based Model for Addressing Sparsity and Taxa Covariance in Microbiome Compositional Count Data](<https://doi.org/10.1002/sim.70584>). *Statistics in Medicine*.
- [Objective Bayes Factor Based Model Selection for Zero-Inflated Microbiome Count Data Under Jeffreys Prior](<https://doi.org/10.1080/19466315.2026.2739408>). *Statistics in Biopharmaceutical Research*.
- [Scale reliant mixed effects models enhance microbiome data analysis](<https://doi.org/10.1186/s40168-026-02377-x>). *Microbiome*.
