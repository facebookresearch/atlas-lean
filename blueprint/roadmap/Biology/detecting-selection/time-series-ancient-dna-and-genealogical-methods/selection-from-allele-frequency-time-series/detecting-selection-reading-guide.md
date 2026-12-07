# Selection estimates depend on what the frequency record observes

Continuous observation of a Wright–Fisher diffusion and sampling allele counts on a few dates define different experiments. In the ergodic selection-and-mutation model with known mutation parameters satisfying the paper’s boundary conditions, continuous-path likelihood theory gives a long-time information bound for the selection coefficient. In the paper’s time convention, its information per unit time is one quarter of the stationary expectation of $X(1-X)$.

With sampled counts, the latent frequency at the observation times is not itself observed. A time-series likelihood combines the transition law with a sampling distribution, for example binomial emissions. If the latent process has absorbing endpoints, its boundary masses must be retained; that is a different boundary regime from the ergodic example. Temporal sampling and linkage can change what a finite record identifies.

## Depends on

- [Uniform local asymptotic normality of the Wright–Fisher diffusion with selection and mutation](likelihood-inference-for-selection-in-wright-fisher-diffusions/uniform-local-asymptotic-normality-of-the-wright-fisher-diffusion-with-selection-and-mutation.md)
- [Asymptotic efficiency of likelihood and Bayesian estimators of the selection coefficient](likelihood-inference-for-selection-in-wright-fisher-diffusions/asymptotic-efficiency-of-likelihood-and-bayesian-estimators-of-the-selection-coefficient.md)
- [Forward recursion for allele-frequency time series with absorbing transitions](temporal-sampling-likelihood.md)

## Sources

- [Convergence of likelihood ratios and estimators for selection in nonneutral Wright–Fisher diffusions](<https://doi.org/10.1111/sjos.12572>), abstract (uniform ergodicity on a bounded interval; measures induced by the solution are uniformly locally asymptotically normal; maximum-likelihood and Bayesian estimators of the selection parameter are uniformly consistent, asymptotically normal and efficient). Long-time likelihood and efficiency in the continuously observed diffusion.
- [Inference of Selection from Genetic Time Series Using Various Parametric Approximations to the Wright-Fisher Model](<https://doi.org/10.1534/g3.119.400778>), Methods, "Statistical models for genetic time-series": hidden Markov framework with binomial emissions, the exact Wright-Fisher transition matrix raised to a power, and parametric transition kernels matched to the first two Wright-Fisher moments. Likelihood for discretely sampled allele-frequency trajectories.
- [Estimating linkage disequilibrium and selection from allele frequency trajectories](<https://doi.org/10.1093/genetics/iyac189>), abstract (linkage disequilibrium estimated from time-series allele frequencies, with two regularizations from random matrix theory, so that linkage-aware inference can be applied when only frequency trajectories are observed). Inference accounting for linkage in sampled genetic data.

## Reading list

These 100 publications are ordered by year. A link to a mathematical article identifies a related result; the other citations are not additional graph nodes or proof dependencies.

### 2002

- [A Microsatellite-Based Multilocus Screen for the Identification of Local Selective Sweeps](<https://doi.org/10.1093/genetics/160.2.753>). *Genetics*.
- [Detecting a Local Signature of Genetic Hitchhiking Along a Recombining Chromosome](<https://doi.org/10.1093/genetics/160.2.765>). *Genetics*.
- [Detecting recent positive selection in the human genome from haplotype structure](<https://doi.org/10.1038/nature01140>). *Nature*.

### 2003

- [Estimating the distribution of fitness effects from DNA sequence data: Implications for the molecular clock](<https://doi.org/10.1073/pnas.1833064100>). *Proceedings of the National Academy of Sciences*.

### 2004

- [Polygenic Variation Maintained by Balancing Selection: Pleiotropy, Sex-Dependent Allelic Effects and G × E Interactions](<https://doi.org/10.1093/genetics/166.2.1053>). *Genetics*.
- [Identifying adaptive genetic divergence among populations from genome scans](<https://doi.org/10.1111/j.1365-294x.2004.02125.x>). *Molecular Ecology*.
- [Linkage Disequilibrium as a Signature of Selective Sweeps](<https://doi.org/10.1534/genetics.103.025387>). *Genetics*.
- [The Genomic Rate of Adaptive Amino Acid Substitution in Drosophila](<https://doi.org/10.1093/molbev/msh134>). *Molecular Biology and Evolution*.

### 2005

- [Bayes Empirical Bayes Inference of Amino Acid Sites Under Positive Selection](<https://doi.org/10.1093/molbev/msi097>). *Molecular Biology and Evolution*.
- [Distinguishing Between Selective Sweeps and Demography Using DNA Polymorphism Data](<https://doi.org/10.1534/genetics.104.038224>). *Genetics*.
- [Genomic scans for selective sweeps using SNP data](<https://doi.org/10.1101/gr.4252305>). *Genome Research*.

### 2006

- [A Map of Recent Positive Selection in the Human Genome](<https://doi.org/10.1371/journal.pbio.0040072>). *PLoS Biology*. Cited on the roadmap: [Frequency-binned standardized integrated haplotype score](../../selective-sweeps-and-haplotype-scans/selective-sweeps/frequency-binned-standardized-ihs.md).
- [A GENERAL MULTIVARIATE EXTENSION OF FISHER'S GEOMETRICAL MODEL AND THE DISTRIBUTION OF MUTATION FITNESS EFFECTS ACROSS SPECIES](<https://doi.org/10.1111/j.0014-3820.2006.tb01169.x>). *Evolution*.
- [The Distribution of Fitness Effects of New Deleterious Amino Acid Mutations in Humans](<https://doi.org/10.1534/genetics.106.057570>). *Genetics*.
- [A whole genome long-range haplotype (WGLRH) test for detecting imprints of positive selection in human populations](<https://doi.org/10.1093/bioinformatics/btl365>). *Bioinformatics*.
- [Inferring the Demographic History and Rate of Adaptive Substitution in Drosophila](<https://doi.org/10.1371/journal.pgen.0020166>). *PLoS Genetics*. Cited on the roadmap: [Window-mixture likelihood for the rate of adaptive substitution](../genealogy-based-inference-of-selection/rate-of-adaptive-substitution-from-sweep-scans/window-mixture-likelihood-for-the-rate-of-adaptive-substitution.md).
- [Statistical Tests for Detecting Positive Selection by Utilizing High-Frequency Variants](<https://doi.org/10.1534/genetics.106.061432>). *Genetics*.

### 2007

- [Identification of Selective Sweeps Using a Dynamically Adjusted Number of Linked Microsatellites](<https://doi.org/10.1534/genetics.106.063677>). *Genetics*.
- [Multiple Hypothesis Testing to Detect Lineages under Positive Selection that Affects Only a Few Sites](<https://doi.org/10.1093/molbev/msm042>). *Molecular Biology and Evolution*.
- [Compound Tests for the Detection of Hitchhiking Under Positive Selection](<https://doi.org/10.1093/molbev/msm119>). *Molecular Biology and Evolution*.
- [A New Approach for Using Genome Scans to Detect Recent Positive Selection in the Human Genome](<https://doi.org/10.1371/journal.pbio.0050171>). *PLoS Biology*.
- [Genome-wide detection and characterization of positive selection in human populations](<https://doi.org/10.1038/nature06250>). *Nature*.
- [Joint Inference of the Distribution of Fitness Effects of Deleterious Mutations and Population Demography Based on Nucleotide Polymorphism Frequencies](<https://doi.org/10.1534/genetics.107.080663>). *Genetics*.

### 2008

- [Assessing the Evolutionary Impact of Amino Acid Mutations in the Human Genome](<https://doi.org/10.1371/journal.pgen.1000083>). *PLoS Genetics*.
- [An Approximate Bayesian Estimator Suggests Strong, Recurrent Selective Sweeps in Drosophila](<https://doi.org/10.1371/journal.pgen.1000198>). *PLoS Genetics*.
- [A Genome-Scan Method to Identify Selected Loci Appropriate for Both Dominant and Codominant Markers: A Bayesian Perspective](<https://doi.org/10.1534/genetics.108.092221>). *Genetics*.

### 2009

- [Detecting Selective Sweeps: A New Approach Based on Hidden Markov Models](<https://doi.org/10.1534/genetics.108.100032>). *Genetics*.
- [Detecting loci under selection in a hierarchically structured population](<https://doi.org/10.1038/hdy.2009.74>). *Heredity*.

### 2010

- [Detecting positive selection from genome scans of linkage disequilibrium](<https://doi.org/10.1186/1471-2164-11-8>). *BMC Genomics*.
- [Population differentiation as a test for selective sweeps](<https://doi.org/10.1101/gr.100545.109>). *Genome Research*.
- [Using Environmental Correlations to Identify Loci Underlying Local Adaptation](<https://doi.org/10.1534/genetics.110.114819>). *Genetics*.
- [A Bayesian outlier criterion to detect SNPs under selection in large data sets](<https://doi.org/10.1371/journal.pone.0011913>). *PloS one*.
- [A New Test for Detecting Recent Positive Selection that is Free from the Confounding Impacts of Demography](<https://doi.org/10.1093/molbev/msq211>). *Molecular Biology and Evolution*.
- [Statistical Properties of the Branch-Site Test of Positive Selection](<https://doi.org/10.1093/molbev/msq303>). *Molecular Biology and Evolution*.

### 2011

- [A cross-population extended haplotype-based homozygosity score test to detect positive selection in genome-wide scans](<https://doi.org/10.4310/sii.2011.v4.n1.a6>). *Statistics and Its Interface*.
- [Distinguishing Positive Selection From Neutral Evolution: Boosting the Performance of Summary Statistics](<https://doi.org/10.1534/genetics.110.122614>). *Genetics*.
- [The effects of linkage and gene flow on local adaptation: A two-locus continent–island model](<https://doi.org/10.1016/j.tpb.2011.07.002>). *Theoretical Population Biology*. Cited on the roadmap: [Boundary equilibria of the two-locus continent–island model](../../../population-genetics/selection-migration-and-transmission/migration-and-selection/two-locus-continent-island-model/boundary-equilibria-of-the-two-locus-continent-island-model.md).

### 2012

- [Estimating the rate of adaptive molecular evolution when the evolutionary divergence between species is small](<https://doi.org/10.1007/s00239-012-9488-1>). *Journal of molecular evolution*.
- [Detecting Selective Sweeps from Pooled Next-Generation Sequencing Samples](<https://doi.org/10.1093/molbev/mss090>). *Molecular Biology and Evolution*.
- [Detecting Individual Sites Subject to Episodic Diversifying Selection](<https://doi.org/10.1371/journal.pgen.1002764>). *PLoS Genetics*.
- [Patterns of Neutral Diversity Under General Models of Selective Sweeps](<https://doi.org/10.1534/genetics.112.141861>). *Genetics*.
- [SnIPRE: Selection Inference Using a Poisson Random Effects Model](<https://doi.org/10.1371/journal.pcbi.1002806>). *PLoS Computational Biology*.

### 2013

- [Inference of Natural Selection from Interspersed Genomic Elements Based on Polymorphism and Divergence](<https://doi.org/10.1093/molbev/mst019>). *Molecular Biology and Evolution*.
- [Testing for Associations between Loci and Environmental Gradients Using Latent Factor Mixed Models](<https://doi.org/10.1093/molbev/mst063>). *Molecular Biology and Evolution*.
- [Frequent adaptation and the McDonald–Kreitman test](<https://doi.org/10.1073/pnas.1220835110>). *Proceedings of the National Academy of Sciences*.
- [Calculation of Tajima’s D and other neutrality test statistics from low depth next-generation sequencing data](<https://doi.org/10.1186/1471-2105-14-289>). *BMC Bioinformatics*.

### 2014

- [On Detecting Incomplete Soft or Hard Selective Sweeps Using Haplotype Structure](<https://doi.org/10.1093/molbev/msu077>). *Molecular Biology and Evolution*.
- [A Bayesian MCMC Approach to Assess the Complete Distribution of Fitness Effects of New Mutations: Uncovering the Potential for Adaptive Walks in Challenging Environments](<https://doi.org/10.1534/genetics.113.156190>). *Genetics*.
- [WFABC: a W right– F isher ABC ‐based approach for inferring effective population sizes and selection coefficients from time‐sampled data](<https://doi.org/10.1111/1755-0998.12280>). *Molecular Ecology Resources*.
- [Soft Selective Sweeps in Complex Demographic Scenarios](<https://doi.org/10.1534/genetics.114.165571>). *Genetics*.
- [A Population Genetic Signal of Polygenic Adaptation](<https://doi.org/10.1371/journal.pgen.1004412>). *PLoS Genetics*.
- [A Model-Based Approach for Identifying Signatures of Ancient Balancing Selection in Genetic Data](<https://doi.org/10.1371/journal.pgen.1004561>). *PLoS Genetics*.
- [Approximation to the Distribution of Fitness Effects across Functional Categories in Human Segregating Polymorphisms](<https://doi.org/10.1371/journal.pgen.1004697>). *PLoS Genetics*.
- [A hidden Markov model for investigating recent positive selection through haplotype structure](<https://doi.org/10.1016/j.tpb.2014.11.001>). *Theoretical Population Biology*.
- [A Neutrality Test for Detecting Selection on DNA Methylation Using Single Methylation Polymorphism Frequency Spectrum](<https://doi.org/10.1093/gbe/evu271>). *Genome Biology and Evolution*.

### 2015

- [The Relationship between dN/dS and Scaled Selection Coefficients](<https://doi.org/10.1093/molbev/msv003>). *Molecular Biology and Evolution*.
- [Less Is More: An Adaptive Branch-Site Random Effects Model for Efficient Detection of Episodic Diversifying Selection](<https://doi.org/10.1093/molbev/msv022>). *Molecular Biology and Evolution*.
- [Recent Selective Sweeps in North American Drosophila melanogaster Show Signatures of Soft Sweeps](<https://doi.org/10.1371/journal.pgen.1005004>). *PLoS Genetics*. Cited on the roadmap: [H12 and H2/H1 haplotype homozygosity statistics for hard and soft sweeps](../../selective-sweeps-and-haplotype-scans/selective-sweeps/h12-and-h2-h1-haplotype-homozygosity-statistics.md).
- [A simple, semi-deterministic approximation to the distribution of selective sweeps in large populations](<https://doi.org/10.1016/j.tpb.2015.01.004>). *Theoretical Population Biology*.
- [Enhancing the mathematical properties of new haplotype homozygosity statistics for the detection of selective sweeps](<https://doi.org/10.1016/j.tpb.2015.04.001>). *Theoretical Population Biology*.
- [A Composite-Likelihood Method for Detecting Incomplete Selective Sweep from Population Genomic Data](<https://doi.org/10.1534/genetics.115.175380>). *Genetics*.
- [Properties of different selection signature statistics and a new strategy for combining them](<https://doi.org/10.1038/hdy.2015.42>). *Heredity*.
- [Detecting recent selective sweeps while controlling for mutation rate and background selection](<https://doi.org/10.1111/mec.13351>). *Molecular Ecology*.

### 2016

- [S/HIC: Robust Identification of Soft and Hard Sweeps Using Machine Learning](<https://doi.org/10.1371/journal.pgen.1005928>). *PLoS Genetics*. Cited on the roadmap: [Spatially normalized feature vector for soft and hard sweep classification](../../selective-sweeps-and-haplotype-scans/selective-sweeps/spatially-normalized-feature-vector-for-soft-and-hard-sweep-classification.md).
- [Deep Learning for Population Genetic Inference](<https://doi.org/10.1371/journal.pcbi.1004845>). *PLoS Computational Biology*.

### 2017

- [Inference of the Distribution of Selection Coefficients for New Nonsynonymous Mutations Using Large Samples](<https://doi.org/10.1534/genetics.116.197145>). *Genetics*.
- [Inferring Allele Frequency Trajectories from Ancient DNA Indicates That Selection on a Chicken Gene Coincided with Changes in Medieval Husbandry Practices](<https://doi.org/10.1093/molbev/msx142>). *Molecular Biology and Evolution*.
- [Population-genomic inference of the strength and timing of selection against gene flow](<https://doi.org/10.1073/pnas.1616755114>). *Proceedings of the National Academy of Sciences*.
- [Detecting Long-Term Balancing Selection Using Allele Frequency Correlation](<https://doi.org/10.1093/molbev/msx209>). *Molecular Biology and Evolution*.
- [Inference of Distribution of Fitness Effects and Proportion of Adaptive Substitutions from Polymorphism Data](<https://doi.org/10.1534/genetics.117.300323>). *Genetics*. Cited on the roadmap: [Adaptive proportion from a full distribution of fitness effects](../../fitness-effects-and-selection-coefficients/distribution-of-fitness-effects/adaptive-proportion-from-a-full-dfe.md).

### 2018

- [Detecting Signatures of Positive Selection along Defined Branches of a Population Tree Using LSD](<https://doi.org/10.1093/molbev/msy053>). *Molecular Biology and Evolution*.
- [New Methods for Inferring the Distribution of Fitness Effects for INDELs and SNPs](<https://doi.org/10.1093/molbev/msy054>). *Molecular Biology and Evolution*.

### 2019

- [Localizing and Classifying Adaptive Targets with Trend Filtered Regression](<https://doi.org/10.1093/molbev/msy205>). *Molecular biology and evolution*.
- [Inferring the model and onset of natural selection under varying population size from the site frequency spectrum and haplotype structure](<https://doi.org/10.1098/rspb.2018.2541>). *Proceedings of the Royal Society B Biological Sciences*.
- [SSS-test: a novel test for detecting positive selection on RNA secondary structure](<https://doi.org/10.1186/s12859-019-2711-y>). *BMC Bioinformatics*.
- [Distribution of fitness effects of mutations obtained from a simple genetic regulatory network model](<https://doi.org/10.1038/s41598-019-46401-7>). *Scientific Reports*.
- [An approximate full-likelihood method for inferring selection and allele frequency trajectories from DNA sequence data](<https://doi.org/10.1371/journal.pgen.1008384>). *PLoS Genetics*. Cited on the roadmap: [Structured-coalescent hidden Markov model for a local tree under selection](../genealogy-based-inference-of-selection/structured-coalescent-hmm-for-a-local-tree-under-selection.md).
- [Inference of Selection from Genetic Time Series Using Various Parametric Approximations to the Wright-Fisher Model](<https://doi.org/10.1534/g3.119.400778>). *G3 Genes Genomes Genetics*.

### 2020

- [BetaScan2: Standardized Statistics to Detect Balancing Selection Utilizing Substitution Data](<https://doi.org/10.1093/gbe/evaa013>). *Genome Biology and Evolution*.
- [A Likelihood Approach for Uncovering Selective Sweep Signatures from Haplotype Data](<https://doi.org/10.1093/molbev/msaa115>). *Molecular Biology and Evolution*.
- [Models for Eco-Evolutionary Extinction Vortices under Balancing Selection](<https://doi.org/10.1086/712805>). *The American Naturalist*.

### 2021

- [Inferring Genome-Wide Correlations of Mutation Fitness Effects between Populations](<https://doi.org/10.1093/molbev/msab162>). *Molecular Biology and Evolution*.
- [Hunting for Beneficial Mutations: Conditioning on SIFT Scores When Estimating the Distribution of Fitness Effect of New Mutations](<https://doi.org/10.1093/gbe/evab151>). *Genome Biology and Evolution*.
- [Detecting Selection in Multiple Populations by Modeling Ancestral Admixture Components](<https://doi.org/10.1093/molbev/msab294>). *Molecular Biology and Evolution*.
- [BalLeRMix +: mixture model approaches for robust joint identification of both positive selection and long-term balancing selection](<https://doi.org/10.1093/bioinformatics/btab720>). *Bioinformatics*.
- [A Deep-Learning Approach for Inference of Selective Sweeps from the Ancestral Recombination Graph](<https://doi.org/10.1093/molbev/msab332>). *Molecular Biology and Evolution*.

### 2022

- [Haplotype-based inference of the distribution of fitness effects](<https://doi.org/10.1093/genetics/iyac002>). *Genetics*.
- [Convergence of likelihood ratios and estimators for selection in nonneutral Wright–Fisher diffusions](<https://doi.org/10.1111/sjos.12572>). *Scandinavian Journal of Statistics*. Cited on the roadmap: [Asymptotic efficiency of likelihood and Bayesian estimators of the selection coefficient](likelihood-inference-for-selection-in-wright-fisher-diffusions/asymptotic-efficiency-of-likelihood-and-bayesian-estimators-of-the-selection-coefficient.md).
- [A spatially aware likelihood test to detect sweeps from haplotype distributions](<https://doi.org/10.1371/journal.pgen.1010134>). *PLoS Genetics*.
- [A new test suggests hundreds of amino acid polymorphisms in humans are subject to balancing selection](<https://doi.org/10.1371/journal.pbio.3001645>). *PLoS Biology*.

### 2023

- [Estimating linkage disequilibrium and selection from allele frequency trajectories](<https://doi.org/10.1093/genetics/iyac189>). *Genetics*.
- [Developing an Evolutionary Baseline Model for Humans: Jointly Inferring Purifying Selection with Population History](<https://doi.org/10.1093/molbev/msad100>). *Molecular biology and evolution*.
- [A null model for the distribution of fitness effects of mutations](<https://doi.org/10.1073/pnas.2218200120>). *Proceedings of the National Academy of Sciences*.

### 2024

- [A quantitative genetic model of background selection in humans](<https://doi.org/10.1371/journal.pgen.1011144>). *PLoS Genetics*.
- [Fast and Accurate Estimation of Selection Coefficients and Allele Histories from Ancient and Modern DNA](<https://doi.org/10.1093/molbev/msae156>). *Molecular Biology and Evolution*.
- [Scalable CNN-based classification of selective sweeps using derived allele frequencies](<https://doi.org/10.1093/bioinformatics/btae385>). *Bioinformatics*.
- [Modeling recent positive selection using identity-by-descent segments](<https://doi.org/10.1016/j.ajhg.2024.08.023>). *American journal of human genetics*.

### 2025

- [Detection of domestication signals through the analysis of the full distribution of fitness effects](<https://doi.org/10.24072/pcjournal.540>). *Peer Community Journal*.

### 2026

- [Selective sweep probabilities in spatially expanding populations](<https://doi.org/10.1038/s41467-026-69363-7>). *Nature Communications*.
- [A model for background selection in nonequilibrium populations](<https://doi.org/10.1093/genetics/iyag081>). *Genetics*.
