# Genealogies conditioned on a pedigree

Two unlinked loci in one individual still share the same population pedigree. A model that averages over possible pedigrees and a model that conditions on one pedigree need not give the same uncertainty. Mendelian segregation randomizes the genealogies along the fixed pedigree; it does not resample the pedigree independently at every locus.

This distinction is visible in diploid models with selfing. The unconditional pairwise coalescence-time law can be simple even when the conditional law depends on a random ancestral graph. The extent to which averaging recovers the conditional behavior depends on how outcrossing probabilities scale with population size. An unconditional law for one locus does not establish independence across loci.

## Depends on

- [Inbreeding coefficient under partial self-fertilization](inbreeding-under-partial-selfing.md)
- [Pairwise coalescence time given the pedigree in a diploid Moran model with selfing](pedigree-conditioned-coalescence-under-selfing/pairwise-coalescence-time-given-the-pedigree-in-a-diploid-moran-model-with-selfing.md)

## Sources

- [Gene Genealogies Within a Fixed Pedigree, and the Robustness of Kingman’s Coalescent](<https://doi.org/10.1534/genetics.111.135574>), abstract (the population pedigree treated as a fixed parameter; differences from the standard coalescent apparent within about $\log_2 N$ generations and disappearing deeper in the past). Conditional genealogies on a shared diploid pedigree.
- [Conditional gene genealogies given the population pedigree for a diploid Moran model with selfing](<https://doi.org/10.1016/j.tpb.2025.05.003>), abstract (diploid Moran model with selfing; the conditional law of the pairwise coalescence time given the random pedigree converges, with three regimes: partial selfing, limited outcrossing, negligible outcrossing). Conditional and unconditional pairwise coalescence times under selfing.

## Reading list

These 100 publications are ordered by year. A link to a mathematical article identifies a related result; the other citations are not additional graph nodes or proof dependencies.

### 2002

- [Likelihood-Based Estimation of the Effective Population Size Using Temporal Changes in Allele Frequencies: A Genealogical Approach](<https://doi.org/10.1093/genetics/160.2.741>). *Genetics*.

### 2003

- [Estimating Effective Population Size and Migration Rates From Genetic Samples Over Space and Time](<https://doi.org/10.1093/genetics/163.1.429>). *Genetics*.
- [Maximum-Likelihood and Markov Chain Monte Carlo Approaches to Estimate Inbreeding and Effective Size From Allele Frequency Changes](<https://doi.org/10.1093/genetics/164.3.1189>). *Genetics*.
- [Selection and Drift in Subdivided Populations: A Straightforward Method for Deriving Diffusion Approximations and Applications Involving Dominance, Selfing and Local Extinctions](<https://doi.org/10.1093/genetics/165.4.2153>). *Genetics*.

### 2004

- [Emergence of cooperation and evolutionary stability in finite populations](<https://doi.org/10.1038/nature02414>). *Nature*. Cited on the roadmap: [The one-third rule for weak selection in the Moran process](../../genetic-drift-and-discrete-models/moran-model/one-third-rule-under-weak-selection.md).
- [Population Genetics of Polymorphism and Divergence for Diploid Selection Models With Arbitrary Dominance](<https://doi.org/10.1534/genetics.103.024745>). *Genetics*.
- [The Population Genetic Theory of Hidden Variation and Genetic Robustness](<https://doi.org/10.1534/genetics.104.029173>). *Genetics*.

### 2005

- [Representation Theorems for Interacting Moran Models, Interacting Fisher-Wrighter Diffusions and Applications](<https://doi.org/10.1214/ejp.v10-290>). *Electronic Journal of Probability*.

### 2006

- [Exact coalescent for the Wright–Fisher model](<https://doi.org/10.1016/j.tpb.2005.11.005>). *Theoretical Population Biology*.
- [Estimating Selection on Nonsynonymous Mutations](<https://doi.org/10.1534/genetics.105.047217>). *Genetics*.
- [Non-equilibrium theory of the allele frequency spectrum](<https://doi.org/10.1016/j.tpb.2006.06.005>). *Theoretical Population Biology*.

### 2008

- [Inference of structure in subdivided populations at low levels of genetic differentiation—the correlated allele frequencies model revisited](<https://doi.org/10.1093/bioinformatics/btn419>). *Bioinformatics*.

### 2009

- [A coalescent dual process in a Moran model with genic selection](<https://doi.org/10.1016/j.tpb.2009.03.004>). *Theoretical Population Biology*.
- [Estimation of Allele Frequencies From High-Coverage Genome-Sequencing Projects](<https://doi.org/10.1534/genetics.109.100479>). *Genetics*.
- [Multi-locus match probability in a finite population: a fundamental difference between the Moran and Wright–Fisher models](<https://doi.org/10.1093/bioinformatics/btp227>). *Bioinformatics*.
- [Modeling Multiallelic Selection Using a Moran Model](<https://doi.org/10.1534/genetics.108.089474>). *Genetics*.
- [Inferring the Joint Demographic History of Multiple Populations from Multidimensional SNP Frequency Data](<https://doi.org/10.1371/journal.pgen.1000695>). *PLoS Genetics*. Cited on the roadmap: [Multi-population diffusion for the joint allele-frequency density](../../diffusion-theory/poisson-random-field-model/multipopulation-diffusion-with-migration-and-admixture.md).

### 2010

- [The Number of Alleles at a Microsatellite Defines the Allele Frequency Spectrum and Facilitates Fast Accurate Estimation of](<https://doi.org/10.1093/molbev/msq164>). *Molecular Biology and Evolution*.
- [A Principled Approach to Deriving Approximate Conditional Sampling Distributions in Population Genetics Models with Recombination](<https://doi.org/10.1534/genetics.110.117986>). *Genetics*.

### 2011

- [Estimation of allele frequency and association mapping using next-generation sequencing data](<https://doi.org/10.1186/1471-2105-12-231>). *BMC Bioinformatics*.
- [Generalized population models and the nature of genetic drift](<https://doi.org/10.1016/j.tpb.2011.06.004>). *Theoretical Population Biology*.
- [The fixation probability of a beneficial mutation in a geographically structured population](<https://doi.org/10.1088/1367-2630/13/7/073020>). *New Journal of Physics*.
- [A Population Genetics-Phylogenetics Approach to Inferring Natural Selection in Coding Sequences](<https://doi.org/10.1371/journal.pgen.1002395>). *PLoS Genetics*.
- [The joint allele frequency spectrum of multiple populations: A coalescent theory approach](<https://doi.org/10.1016/j.tpb.2011.11.004>). *Theoretical Population Biology*.

### 2012

- [A Simple Method for Finding Explicit Analytic Transition Densities of Diffusion Processes with General Diploid Selection](<https://doi.org/10.1534/genetics.111.136929>). *Genetics*. Cited on the roadmap: [Truncation error of spectral expansions of Wright–Fisher transition densities](../../diffusion-theory/numerical-analysis-of-wright-fisher-equations/truncation-error-of-spectral-expansions.md).
- [Gene Genealogies Within a Fixed Pedigree, and the Robustness of Kingman’s Coalescent](<https://doi.org/10.1534/genetics.111.135574>). *Genetics*.
- [Effect of Chromosomal Instability on the Mutation-Selection Balance in Unicellular Populations](<https://doi.org/10.1371/journal.pone.0026513>). *PLoS ONE*.
- [SNP Calling, Genotype Calling, and Sample Allele Frequency Estimation from New-Generation Sequencing Data](<https://doi.org/10.1371/journal.pone.0037558>). *PLoS ONE*.
- [Inference of Population Splits and Mixtures from Genome-Wide Allele Frequency Data](<https://doi.org/10.1371/journal.pgen.1002967>). *PLoS Genetics*. Cited on the roadmap: [TreeMix composite likelihood](../../../population-structure/admixture-graph-models/gaussian-surrogate-of-the-drift-model/treemix-composite-likelihood.md).
- [Inferring Population Histories Using Genome-Wide Allele Frequency Data](<https://doi.org/10.1093/molbev/mss257>). *Molecular Biology and Evolution*.

### 2013

- [Radial Domany-Kinzel models with mutation and selection](<https://doi.org/10.1103/physreve.87.012103>). *Physical Review E*.
- [Estimating Selection Coefficients in Spatially Structured Populations from Time Series Data of Allele Frequencies](<https://doi.org/10.1534/genetics.112.147611>). *Genetics*.
- [Wright–Fisher diffusion with negative mutation rates](<https://doi.org/10.1214/11-aop704>). *The Annals of Probability*.
- [Inferring Admixture Histories of Human Populations Using Linkage Disequilibrium](<https://doi.org/10.1534/genetics.112.147330>). *Genetics*.
- [Robust Identification of Local Adaptation from Allele Frequencies](<https://doi.org/10.1534/genetics.113.152462>). *Genetics*.
- [The Moran model with selection: Fixation probabilities, ancestral lines, and an alternative particle representation](<https://doi.org/10.1016/j.tpb.2013.09.009>). *Theoretical Population Biology*. Cited on the roadmap: [Ancestor law and fixation probabilities in the labelled Moran model](../../genetic-drift-and-discrete-models/moran-model/labelled-moran-model-with-selection/ancestor-law-in-the-labelled-moran-model.md).
- [Robust Demographic Inference from Genomic and SNP Data](<https://doi.org/10.1371/journal.pgen.1003905>). *PLoS Genetics*. Cited on the roadmap: [Simulation-based composite likelihood of the site frequency spectrum](../../../coalescent-theory/site-frequency-spectrum/expected-site-frequency-spectrum/simulation-based-sfs-composite-likelihood.md).

### 2014

- [General Triallelic Frequency Spectrum Under Demographic Models with Variable Population Size](<https://doi.org/10.1534/genetics.113.158584>). *Genetics*.
- [Critical population and error threshold on the sharp peak landscape for a Moran model](<https://doi.org/10.1090/memo/1096>). *Memoirs of the American Mathematical Society*.
- [Universality of fixation probabilities in randomly structured populations](<https://doi.org/10.1038/srep06692>). *Scientific Reports*. Cited on the roadmap: [Universality of Moran fixation on random graphs](../../../population-dynamics/isothermal-theorem-for-evolutionary-graph-dynami/universality-of-moran-fixation-on-random-graphs.md).
- [Fast and accurate site frequency spectrum estimation from low coverage sequence data](<https://doi.org/10.1093/bioinformatics/btu725>). *Bioinformatics*.
- [A novel spectral method for inferring general diploid selection from time series genetic data](<https://doi.org/10.1214/14-aoas764>). *The Annals of Applied Statistics*.

### 2015

- [Efficient inference of population size histories and locus-specific mutation rates from large-sample genomic variation data](<https://doi.org/10.1101/gr.178756.114>). *Genome Research*.
- [Fast individual ancestry inference from DNA sequence data leveraging allele frequencies for multiple populations](<https://doi.org/10.1186/s12859-014-0418-7>). *BMC Bioinformatics*.
- [Stationary solutions for metapopulation Moran models with mutation and selection](<https://doi.org/10.1103/physreve.91.032711>). *Physical Review E*.
- [Multi-locus Analysis of Genomic Time Series Data from Experimental Evolution](<https://doi.org/10.1371/journal.pgen.1005069>). *PLoS Genetics*. Cited on the roadmap: [Gaussian-process likelihood for pooled-sequencing time series](../../genetic-drift-and-discrete-models/wright-fisher-markov-chain/gaussian-process-approximation-of-multi-locus-wright-fisher-time-series/gaussian-process-likelihood-for-pooled-sequencing-time-series.md).
- [Critical population and error threshold on the sharp peak landscape for the Wright–Fisher model](<https://doi.org/10.1214/14-aap1039>). *The Annals of Applied Probability*.
- [PoMo: An Allele Frequency-Based Approach for Species Tree Estimation](<https://doi.org/10.1093/sysbio/syv048>). *Systematic Biology*.
- [Inference Under a Wright-Fisher Model Using an Accurate Beta Approximation](<https://doi.org/10.1534/genetics.115.179606>). *Genetics*.
- [Inference of Super-exponential Human Population Growth via Efficient Computation of the Site Frequency Spectrum for Generalized Models](<https://doi.org/10.1534/genetics.115.180570>). *Genetics*.
- [Testing for Ancient Selection Using Cross-population Allele Frequency Differentiation](<https://doi.org/10.1534/genetics.115.178095>). *Genetics*.
- [Interpretation and approximation tools for big, dense Markov chain transition matrices in population genetics](<https://doi.org/10.1186/s13015-015-0061-5>). *Algorithms for Molecular Biology*.
- [The aggregate site frequency spectrum for comparative population genomic inference](<https://doi.org/10.1111/mec.13447>). *Molecular Ecology*.
- [Accounting for genotype uncertainty in the estimation of allele frequencies in autopolyploids](<https://doi.org/10.1111/1755-0998.12493>). *Molecular Ecology Resources*.

### 2016

- [An individual-based model for the Lenski experiment, and the deceleration of the relative fitness](<https://doi.org/10.1016/j.spa.2016.01.009>). *Stochastic Processes and their Applications*. Cited on the roadmap: [Kingman limit of the neutral serial-transfer Cannings model](../../selection-and-mutation/haldane-s-survival-probability-of-a-beneficial-m/serial-transfer-model-of-the-lenski-experiment/kingman-limit-of-the-serial-transfer-cannings-model.md).
- [Bayesian Inference of Natural Selection from Allele Frequency Time Series](<https://doi.org/10.1534/genetics.116.187278>). *Genetics*.
- [Inferring the Frequency Spectrum of Derived Variants to Quantify Adaptive Molecular Evolution in Protein-Coding Genes of Drosophila melanogaster](<https://doi.org/10.1534/genetics.116.188102>). *Genetics*.
- [Stationary Stability for Evolutionary Dynamics in Finite Populations](<https://doi.org/10.3390/e18090316>). *Entropy*.
- [Estimating the Effective Population Size from Temporal Allele Frequency Changes in Experimental Evolution](<https://doi.org/10.1534/genetics.116.191197>). *Genetics*.
- [Joint Prediction of the Effective Population Size and the Rate of Fixation of Deleterious Mutations](<https://doi.org/10.1534/genetics.116.188250>). *Genetics*.

### 2017

- [Fixation Probability in a Haploid-Diploid Population](<https://doi.org/10.1534/genetics.116.192856>). *Genetics*.
- [Mathematical Properties of a Class of Integro-differential Models from Population Genetics](<https://doi.org/10.1137/16m1108224>). *SIAM Journal on Applied Mathematics*.
- [Exact simulation of the Wright–Fisher diffusion](<https://doi.org/10.1214/16-aap1236>). *The Annals of Applied Probability*. Cited on the roadmap: [Alternating-series bounds for the line-of-descent probabilities](../../diffusion-theory/transition-densities-of-wright-fisher-diffusions/alternating-series-bounds-for-q-n-t.md).
- [Inferring Demographic History Using Two-Locus Statistics](<https://doi.org/10.1534/genetics.117.201251>). *Genetics*. Cited on the roadmap: [Two-locus frequency spectrum and its composite likelihood](../../diffusion-theory/poisson-random-field-model/two-locus-frequency-spectrum-and-its-composite-likelihood.md).
- [Inferring the Joint Demographic History of Multiple Populations: Beyond the Diffusion Approximation](<https://doi.org/10.1534/genetics.117.200493>). *Genetics*. Cited on the roadmap: [Jackknife moment closure under selection](../../diffusion-theory/wright-fisher-diffusion/substitutions-and-frequency-spectrum-dynamics/moment-equations-for-the-sample-frequency-spectrum/jackknife-moment-closure-under-selection.md).
- [Mapping of the stochastic Lotka-Volterra model to models of population genetics and game theory](<https://doi.org/10.1103/physreve.96.022416>). *Physical review. E*.

### 2018

- [Non-parametric estimation of population size changes from the site frequency spectrum](<https://doi.org/10.1515/sagmb-2017-0061>). *Statistical Applications in Genetics and Molecular Biology*.
- [Fixation probabilities in populations under demographic fluctuations](<https://doi.org/10.1007/s00285-018-1251-9>). *Journal of Mathematical Biology*. Cited on the roadmap: [Weak-selection fixation probability in a competitive Lotka–Volterra diffusion](../../diffusion-theory/fixation-under-demographic-fluctuations/weak-selection-fixation-probability-in-a-competitive-lotka-volterra-diffusion.md).
- [Modeling SNP array ascertainment with Approximate Bayesian Computation for demographic inference](<https://doi.org/10.1038/s41598-018-28539-y>). *Scientific Reports*.
- [Geometry of the Sample Frequency Spectrum and the Perils of Demographic Inference](<https://doi.org/10.1534/genetics.118.300733>). *Genetics*. Cited on the roadmap: [Geometry of the expected SFS under piecewise-constant demography](../../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/geometry-of-the-expected-site-frequency-spectrum/sfs-manifolds-of-piecewise-constant-demographies.md).
- [The stationary distribution of a sample from the Wright–Fisher diffusion model with general small mutation rates](<https://doi.org/10.1007/s00285-018-1306-y>). *Journal of Mathematical Biology*.

### 2019

- [Allele frequency‐free inference of close familial relationships from genotypes or low‐depth sequencing data](<https://doi.org/10.1111/mec.14954>). *Molecular Ecology*.
- [Motion, fixation probability and the choice of an evolutionary process](<https://doi.org/10.1371/journal.pcbi.1007238>). *PLoS Computational Biology*.
- [A Computational Approach for Modeling the Allele Frequency Spectrum of Populations with Arbitrarily Varying Size](<https://doi.org/10.1016/j.gpb.2019.06.002>). *Genomics Proteomics & Bioinformatics*.

### 2020

- [Inferring the Demographic History of Inbred Species from Genome-Wide SNP Frequency Data](<https://doi.org/10.1093/molbev/msaa042>). *Molecular Biology and Evolution*.
- [Signatures of Introgression across the Allele Frequency Spectrum](<https://doi.org/10.1093/molbev/msaa239>). *Molecular Biology and Evolution*.
- [Detecting and Quantifying Natural Selection at Two Linked Loci from Time Series Data of Allele Frequencies with Forward-in-Time Simulations](<https://doi.org/10.1534/genetics.120.303463>). *Genetics*. Cited on the roadmap: [Two-locus Wright–Fisher diffusion with selection and an explicit diffusion coefficient](../../../detecting-selection/selection-from-allele-frequency-time-series/two-locus-wright-fisher-diffusion-with-selection.md).
- [Estimation of Natural Selection and Allele Age from Time Series Allele Frequency Data Using a Novel Likelihood-Based Approach](<https://doi.org/10.1534/genetics.120.303400>). *Genetics*.
- [Taming the diffusion approximation through a controlling-factor WKB method](<https://doi.org/10.1103/physreve.102.062410>). *Physical review. E*.

### 2021

- [Fixation probabilities in evolutionary dynamics under weak selection](<https://doi.org/10.1007/s00285-021-01568-4>). *Journal of Mathematical Biology*. Cited on the roadmap: [Reproductive values and neutral fixation probability](../../genetic-drift-and-discrete-models/moran-model/weak-selection-fixation-probabilities/reproductive-value-and-neutral-fixation.md).
- [Exact simulation of coupled Wright–Fisher diffusions](<https://doi.org/10.1017/apr.2021.9>). *Advances in Applied Probability*.

### 2022

- [Correcting Bias in Allele Frequency Estimates Due to an Observation Threshold: A Markov Chain Analysis](<https://doi.org/10.1093/gbe/evac047>). *Genome Biology and Evolution*.
- [General selection models: Bernstein duality and minimal ancestral structures](<https://doi.org/10.1214/21-aap1683>). *The Annals of Applied Probability*. Cited on the roadmap: [Minimal selection decompositions of a polynomial drift](../../diffusion-theory/fleming-viot-processes/lambda-xi-fleming-viot-and-poisson-dirichlet-models/lambda-wright-fisher-processes-with-polynomial-selection/minimal-selection-decompositions-of-a-polynomial-drift.md).
- [Population genetics of transposable element load: A mechanistic account of observed overdispersion](<https://doi.org/10.1371/journal.pone.0270839>). *PLoS ONE*.
- [Lines of descent in the deterministic mutation–selection model with pairwise interaction](<https://doi.org/10.1214/21-aap1736>). *The Annals of Applied Probability*. Cited on the roadmap: [Equilibria of the mutation–selection equation with pairwise interaction](../../selection-and-mutation/mutation-selection-balance/mutation-selection-with-pairwise-interaction/equilibria-of-the-mutation-selection-equation-with-pairwise-interaction.md).
- [Estimation of site frequency spectra from low-coverage sequencing data using stochastic EM reduces overfitting, runtime, and memory usage](<https://doi.org/10.1093/genetics/iyac148>). *Genetics*.

### 2023

- [Scaling the discrete-time Wright–Fisher model to biobank-scale datasets](<https://doi.org/10.1093/genetics/iyad168>). *Genetics*.
- [Combinatorics of ancestral lines for a Wright–Fisher diffusion with selection in a Lévy environment](<https://doi.org/10.1214/23-aap1936>). *The Annals of Applied Probability*.

### 2024

- [On the fixation probability of an advantageous allele in a population with skewed offspring distribution](<https://doi.org/10.1214/24-ejp1198>). *Electronic Journal of Probability*. Cited on the roadmap: [Fixation probability of a beneficial allele under Beta-coalescent reproduction](../../selection-and-mutation/haldane-s-survival-probability-of-a-beneficial-m/fixation-under-skewed-offspring-distributions/fixation-probability-of-a-beneficial-allele-under-beta-coalescent-reproduction.md).
- [Bernoulli factories and duality in Wright–Fisher and Allen–Cahn models of population genetics](<https://doi.org/10.1016/j.tpb.2024.01.002>). *Theoretical Population Biology*. Cited on the roadmap: [Bernoulli factory duality for frequency-dependent Wright–Fisher diffusions](../../diffusion-theory/wright-fisher-semigroup-and-moment-duality/bernoulli-factory-duality-for-wright-fisher-models/bernoulli-factory-duality-for-frequency-dependent-wright-fisher-diffusions.md).
- [The ancestral selection graph for a Λ -asymmetric Moran model](<https://doi.org/10.1016/j.tpb.2024.02.010>). *Theoretical Population Biology*. Cited on the roadmap: [Λ-asymmetric Moran model and its ancestral selection graph](../../../coalescent-theory/multiple-merger-coalescents/lambda-asymmetric-ancestral-selection-graph/lambda-asymmetric-moran-model-and-its-ancestral-selection-graph.md).
- [Computationally Efficient Demographic History Inference from Allele Frequencies with Supervised Machine Learning](<https://doi.org/10.1093/molbev/msae077>). *Molecular Biology and Evolution*.
- [A Wright–Fisher graph model and the impact of directional selection on genetic variation](<https://doi.org/10.1016/j.tpb.2024.07.004>). *Theoretical Population Biology*. Cited on the roadmap: [Stationary distribution of the Wright–Fisher graph model](../../diffusion-theory/wright-fisher-diffusion-with-selection-and-mutat/wright-fisher-graph-model/stationary-distribution-of-the-wright-fisher-graph-model.md).
- [FST and genetic diversity in an island model with background selection](<https://doi.org/10.1371/journal.pgen.1011225>). *PLoS Genetics*.
- [Bridging Wright–Fisher and Moran models](<https://doi.org/10.1016/j.jtbi.2024.112030>). *Journal of Theoretical Biology*.

### 2025

- [Conditional gene genealogies given the population pedigree for a diploid Moran model with selfing](<https://doi.org/10.1016/j.tpb.2025.05.003>). *Theoretical Population Biology*. Cited on the roadmap: [Pairwise coalescence time given the pedigree in a diploid Moran model with selfing](pedigree-conditioned-coalescence-under-selfing/pairwise-coalescence-time-given-the-pedigree-in-a-diploid-moran-model-with-selfing.md).
- [Estimating allele frequencies, ancestry proportions and genotype likelihoods in the presence of mapping bias](<https://doi.org/10.1093/g3journal/jkaf172>). *G3 Genes Genomes Genetics*.
- [Mutation–selection–drift balance models of complex diseases](<https://doi.org/10.1093/genetics/iyaf220>). *Genetics*.
- [A two-size Wright–Fisher model: asymptotic analysis via uniform renewal theory](<https://doi.org/10.1016/j.spa.2025.104812>). *Stochastic Processes and their Applications*. Cited on the roadmap: [Diffusion limit of the two-size Wright-Fisher model](../../diffusion-theory/wright-fisher-diffusion/two-size-wright-fisher-model/diffusion-limit-of-the-two-size-wright-fisher-model.md).
- [A general framework for branch length estimation in Ancestral Recombination Graphs](<https://doi.org/10.1073/pnas.2504461122>). *Proceedings of the National Academy of Sciences*.
