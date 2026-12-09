# Purity, ploidy and copy-number mixtures: what bulk tumour sequencing identifies

Bulk tumour sequencing observes a mixture of normal and cancer genomes, so purity and ploidy enter through an observation model. With purity $\alpha$, cancer-cell ploidy $\tau$ and local copy number $q$, the relative copy ratio $R=(\alpha q+2(1-\alpha))/(\alpha\tau+2(1-\alpha))$ is affine in $q$, and on $0<\alpha\le1$, $\tau>0$ the map from $(\alpha,\tau)$ to the slope and intercept of that line is a bijection [Purity and ploidy are identifiable from the copy-ratio slope and intercept](tumour-purity-ploidy-and-copy-ratio-algebra/bij-on-slope-intercept.md). Data give ratios at finitely many segments with unknown copy numbers rather than the line itself, and $R(\alpha/(2-\alpha),2\tau,2q)=R(\alpha,\tau,q)$, so a genome-doubled solution with a different purity fits the same ratios [Genome doubling leaves copy ratios unchanged](tumour-purity-ploidy-and-copy-ratio-algebra/copy-ratio-doubling.md). Integer copy numbers, allelic fractions and bounds on copy number are the extra information that selects among such solutions.

With several cancer subpopulations, a read-depth vector $r$ over $m$ genomic intervals is modelled as multinomial with cell probabilities $p=C\mu/\lVert C\mu\rVert_1$, where the columns of $C$ hold integer interval copy numbers for each genome and $\mu$ is the mixing vector. Only $p$ is identifiable: distinct pairs $(C,\mu)$ with the same normalized product have the same likelihood for every $r$. For a fixed count matrix the feasible set is the convex hull of the normalized columns, so maximum likelihood is a disjunction of convex programs, one per admissible $C$, whose number grows exponentially in $m$ and in the number of genomes [Multinomial read-depth model of a tumour genome mixture](../tumour-phylogenies-and-clonal-evolution/minimum-uncovering-branching/subclonal-trees-and-copy-number-decomposition/maximum-likelihood-mixture-decomposition-of-tumour-copy-number/multinomial-read-depth-model-of-a-tumour-genome-mixture.md).

Non-uniqueness persists one level up, in phylogenetic deconvolution. Under the perfect phylogeny mixture model, observed mutation frequencies are mixtures of the leaves of an unobserved tree, and the combinatorial problem typically has several solutions; counting them exactly is #P-complete, hard to approximate within a constant factor, and uniform sampling of solutions is hard as well. A unique optimum returned by one fitting procedure is therefore not evidence of identifiability: the solution set, or a bound on its size, is the object to report beside any single tree or mixture.

## Depends on

- [Purity and ploidy are identifiable from the copy-ratio slope and intercept](tumour-purity-ploidy-and-copy-ratio-algebra/bij-on-slope-intercept.md)
- [Genome doubling leaves copy ratios unchanged](tumour-purity-ploidy-and-copy-ratio-algebra/copy-ratio-doubling.md)
- [Multinomial read-depth model of a tumour genome mixture](../tumour-phylogenies-and-clonal-evolution/minimum-uncovering-branching/subclonal-trees-and-copy-number-decomposition/maximum-likelihood-mixture-decomposition-of-tumour-copy-number/multinomial-read-depth-model-of-a-tumour-genome-mixture.md)

## Sources

- [THetA: inferring intra-tumor heterogeneity from high-throughput DNA sequencing data](<https://doi.org/10.1186/gb-2013-14-7-r80>), Materials and methods, Equations 1–6 and Theorem 1. Multinomial read-depth model of a tumour genome mixture, identifiability of only the normalized product, and reduction of maximum likelihood to one convex program per interval count matrix.
- [Implications of non-uniqueness in phylogenetic deconvolution of bulk DNA samples of tumors](<https://doi.org/10.1186/s13015-019-0155-6>), author abstract (Background and Results). The perfect phylogeny mixture problem typically has multiple solutions; exact counting is #P-complete and hard to approximate, and uniform sampling of solutions is hard.
- [AbsCN-seq: a statistical method to estimate tumor purity, ploidy and absolute copy numbers from next-generation sequencing data](<https://doi.org/10.1093/bioinformatics/btt759>), author abstract (Motivation). Because the specimen mixes tumour and normal cells, purity and ploidy must be estimated jointly with absolute copy numbers in whole numbers.

## Reading list

These 100 publications are ordered by year. A link to a mathematical article identifies a related result; the other citations are not additional graph nodes or proof dependencies.

### 2007

- [RECONSTRUCTING TUMOR PHYLOGENIES FROM HETEROGENEOUS SINGLE-CELL DATA](<https://doi.org/10.1142/s021972000700259x>). *Journal of Bioinformatics and Computational Biology*.

### 2009

- [Bayesian DNA copy number analysis](<https://doi.org/10.1186/1471-2105-10-10>). *BMC Bioinformatics*.
- [PICNIC: an algorithm to predict absolute allelic copy number variation with microarray cancer data](<https://doi.org/10.1093/biostatistics/kxp045>). *Biostatistics*.
- [CMDS: a population-based method for identifying recurrent DNA copy number aberrations in cancer from high-resolution data](<https://doi.org/10.1093/bioinformatics/btp708>). *Bioinformatics*.

### 2010

- [Identifying cancer driver genes in tumor genome sequencing studies](<https://doi.org/10.1093/bioinformatics/btq630>). *Bioinformatics*.
- [Applying unmixing to gene expression data for tumor phylogeny inference](<https://doi.org/10.1186/1471-2105-11-42>). *BMC Bioinformatics*.
- [TumorBoost: Normalization of allele-specific tumor copy numbers from a single pair of tumor-normal genotyping microarrays](<https://doi.org/10.1186/1471-2105-11-245>). *BMC Bioinformatics*.
- [A statistical approach for detecting genomic aberrations in heterogeneous tumor samples from single nucleotide polymorphism genotyping data](<https://doi.org/10.1186/gb-2010-11-9-r92>). *Genome biology*.
- [Bayesian Random Segmentation Models to Identify Shared Copy Number Aberrations for Array CGH Data](<https://doi.org/10.1198/jasa.2010.ap09250>). *Journal of the American Statistical Association*.

### 2011

- [Estimation of rearrangement phylogeny for cancer genomes](<https://doi.org/10.1101/gr.118414.110>). *Genome Research*.

### 2012

- [Efficient methods for identifying mutated driver pathways in cancer](<https://doi.org/10.1093/bioinformatics/bts564>). *Bioinformatics (Oxford, England)*.

### 2013

- [Pattern discovery and cancer gene identification in integrated cancer genomic data](<https://doi.org/10.1073/pnas.1208949110>). *Proceedings of the National Academy of Sciences*.
- [EMu: probabilistic inference of mutational processes and their localization in the cancer genome](<https://doi.org/10.1186/gb-2013-14-4-r39>). *Genome biology*.
- [Simultaneous Identification of Multiple Driver Pathways in Cancer](<https://doi.org/10.1371/journal.pcbi.1003054>). *PLoS Computational Biology*.
- [PurBayes: estimating tumor cellularity and subclonality in next-generation sequencing data](<https://doi.org/10.1093/bioinformatics/btt293>). *Bioinformatics*.
- [THetA: inferring intra-tumor heterogeneity from high-throughput DNA sequencing data](<https://doi.org/10.1186/gb-2013-14-7-r80>). *Genome biology*. Cited on the roadmap: [Multinomial read-depth model of a tumour genome mixture](../tumour-phylogenies-and-clonal-evolution/minimum-uncovering-branching/subclonal-trees-and-copy-number-decomposition/maximum-likelihood-mixture-decomposition-of-tumour-copy-number/multinomial-read-depth-model-of-a-tumour-genome-mixture.md).
- [OncoSNP-SEQ: a statistical approach for the identification of somatic copy number alterations from next-generation sequencing of cancer genomes](<https://doi.org/10.1093/bioinformatics/btt416>). *Bioinformatics*.

### 2014

- [AbsCN-seq: a statistical method to estimate tumor purity, ploidy and absolute copy numbers from next-generation sequencing data](<https://doi.org/10.1093/bioinformatics/btt759>). *Bioinformatics (Oxford, England)*.
- [Inferring clonal evolution of tumors from single nucleotide somatic mutations](<https://doi.org/10.1186/1471-2105-15-35>). *BMC Bioinformatics*.
- [Modeling Mutual Exclusivity of Cancer Mutations](<https://doi.org/10.1371/journal.pcbi.1003503>). *PLoS Computational Biology*.
- [High-Definition Reconstruction of Clonal Composition in Cancer](<https://doi.org/10.1016/j.celrep.2014.04.055>). *Cell Reports*.
- [TITAN: inference of copy number architectures in clonal cell populations from tumor whole-genome sequence data](<https://doi.org/10.1101/gr.180281.114>). *Genome Research*.
- [e-Driver: a novel method to identify protein regions driving cancer](<https://doi.org/10.1093/bioinformatics/btu499>). *Bioinformatics*.
- [Identification of Allelic Imbalance with a Statistical Model for Subtle Genomic Mosaicism](<https://doi.org/10.1371/journal.pcbi.1003765>). *PLoS Computational Biology*.

### 2015

- [Clonality inference in multiple tumor samples using phylogeny](<https://doi.org/10.1093/bioinformatics/btv003>). *Bioinformatics*.
- [A Big Bang model of human colorectal tumor growth](<https://doi.org/10.1038/ng.3214>). *Nature genetics*. Cited on the roadmap: [Gland-fission cellular automaton with Gaussian fitness changes](../age-structured-microlesion-model-of-tumour-growth/big-bang-model-of-tumour-growth/gland-fission-cellular-automaton-with-gaussian-fitness-changes.md).
- [BitPhylogeny: a probabilistic framework for reconstructing intra-tumor phylogenies](<https://doi.org/10.1186/s13059-015-0592-6>). *Genome biology*.
- [Systematic identification of cancer driving signaling pathways based on mutual exclusivity of genomic alterations](<https://doi.org/10.1186/s13059-015-0612-6>). *Genome biology*.
- [MAD Bayes for Tumor Heterogeneity—Feature Allocation With Exponential Family Sampling](<https://doi.org/10.1080/01621459.2014.995794>). *Journal of the American Statistical Association*.
- [Fast and scalable inference of multi-sample cancer lineages](<https://doi.org/10.1186/s13059-015-0647-8>). *Genome biology*.
- [A Bayesian feature allocation model for tumor heterogeneity](<https://doi.org/10.1214/15-aoas817>). *The Annals of Applied Statistics*.
- [Reconstruction of clonal trees and tumor composition from multi-sample sequencing data](<https://doi.org/10.1093/bioinformatics/btv261>). *Bioinformatics*.
- [TiMEx: a waiting time model for mutually exclusive cancer alterations](<https://doi.org/10.1093/bioinformatics/btv400>). *Bioinformatics*.
- [CoMEt: a statistical approach to identify combinations of mutually exclusive alterations in cancer](<https://doi.org/10.1186/s13059-015-0700-7>). *Genome biology*.
- [Identifying Driver Genomic Alterations in Cancers by Searching Minimum-Weight, Mutually Exclusive Sets](<https://doi.org/10.1371/journal.pcbi.1004257>). *PLoS Computational Biology*.
- [SubClonal Hierarchy Inference from Somatic Mutations: Automatic Reconstruction of Cancer Evolutionary Trees from Multi-region Next Generation Sequencing](<https://doi.org/10.1371/journal.pcbi.1004416>). *PLoS Computational Biology*.
- [Systematic analysis of somatic mutations impacting gene expression in 12 tumour types](<https://doi.org/10.1038/ncomms9554>). *Nature communications*.
- [SAAS-CNV: A Joint Segmentation Approach on Aggregated and Allele Specific Signals for the Identification of Somatic Copy Number Alterations with Next-Generation Sequencing Data](<https://doi.org/10.1371/journal.pcbi.1004618>). *PLoS Computational Biology*.
- [On the Sample Complexity of Cancer Pathways Identification](<https://doi.org/10.1089/cmb.2015.0100>). *Journal of Computational Biology*.

### 2016

- [Quantifying Clonal and Subclonal Passenger Mutations in Cancer Evolution](<https://doi.org/10.1371/journal.pcbi.1004731>). *PLoS Computational Biology*. Cited on the roadmap: [Expected numbers of clonal and subclonal passenger mutations](../cancer-cell-fraction-estimation/tumour-evolution-and-clonal-dynamics/neutral-passenger-mutations-in-clonal-expansion/expected-numbers-of-clonal-and-subclonal-passenger-mutations.md).
- [A weighted exact test for mutually exclusive mutations in cancer](<https://doi.org/10.1093/bioinformatics/btw462>). *Bioinformatics*.
- [Complexity and Algorithms for Finding a Perfect Phylogeny from Mixed Tumor Samples](<https://doi.org/10.1109/tcbb.2016.2606620>). *IEEE Transactions on Computational Biology and Bioinformatics*.
- [A novel independence test for somatic alterations in cancer shows that biology drives mutual exclusivity but chance explains most co-occurrence](<https://doi.org/10.1186/s13059-016-1114-x>). *Genome biology*.
- [A phylogenetic latent feature model for clonal deconvolution](<https://doi.org/10.1214/16-aoas986>). *The Annals of Applied Statistics*.

### 2017

- [Estimating and accounting for tumor purity in the analysis of DNA methylation data from cancer studies](<https://doi.org/10.1186/s13059-016-1143-5>). *Genome biology*.
- [BaalChIP: Bayesian analysis of allele-specific transcription factor binding in cancer genomes](<https://doi.org/10.1186/s13059-017-1165-7>). *Genome biology*.
- [Tumor phylogeny inference using tree-constrained importance sampling](<https://doi.org/10.1093/bioinformatics/btx270>). *Bioinformatics*.
- [ReMixT: clone-specific genomic structure estimation in cancer](<https://doi.org/10.1186/s13059-017-1267-2>). *Genome biology*.
- [A novel and efficient algorithm for de novo discovery of mutated driver pathways in cancer](<https://doi.org/10.1214/17-aoas1042>). *The Annals of Applied Statistics*.
- [SiFit: inferring tumor trees from single-cell sequencing data under finite-sites models](<https://doi.org/10.1186/s13059-017-1311-2>). *Genome biology*.
- [BeWith: A Between-Within method to discover relationships between cancer modules via integrated analysis of mutual exclusivity, co-occurrence and functional interactions](<https://doi.org/10.1371/journal.pcbi.1005695>). *PLoS Computational Biology*.
- [Identification of copy number variations and translocations in cancer cells from Hi-C data](<https://doi.org/10.1093/bioinformatics/btx664>). *Bioinformatics*.
- [Simultaneous enumeration of cancer and immune cell types from bulk tumor gene expression data](<https://doi.org/10.7554/elife.26476>). *eLife*.

### 2018

- [Deconvolution and phylogeny inference of structural variations in tumor genomic samples](<https://doi.org/10.1093/bioinformatics/bty270>). *Bioinformatics*.
- [SPhyR: tumor phylogeny estimation from single-cell sequencing data under loss and error](<https://doi.org/10.1093/bioinformatics/bty589>). *Bioinformatics (Oxford, England)*.

### 2019

- [DriverML: a machine learning algorithm for identifying driver genes in cancer sequencing studies](<https://doi.org/10.1093/nar/gkz096>). *Nucleic Acids Research*.
- [Efficient algorithms to discover alterations with complementary functional association in cancer](<https://doi.org/10.1371/journal.pcbi.1006802>). *PLoS Computational Biology*.
- [Molecular and pharmacological modulators of the tumor immune contexture revealed by deconvolution of RNA-seq data](<https://doi.org/10.1186/s13073-019-0638-6>). *Genome Medicine*. Cited on the roadmap: [Constrained least-squares deconvolution with an uncharacterized remainder](../../bioinformatics/statistical-models-of-genomic-data/zinb-wave-factor-model-for-single-cell-counts/single-cell-and-bulk-expression-analysis/cell-type-deconvolution-of-bulk-expression/constrained-least-squares-deconvolution-with-an-uncharacterized-remainder.md).
- [Mapping Tumor-Specific Expression QTLs in Impure Tumor Samples](<https://doi.org/10.1080/01621459.2019.1609968>). *Journal of the American Statistical Association*.
- [Integrative inference of subclonal tumour evolution from single-cell and bulk sequencing data](<https://doi.org/10.1038/s41467-019-10737-5>). *Nature Communications*.
- [Modelling cancer progression using Mutual Hazard Networks](<https://doi.org/10.1093/bioinformatics/btz513>). *Bioinformatics*.
- [Summarizing the solution space in tumor phylogeny inference by multiple consensus trees](<https://doi.org/10.1093/bioinformatics/btz312>). *Bioinformatics*.
- [WITER: a powerful method for estimation of cancer-driver genes using a weighted iterative regression modelling background mutation counts](<https://doi.org/10.1093/nar/gkz566>). *Nucleic Acids Research*.
- [Spatially constrained tumour growth affects the patterns of clonal selection and neutral drift in cancer genomic data](<https://doi.org/10.1371/journal.pcbi.1007243>). *PLoS Computational Biology*.
- [Detailed modeling of positive selection improves detection of cancer driver genes](<https://doi.org/10.1038/s41467-019-11284-9>). *Nature Communications*.
- [Implications of non-uniqueness in phylogenetic deconvolution of bulk DNA samples of tumors](<https://doi.org/10.1186/s13015-019-0155-6>). *Algorithms for Molecular Biology*.
- [De novo compartment deconvolution and weight estimation of tumor samples using DECODER](<https://doi.org/10.1038/s41467-019-12517-7>). *Nature Communications*.
- [PhISCS: a combinatorial approach for subperfect tumor phylogeny reconstruction via integrative use of single-cell and bulk sequencing data](<https://doi.org/10.1101/gr.234435.118>). *Genome Research*.
- [SiCloneFit: Bayesian inference of population structure, genotype, and phylogeny of tumor clones from single-cell genome sequencing data](<https://doi.org/10.1101/gr.243121.118>). *Genome Research*.
- [Distance measures for tumor evolutionary trees](<https://doi.org/10.1093/bioinformatics/btz869>). *Bioinformatics*.

### 2020

- [Statistical Inference for the Evolutionary History of Cancer Genomes](<https://doi.org/10.1214/19-sts7561>). *Statistical Science*.
- [Reconstructing evolutionary trajectories of mutation signature activities in cancer using TrackSig](<https://doi.org/10.1038/s41467-020-14352-7>). *Nature Communications*.
- [SCARLET: Single-Cell Tumor Phylogeny Inference with Copy-Number Constrained Mutation Losses](<https://doi.org/10.1016/j.cels.2020.04.001>). *Cell Systems*.
- [PhISCS-BnB: a fast branch and bound algorithm for the perfect tumor phylogeny reconstruction problem](<https://doi.org/10.1093/bioinformatics/btaa464>). *Bioinformatics*.
- [Inferring cancer progression from Single-Cell Sequencing while allowing mutation losses](<https://doi.org/10.1093/bioinformatics/btaa722>). *Bioinformatics*.
- [Reconstruction of clone- and haplotype-specific cancer genome karyotypes from bulk tumor samples](<https://doi.org/10.1101/gr.256701.119>). *Genome Research*.
- [Subclonal reconstruction of tumors by using machine learning and population genetics](<https://doi.org/10.1038/s41588-020-0675-5>). *Nature Genetics*.
- [FastClone is a probabilistic tool for deconvoluting tumor heterogeneity in bulk-sequencing samples](<https://doi.org/10.1038/s41467-020-18169-2>). *Nature Communications*.
- [Inference of mutability landscapes of tumors from single cell sequencing data](<https://doi.org/10.1371/journal.pcbi.1008454>). *PLoS Computational Biology*.
- [PathFinder: Bayesian inference of clone migration histories in cancer](<https://doi.org/10.1093/bioinformatics/btaa795>). *Bioinformatics*.
- [A mathematical model of ctDNA shedding predicts tumor detection size](<https://doi.org/10.1126/sciadv.abc4308>). *Science Advances*.

### 2021

- [De novo mutational signature discovery in tumor genomes using SparseSignatures](<https://doi.org/10.1371/journal.pcbi.1009119>). *PLoS Computational Biology*.
- [DeCiFering the elusive cancer cell fraction in tumor heterogeneity and evolution](<https://doi.org/10.1016/j.cels.2021.07.006>). *Cell Systems*.
- [CloneSig can jointly infer intra-tumor heterogeneity and mutational signature activity in bulk tumor sequencing data](<https://doi.org/10.1038/s41467-021-24992-y>). *Nature Communications*.
- [DEVOLUTION—A method for phylogenetic reconstruction of aneuploid cancers based on multiregional genotyping data](<https://doi.org/10.1038/s42003-021-02637-6>). *Communications Biology*.

### 2022

- [BiTSC 2: Bayesian inference of tumor clonal tree by joint analysis of single-cell SNV and CNA data](<https://doi.org/10.1093/bib/bbac092>). *Briefings in Bioinformatics*.
- [Unsupervised detection of fragment length signatures of circulating tumor DNA using non-negative matrix factorization](<https://doi.org/10.7554/elife.71569>). *eLife*.
- [SIEVE: joint inference of single-nucleotide variants and cell phylogeny from single-cell DNA sequencing data](<https://doi.org/10.1186/s13059-022-02813-9>). *Genome biology*.
- [HyperHMM: efficient inference of evolutionary and progressive dynamics on hypercubic transition graphs](<https://doi.org/10.1093/bioinformatics/btac803>). *Bioinformatics*.

### 2023

- [Estimation of cell lineages in tumors from spatial transcriptomics data](<https://doi.org/10.1038/s41467-023-36062-6>). *Nature Communications*.
- [Model selection and robust inference of mutational signatures using Negative Binomial non-negative matrix factorization](<https://doi.org/10.1186/s12859-023-05304-1>). *BMC Bioinformatics*.
- [Joint inference of exclusivity patterns and recurrent trajectories from tumor mutation trees](<https://doi.org/10.1038/s41467-023-39400-w>). *Nature Communications*.
- [A zero-agnostic model for copy number evolution in cancer](<https://doi.org/10.1371/journal.pcbi.1011590>). *PLoS computational biology*.
- [ConDoR: tumor phylogeny inference with a copy-number constrained mutation loss model](<https://doi.org/10.1186/s13059-023-03106-5>). *Genome biology*.

### 2024

- [Evolving copy number gains promote tumor expansion and bolster mutational diversification](<https://doi.org/10.1038/s41467-024-46414-5>). *Nature Communications*.
- [HATCHet2: clone- and haplotype-specific copy number inference from bulk tumor sequencing data](<https://doi.org/10.1186/s13059-024-03267-x>). *Genome biology*.
- [Integrative spatial and genomic analysis of tumor heterogeneity with Tumoroscope](<https://doi.org/10.1038/s41467-024-53374-3>). *Nature Communications*.
- [A regression based approach to phylogenetic reconstruction from multi-sample bulk DNA sequencing of tumors](<https://doi.org/10.1371/journal.pcbi.1012631>). *PLoS Computational Biology*.

### 2025

- [Bayesian multi-study non-negative matrix factorization for mutational signatures](<https://doi.org/10.1186/s13059-025-03563-0>). *Genome biology*.

### 2026

- [bayesNMF: Fast Bayesian Poisson NMF with Automatically Learned Rank Applied to Mutational Signatures](<https://doi.org/10.1080/10618600.2026.2657487>). *Journal of Computational and Graphical Statistics*.
