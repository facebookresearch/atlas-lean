# Averaging trees depends on the geometry of tree space

In Billera–Holmes–Vogtmann tree space, an orthant records edge lengths for a topology, and orthants meet where edges contract. The weighted Fréchet mean minimizes $\sum_i w_i d(T,T_i)^2$ for nonnegative weights summing to one. Its uniqueness in this space uses the CAT(0) geodesic geometry, not coordinatewise averaging of edge lengths across incompatible topologies.

The minimizer can lie on a face shared by several orthants; the mean tree can therefore be less resolved than its inputs. Treating ultrametric trees as a tropical space provides a different convexity. An algorithm for shortest paths in one space, an empirical measure of tree dispersion, and a claim about convex hulls in another space cannot be substituted for one another.

## Depends on

- [Fréchet mean locus is flat for simple geodesics](fr-chet-mean-locus-is-flat-for-simple-geodesics.md)
- [Fréchet objective has positive definite Hessian](fr-chet-objective-has-positive-definite-hessian.md)
- [Dimension of the weighted Fréchet mean locus](dimension-of-the-weighted-fr-chet-mean-locus.md)
- [The space of phylogenetic trees is CAT(0)](../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-is-cat0.md)

## Sources

- [Computing Geodesic Distances in Tree Space](<https://doi.org/10.1137/090751396>), abstract (combinatorial types of shortest paths between two trees represented by a partially ordered set; shortest distance along each candidate path computed in Euclidean space). Computation of geodesics in BHV tree space.
- [Mean and Variance of Phylogenetic Trees](<https://doi.org/10.1093/sysbio/syz041>), abstract (Frechet mean and variance in BHV treespace; stickiness; the mean more likely to be binary than the majority-rule consensus; variance faster and more precise than common measures). Fréchet means and dispersion for phylogenetic tree samples.
- [Convexity in Tree Spaces](<https://doi.org/10.1137/16m1079841>), abstract (tree space realized as the tropical linear space of ultrametrics; dimension of a CAT(0) geodesic triangle can be arbitrarily high; tropical geodesics have small depth). Comparison of metric and tropical tree-space geometry.

## Reading list

These 100 publications are ordered by year. A link to a mathematical article identifies a related result; the other citations are not additional graph nodes or proof dependencies.

### 2002

- [Identifiability of Parameters in MCMC Bayesian Inference of Phylogeny](<https://doi.org/10.1080/10635150290102429>). *Systematic Biology*.

### 2003

- [Bootstrapping Phylogenetic Trees: Theory and Methods](<https://doi.org/10.1214/ss/1063994979>). *Statistical Science*.

### 2005

- [Polytomies and Bayesian Phylogenetic Inference](<https://doi.org/10.1080/10635150590924208>). *Systematic Biology*.

### 2006

- [Relaxed Phylogenetics and Dating with Confidence](<https://doi.org/10.1371/journal.pbio.0040088>). *PLoS Biology*.

### 2007

- [Phylogeny of Mixture Models: Robustness of Maximum Likelihood and Non-Identifiable Distributions](<https://doi.org/10.1089/cmb.2006.0126>). *Journal of Computational Biology*.
- [On the geometry of binary symmetric models of phylogenetic trees](<https://doi.org/10.4171/jems/90>). *Journal of the European Mathematical Society*.

### 2008

- [An Exact Algorithm for the Geodesic Distance between Phylogenetic Trees](<https://doi.org/10.1089/cmb.2008.0068>). *Journal of Computational Biology*.
- [A Justification for Reporting the Majority-Rule Consensus Tree in Bayesian Phylogenetics](<https://doi.org/10.1080/10635150802422308>). *Systematic Biology*.

### 2009

- [Consistency of Topological Moves Based on the Balanced Minimum Evolution Principle of Phylogenetic Inference](<https://doi.org/10.1109/tcbb.2008.37>). *IEEE Transactions on Computational Biology and Bioinformatics*.
- [PHYLOGENETIC ANALYSIS OF THE EVOLUTIONARY CORRELATION USING LIKELIHOOD](<https://doi.org/10.1111/j.1558-5646.2009.00616.x>). *Evolution*.
- [Properties of Consensus Methods for Inferring Species Trees from Gene Trees](<https://doi.org/10.1093/sysbio/syp008>). *Systematic Biology*.
- [Phylogenetic Analysis in the Anomaly Zone](<https://doi.org/10.1093/sysbio/syp034>). *Systematic Biology*.
- [Fast and Consistent Estimation of Species Trees Using Supermatrix Rooted Triples](<https://doi.org/10.1093/molbev/msp250>). *Molecular Biology and Evolution*.
- [Bayesian Inference of Species Trees from Multilocus Data](<https://doi.org/10.1093/molbev/msp274>). *Molecular Biology and Evolution*. Cited on the roadmap: [Hierarchical Bayesian posterior for species trees from multilocus data](../../coalescent-theory/multispecies-coalescent/hierarchical-bayesian-posterior-for-species-trees-from-multilocus-data.md).

### 2010

- [A Fast Algorithm for Computing Geodesic Distances in Tree Space](<https://doi.org/10.1109/tcbb.2010.3>). *IEEE Transactions on Computational Biology and Bioinformatics*.
- [A Practical Algorithm for Reconstructing Level-1 Phylogenetic Networks](<https://doi.org/10.1109/tcbb.2010.17>). *IEEE Transactions on Computational Biology and Bioinformatics*.

### 2011

- [Computing Geodesic Distances in Tree Space](<https://doi.org/10.1137/090751396>). *SIAM Journal on Discrete Mathematics*.
- [Consistency Properties of Species Tree Inference by Minimizing Deep Coalescences](<https://doi.org/10.1089/cmb.2010.0102>). *Journal of Computational Biology*.
- [Matching Split Distance for Unrooted Binary Phylogenetic Trees](<https://doi.org/10.1109/tcbb.2011.48>). *IEEE Transactions on Computational Biology and Bioinformatics*.
- [Bayes Estimators for Phylogenetic Reconstruction](<https://doi.org/10.1093/sysbio/syr021>). *Systematic Biology*.
- [Structural properties of the reconciliation space and their applications in enumerating nearly-optimal reconciliations between a gene tree and a species tree](<https://doi.org/10.1186/1471-2105-12-s9-s7>). *BMC Bioinformatics*.
- [A Metric for Phylogenetic Trees Based on Matching](<https://doi.org/10.1109/tcbb.2011.157>). *IEEE Transactions on Computational Biology and Bioinformatics*.

### 2012

- [IS YOUR PHYLOGENY INFORMATIVE? MEASURING THE POWER OF COMPARATIVE METHODS](<https://doi.org/10.1111/j.1558-5646.2011.01574.x>). *Evolution*.
- [Phylogenetic Inference via Sequential Monte Carlo](<https://doi.org/10.1093/sysbio/syr131>). *Systematic Biology*.
- [Is the General Time-Reversible Model Bad for Molecular Phylogenetics?](<https://doi.org/10.1093/sysbio/sys042>). *Systematic Biology*.
- [Phylogenetic invariants for group-based models](<https://doi.org/10.18409/jas.v3i1.15>). *Journal of Algebraic Statistics*.
- [Reconciling taxonomy and phylogenetic inference: formalism and algorithms for describing discord and inferring taxonomic roots](<https://doi.org/10.1186/1748-7188-7-8>). *Algorithms for Molecular Biology*. Cited on the roadmap: [Taxonomic roots via induced arrow trees](../taxonomy-phylogeny-discord-and-taxonomic-rooting/taxonomic-roots-via-induced-arrow-trees.md).
- [Assessing Parameter Identifiability in Phylogenetic Models Using Data Cloning](<https://doi.org/10.1093/sysbio/sys055>). *Systematic Biology*.
- [Inferring duplications, losses, transfers and incomplete lineage sorting with nonbinary species trees](<https://doi.org/10.1093/bioinformatics/bts386>). *Bioinformatics*.
- [Pruning Rogue Taxa Improves Phylogenetic Accuracy: An Efficient Algorithm and Webservice](<https://doi.org/10.1093/sysbio/sys078>). *Systematic Biology*.
- [The space of phylogenetic mixtures for equivariant models](<https://doi.org/10.1186/1748-7188-7-33>). *Algorithms for Molecular Biology*.

### 2013

- [Species Tree Inference by the STAR Method and Its Generalizations](<https://doi.org/10.1089/cmb.2012.0101>). *Journal of Computational Biology*. Cited on the roadmap: [Consistency of generalized STAR node numberings](../distance-methods/tree-reconstruction-rates-and-comparisons/species-trees-under-the-coalescent-and-gene-transfer/generalized-star-species-tree-estimation/consistency-of-generalized-star-node-numberings.md).
- [Recovering the Treelike Trend of Evolution Despite Extensive Lateral Genetic Transfer: A Probabilistic Analysis](<https://doi.org/10.1089/cmb.2012.0234>). *Journal of Computational Biology*. Cited on the roadmap: [Recoverability of the species tree under random lateral gene transfer](../distance-methods/tree-reconstruction-rates-and-comparisons/species-trees-under-the-coalescent-and-gene-transfer/species-tree-recovery-under-random-lateral-gene-transfer/recoverability-of-the-species-tree-under-random-lgt.md).
- [Alignment-free phylogenetic reconstruction: Sample complexity via a branching process analysis](<https://doi.org/10.1214/12-aap852>). *The Annals of Applied Probability*. Cited on the roadmap: [Expected state-deviation correlation under an indel process](../distance-methods/tree-reconstruction-rates-and-comparisons/block-correlation-distances-under-indels/expected-state-deviation-correlation-under-an-indel-process.md).
- [Recursive algorithms for phylogenetic tree counting](<https://doi.org/10.1186/1748-7188-8-26>). *Algorithms for Molecular Biology*.

### 2014

- [A Semialgebraic Description of the General Markov Model on Phylogenetic Trees](<https://doi.org/10.1137/120901568>). *SIAM Journal on Discrete Mathematics*. Cited on the roadmap: [Semialgebraic description of the two-state general Markov model on the 3-leaf tree](../substitution-models/semialgebraic-description-of-the-general-markov-model/gm2-on-the-three-leaf-tree.md).
- [Pareto-optimal phylogenetic tree reconciliation](<https://doi.org/10.1093/bioinformatics/btu289>). *Bioinformatics*.
- [A METHOD FOR ASSESSING PHYLOGENETIC LEAST SQUARES MODELS FOR SHAPE AND OTHER HIGH-DIMENSIONAL MULTIVARIATE DATA](<https://doi.org/10.1111/evo.12463>). *Evolution*.
- [A Novel Bayesian Method for Inferring and Interpreting the Dynamics of Adaptive Landscapes from Phylogenetic Comparative Data](<https://doi.org/10.1093/sysbio/syu057>). *Systematic Biology*.
- [Data Requirement for Phylogenetic Inference from Multiple Loci: A New Distance Method](<https://doi.org/10.1109/tcbb.2014.2361685>). *IEEE Transactions on Computational Biology and Bioinformatics*. Cited on the roadmap: [Data requirement of concatenated distances and METAL under the multispecies coalescent](../distance-methods/tree-reconstruction-rates-and-comparisons/species-trees-under-the-coalescent-and-gene-transfer/multilocus-distance-methods-for-species-trees/data-requirement-of-metal-under-the-multispecies-coalescent.md).
- [Bayesian Inference of Sampled Ancestor Trees for Epidemiology and Fossil Calibration](<https://doi.org/10.1371/journal.pcbi.1003919>). *PLoS Computational Biology*.

### 2015

- [Quantifying MCMC Exploration of Phylogenetic Tree Space](<https://doi.org/10.1093/sysbio/syv006>). *Systematic Biology*.
- [Permutation tests for phylogenetic comparative analyses of high-dimensional shape data: What you shuffle matters](<https://doi.org/10.1111/evo.12596>). *Evolution*.
- [Impacts of Terraces on Phylogenetic Inference](<https://doi.org/10.1093/sysbio/syv024>). *Systematic Biology*.
- [Weighted Statistical Binning: Enabling Statistically Consistent Genome-Scale Phylogenetic Analyses](<https://doi.org/10.1371/journal.pone.0129183>). *PLoS ONE*.
- [Maximum Likelihood Phylogenetic Inference is Consistent on Multiple Sequence Alignments, with or without Gaps](<https://doi.org/10.1093/sysbio/syv089>). *Systematic Biology*.

### 2016

- [Inferring Bounded Evolution in Phenotypic Characters from Phylogenetic Comparative Data](<https://doi.org/10.1093/sysbio/syw015>). *Systematic Biology*.
- [Inferring Phylogenetic Networks with Maximum Pseudolikelihood under Incomplete Lineage Sorting](<https://doi.org/10.1371/journal.pgen.1005896>). *PLoS Genetics*.
- [Phylogenetic Invariants for ℤ₃ Scheme-Theoretically](<https://doi.org/10.1007/s00026-016-0317-x>). *Annals of Combinatorics*.
- [Improved Algorithms for Constructing Consensus Trees](<https://doi.org/10.1145/2925985>). *Journal of the ACM*.
- [Statistically Consistent k -mer Methods for Phylogenetic Tree Reconstruction](<https://doi.org/10.1089/cmb.2015.0216>). *Journal of Computational Biology*.
- [Species Tree Inference from Gene Splits by Unrooted STAR Methods](<https://doi.org/10.1109/tcbb.2016.2604812>). *IEEE Transactions on Computational Biology and Bioinformatics*.

### 2017

- [Convexity in Tree Spaces](<https://doi.org/10.1137/16m1079841>). *SIAM Journal on Discrete Mathematics*.
- [Phylogenetic Factor Analysis](<https://doi.org/10.1093/sysbio/syx066>). *Systematic Biology*.
- [Minimum variance rooting of phylogenetic trees and implications for species tree reconstruction](<https://doi.org/10.1371/journal.pone.0182238>). *PLoS ONE*.
- [Bounds for phylogenetic network space metrics](<https://doi.org/10.1007/s00285-017-1171-0>). *Journal of Mathematical Biology*.
- [Species Tree Estimation Using ASTRAL: How Many Genes Are Enough?](<https://doi.org/10.1109/tcbb.2017.2757930>). *IEEE Transactions on Computational Biology and Bioinformatics*.
- [Online Bayesian Phylogenetic Inference: Theoretical Foundations via Sequential Monte Carlo](<https://doi.org/10.1093/sysbio/syx087>). *Systematic Biology*.

### 2018

- [Testing for Polytomies in Phylogenetic Species Trees Using Quartet Frequencies](<https://doi.org/10.3390/genes9030132>). *Genes*.
- [Identifiability of tree-child phylogenetic networks under a probabilistic recombination-mutation model of evolution](<https://doi.org/10.1016/j.jtbi.2018.03.011>). *Journal of Theoretical Biology*.
- [Quarnet Inference Rules for Level-1 Networks](<https://doi.org/10.1007/s11538-018-0450-2>). *Bulletin of Mathematical Biology*.
- [Consistency and convergence rate of phylogenetic inference via regularization](<https://doi.org/10.1214/17-aos1592>). *The Annals of Statistics*.
- [Model Selection and Parameter Inference in Phylogenetics Using Nested Sampling](<https://doi.org/10.1093/sysbio/syy050>). *Systematic Biology*.
- [Long-Branch Attraction in Species Tree Estimation: Inconsistency of Partitioned Likelihood and Topology-Based Summary Methods](<https://doi.org/10.1093/sysbio/syy061>). *Systematic Biology*.
- [An algorithm for Morphological Phylogenetic Analysis with Inapplicable Data](<https://doi.org/10.1093/sysbio/syy083>). *Systematic Biology*.

### 2019

- [On the uniqueness of the maximum parsimony tree for data with up to two substitutions: An extension of the classic Buneman theorem in phylogenetics](<https://doi.org/10.1016/j.ympev.2019.03.013>). *Molecular Phylogenetics and Evolution*.
- [Mean and Variance of Phylogenetic Trees](<https://doi.org/10.1093/sysbio/syz041>). *Systematic Biology*.
- [An Annealed Sequential Monte Carlo Method for Bayesian Phylogenetics](<https://doi.org/10.1093/sysbio/syz028>). *Systematic Biology*.
- [Consistency and identifiability of the polymorphism-aware phylogenetic models](<https://doi.org/10.1016/j.jtbi.2019.110074>). *Journal of Theoretical Biology*.
- [Fast likelihood calculation for multivariate Gaussian phylogenetic models with shifts](<https://doi.org/10.1016/j.tpb.2019.11.005>). *Theoretical Population Biology*.

### 2020

- [STELAR: a statistically consistent coalescent-based species tree estimation method by maximizing triplet consistency](<https://doi.org/10.1186/s12864-020-6519-y>). *BMC Genomics*.
- [On Sackin’s original proposal: the variance of the leaves’ depths as a phylogenetic balance index](<https://doi.org/10.1186/s12859-020-3405-1>). *BMC Bioinformatics*.
- [Information theoretic generalized Robinson–Foulds metrics for comparing phylogenetic trees](<https://doi.org/10.1093/bioinformatics/btaa614>). *Bioinformatics*.
- [The probability distribution of the ancestral population size conditioned on the reconstructed phylogenetic tree with occurrence data](<https://doi.org/10.1016/j.jtbi.2020.110400>). *Journal of Theoretical Biology*.
- [Maximum parsimony distance on phylogenetic trees: A linear kernel and constant factor approximation algorithm](<https://doi.org/10.1016/j.jcss.2020.10.003>). *Journal of Computer and System Sciences*.

### 2021

- [A Structure Theorem for Rooted Binary Phylogenetic Networks and Its Implications for Tree-Based Networks](<https://doi.org/10.1137/19m1297403>). *SIAM Journal on Discrete Mathematics*.
- [Complexity of the simplest species tree problem](<https://doi.org/10.1093/molbev/msab009>). *Molecular Biology and Evolution*. Cited on the roadmap: [Probit-linear error rate of species-tree estimation](../../coalescent-theory/multispecies-coalescent/three-species-species-tree-estimation/probit-linear-error-rate-of-species-tree-estimation.md).
- [Phylogenetic Permulations: A Statistically Rigorous Approach to Measure Confidence in Associations in a Phylogenetic Context](<https://doi.org/10.1093/molbev/msab068>). *Molecular Biology and Evolution*.
- [Polynomial-Time Statistical Estimation of Species Trees Under Gene Duplication and Loss](<https://doi.org/10.1089/cmb.2020.0424>). *Journal of Computational Biology*.
- [Unifying Phylogenetic Birth–Death Models in Epidemiology and Macroevolution](<https://doi.org/10.1093/sysbio/syab049>). *Systematic Biology*.
- [SAQ: Semi-Algebraic Quartet Reconstruction](<https://doi.org/10.1109/tcbb.2021.3101278>). *IEEE Transactions on Computational Biology and Bioinformatics*.

### 2022

- [SpeciesRax: A Tool for Maximum Likelihood Species Tree Inference from Gene Family Trees under Duplication, Transfer, and Loss](<https://doi.org/10.1093/molbev/msab365>). *Molecular Biology and Evolution*.
- [Brauer and partition diagram models for phylogenetic trees and forests](<https://doi.org/10.1098/rspa.2022.0044>). *Proceedings of the Royal Society A Mathematical Physical and Engineering Sciences*.
- [Quintet Rooting: rooting species trees under the multi-species coalescent model](<https://doi.org/10.1093/bioinformatics/btac224>). *Bioinformatics*.
- [The large-sample asymptotic behaviour of quartet-based summary methods for species tree inference](<https://doi.org/10.1007/s00285-022-01786-4>). *Journal of Mathematical Biology*.
- [Weighting by Gene Tree Uncertainty Improves Accuracy of Quartet-based Species Trees](<https://doi.org/10.1093/molbev/msac215>). *Molecular Biology and Evolution*.
- [Species tree estimation under joint modeling of coalescence and duplication: Sample complexity of quartet methods](<https://doi.org/10.1214/22-aap1799>). *The Annals of Applied Probability*.
- [Identifiability of local and global features of phylogenetic networks from average distances](<https://doi.org/10.1007/s00285-022-01847-8>). *Journal of Mathematical Biology*. Cited on the roadmap: [Average distance on a phylogenetic network and its basic invariances](../inference-and-comparison/phylogenetic-network-identifiability-and-geometry/identifiability-of-phylogenetic-networks-from-average-distances/average-distance-on-a-phylogenetic-network.md).

### 2023

- [Lagged couplings diagnose Markov chain Monte Carlo phylogenetic inference](<https://doi.org/10.1214/22-aoas1676>). *The Annals of Applied Statistics*.
- [Phylogenomic comparative methods: Accurate evolutionary inferences in the presence of gene tree discordance](<https://doi.org/10.1073/pnas.2220389120>). *Proceedings of the National Academy of Sciences*.

### 2024

- [A branching process with coalescence to model random phylogenetic networks](<https://doi.org/10.1214/24-ejp1088>). *Electronic Journal of Probability*.
- [Tropical Logistic Regression Model on Space of Phylogenetic Trees](<https://doi.org/10.1007/s11538-024-01327-8>). *Bulletin of Mathematical Biology*.
- [Inference of Phylogenetic Networks From Sequence Data Using Composite Likelihood](<https://doi.org/10.1093/sysbio/syae054>). *Systematic Biology*.

### 2025

- [Advances in Estimating Level-1 Phylogenetic Networks from Unrooted SNPs](<https://doi.org/10.1089/cmb.2024.0710>). *Journal of Computational Biology*.
- [CASTER: Direct species tree inference from whole-genome alignments](<https://doi.org/10.1126/science.adk9688>). *Science*.
- [A vector representation for phylogenetic trees](<https://doi.org/10.1098/rstb.2024.0226>). *Philosophical Transactions of the Royal Society B Biological Sciences*.
- [Accurate Bayesian phylogenetic point estimation using a tree distribution parameterized by clade probabilities](<https://doi.org/10.1371/journal.pcbi.1012789>). *PLoS Computational Biology*.
- [Beyond Level-1: Identifiability of a Class of Galled Tree-Child Networks](<https://doi.org/10.1007/s11538-025-01545-8>). *Bulletin of Mathematical Biology*. Cited on the roadmap: [Identifiability of phylogenetic networks under the multispecies coalescent](../inference-and-comparison/identifiability-of-phylogenetic-networks-under-the-coalescent.md).
- [Distinguishing Phylogenetic Level-2 Networks with Quartets and Inter-Taxon Quartet Distances](<https://doi.org/10.1007/s11538-025-01549-4>). *Bulletin of Mathematical Biology*. Cited on the roadmap: [Circular decomposability of quartet-based network metrics](../phylogenetic-networks/quartet-metrics-of-level-2-networks/circular-decomposability-of-quartet-based-network-metrics.md).

### 2026

- [Quartet-based species tree methods enable fast and consistent tree of blobs reconstruction under the network multispecies coalescent](<https://doi.org/10.1101/gr.282203.126>). *Genome Research*.
