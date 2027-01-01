# Mathematical Biology

Mathematical biology models populations, genomes, biochemical networks and physiological systems, from coalescents and reaction dynamics to metabolism, organ function and the algorithms that read biological sequences.

The [field reading routes](#field-reading-routes) connect mathematical questions in the literature to prerequisite definitions and results. The source lists order papers by year, not by rank.

[Population genetics](population-genetics/README.md) follows allele frequencies under drift, selection and mutation.
Over half of it is the [diffusion theory](population-genetics/diffusion-theory/README.md) of the Wright–Fisher
diffusion, from Kimura's fixation probability $(1 - e^{-2\sigma x})/(1 - e^{-2\sigma})$ for an allele at frequency
$x$ with scaled selection coefficient $\sigma = 2Ns \ne 0$ (and $x$ when $\sigma = 0$) to Wright's beta stationary law under two-way mutation, and the
[Ewens sampling formula](population-genetics/allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/README.md) gives the law
of the allelic partition of a sample under the neutral infinite-alleles model.
[Coalescent theory](coalescent-theory/README.md) traces genealogies backward in time: under
[Kingman's coalescent](coalescent-theory/kingman-s-coalescent-and-watterson-s-estimator/README.md) Watterson's
estimator of $\theta$ is unbiased for every sample of $n \ge 2$ genes, and the
[multispecies coalescent](coalescent-theory/multispecies-coalescent/README.md) has an anomaly zone, where a gene tree
that disagrees with the species tree is more probable than the one that agrees.

[Bioinformatics](bioinformatics/README.md) is the largest field, with about a sixth of the articles, and over half of
it is [sequence alignment](bioinformatics/sequence-alignment/README.md), from Needleman–Wunsch and Smith–Waterman to
affine-gap, linear-space and wavefront alignment and profile hidden Markov models.
[Phylogenetics](phylogenetics/README.md) reconstructs trees from sequences, with the
[Jukes–Cantor model](phylogenetics/substitution-models/jukes-cantor-model/README.md), neighbor joining and
[Felsenstein's pruning algorithm](phylogenetics/likelihood-and-parsimony/felsenstein-s-pruning-algorithm/README.md).
[Statistical genetics](statistical-genetics/README.md) treats genome-wide association studies, with
[LD score regression](statistical-genetics/ld-score-regression-and-summary-statistics/ld-score-regression/README.md) and Mendelian randomization;
[population structure](population-structure/README.md) uses Patterson's f-statistics and admixture graphs;
[quantitative genetics](quantitative-genetics/README.md) has Fisher's decomposition of genetic variance; and in
[systems biology](systems-biology/README.md) the
[deficiency-zero theorem](systems-biology/reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/README.md) gives a weakly
reversible mass-action network of deficiency zero exactly one equilibrium in each positive stoichiometric
compatibility class.

- [Unsorted yet](not-yet-classified/README.md)

## Computational foundations

- [Bioinformatics](bioinformatics/README.md)

## Genetics and evolution

- [Population genetics](population-genetics/README.md)
- [Coalescent theory](coalescent-theory/README.md)
- [Population structure and admixture](population-structure/README.md)
- [Detecting natural selection](detecting-selection/README.md)
- [Molecular evolution](molecular-evolution/README.md)
- [Phylogenetics](phylogenetics/README.md)
- [Quantitative genetics](quantitative-genetics/README.md)
- [Statistical genetics](statistical-genetics/README.md)
- [Cancer genomics](cancer-genomics/README.md)

## Molecular, cellular and organ biology

- [Biophysics](biophysics/README.md)
- [Biochemistry](biochemistry/README.md)
- [Systems biology](systems-biology/README.md)
- [Microbiology](microbiology/README.md)
- [Physiology](physiology/README.md)
- [Pharmacokinetics and pharmacodynamics](pharmacokinetics/README.md)
- [Mathematical neuroscience](mathematical-neuroscience/README.md)

## Ecology, morphogenesis and epidemiology

- [Reaction–diffusion and pattern formation](pattern-formation/README.md)
- [Population and evolutionary dynamics](population-dynamics/README.md)
- [Mathematical epidemiology](epidemiology/README.md)

## Field reading routes

These articles explain what is being estimated, computed or proved. Their dependencies are mathematical prerequisites; the presence of a paper in a bibliography is not a proof claim.

### Population, inference and dynamics

- [Bioinformatics](bioinformatics/count-splitting-for-latent-variable-inference/bioinformatics-reading-guide.md): Count splitting for inference on latent variables.
- [Statistical cancer genomics](cancer-genomics/cancer-genomics-reading-guide.md): Purity, ploidy and copy-number mixtures: what bulk tumour sequencing identifies.
- [Coalescent theory](coalescent-theory/inverse-instantaneous-coalescence-rate/coalescent-theory-reading-guide.md): A pairwise coalescence hazard is not necessarily a population size.
- [Conservation genetics](population-genetics/conservation-genetics/conservation-genetics-reading-guide.md): Census size, effective size and what kin-pair and temporal estimators count.
- [Detecting selection](detecting-selection/selection-from-allele-frequency-time-series/detecting-selection-reading-guide.md): Selection estimates depend on what the frequency record observes.
- [Epidemiologic inference](epidemiology/sensitivity-specificity-and-predictive-values/causal-inference-and-biostatistics/epidemiology-reading-guide.md): Causal estimands with competing events: total effects, elimination effects and doubly robust estimation.
- [Mathematical neuroscience](mathematical-neuroscience/spiking-neurons-coding-learning-and-control/mathematical-neuroscience-reading-guide.md): Rates, interval laws and higher-order coordination: goodness of fit for spike-train models.
- [Microbial community statistics](microbiology/microbiology-reading-guide.md): Compositional measurement of microbial communities: closure, scale and multiplicative bias.
- [Molecular evolution](molecular-evolution/origination-fixation-dynamics/molecular-evolution-reading-guide.md): Mutation input, fixation and substitution rates.
- [Pattern formation](pattern-formation/turing-and-wave-instabilities-in-n-component-systems/pattern-formation-reading-guide.md): From a Turing band to a pattern: what linear diffusion-driven instability decides.
- [Statistical pharmacokinetics](pharmacokinetics/pharmacokinetics-reading-guide.md): Identifiability in pharmacokinetic models: structural, population and practical.
- [Phylogenetics](phylogenetics/principal-loci-of-frechet-means-in-tree-space/phylogenetics-reading-guide.md): Averaging trees depends on the geometry of tree space.
- [Population dynamics](population-dynamics/structured-population-models-and-demography/matrix-population-models/stochastic-and-random-environment-dynamics/population-dynamics-reading-guide.md): Long-run growth, invasion rates and stochastic persistence in fluctuating environments.
- [Population genetics](population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md): Genealogies conditioned on a pedigree.
- [Population structure](population-structure/eigenanalysis-of-population-structure/population-structure-reading-guide.md): What a leading eigenvalue detects in population structure.
- [Quantitative genetics](quantitative-genetics/gene-dropping-and-identity-by-descent/quantitative-genetics-reading-guide.md): Pedigree expectations, realized sharing and marker covariance.
- [Statistical genetics](statistical-genetics/multiple-testing/combining-p-values/statistical-genetics-reading-guide.md): Combining dependent p-values is not false-discovery control.
- [Inference in systems biology](systems-biology/systems-biology-reading-guide.md): Observability, structural identifiability and profile likelihood in systems-biology models.

### Biochemistry

- [Biochemical signaling and feedback](biochemistry/biochemical-signaling-and-feedback-reading-guide.md): Biochemical signals: occupancy, event histories and information.
- [Deterministic enzyme kinetics and reaction networks](biochemistry/enzyme-kinetics-and-reaction-networks-reading-guide.md): Enzyme kinetics: a nullcline is not a reduced trajectory.
- [Metabolic network mathematics and bioenergetics](biochemistry/metabolic-network-mathematics-reading-guide.md): Flux balance: the optimal value versus the set of optimizers.
- [Molecular biophysics](biochemistry/molecular-biophysics-reading-guide.md): Free-energy differences from work and equilibrium samples.
- [Spatial biochemistry](biochemistry/spatial-biochemistry-reading-guide.md): First-passage times: the starting point and absorbing boundary.
- [Stochastic biochemical kinetics](biochemistry/stochastic-biochemical-kinetics-reading-guide.md): Stochastic kinetics: paths, transient laws and stationary laws.

### Physiology

- [Cellular and cardiac electrophysiology](physiology/electrophysiology/cellular-and-cardiac-electrophysiology-reading-guide.md): Ion-channel populations and electrical waves in tissue.
- [Circulatory and microvascular hemodynamics](physiology/circulation/circulatory-and-microvascular-hemodynamics-reading-guide.md): From a pressure–flow law to a distributed vessel model.
- [Endocrine and metabolic homeostasis](physiology/endocrine-feedback/endocrine-and-metabolic-homeostasis-reading-guide.md): Adaptation of an equilibrium versus compensation of a trajectory.
- [Gastrointestinal physiology](physiology/gastrointestinal-physiology/gastrointestinal-physiology-reading-guide.md): Peristaltic flow and entrainment of electrical rhythms.
- [Hematopoietic and cellular homeostasis](physiology/hematopoietic-and-cellular-homeostasis/hematopoietic-and-cellular-homeostasis-reading-guide.md): From age-structured populations to delay and renewal equations.
- [Muscle and tissue biomechanics](physiology/muscle/muscle-and-tissue-biomechanics-reading-guide.md): Microstructural transport and macroscopic stress.
- [Renal and epithelial transport](physiology/renal-and-epithelial-transport/renal-and-epithelial-transport-reading-guide.md): Renal transport: forward balances and inverse spectral estimation.
- [Respiratory physiology](physiology/respiration/respiratory-physiology-reading-guide.md): Bulk ventilation versus flow heterogeneity.

- [Unsorted yet](not-yet-classified/README.md)
