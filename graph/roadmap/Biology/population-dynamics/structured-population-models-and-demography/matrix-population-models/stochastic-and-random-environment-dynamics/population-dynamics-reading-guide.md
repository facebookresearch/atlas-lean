# Long-run growth, invasion rates and stochastic persistence in fluctuating environments

In a random environment the quantity that decides the typical long-run behaviour of a population is the almost-sure growth rate of a random product, not the growth rate of the mean. For a stationary ergodic sequence of random matrices with $\mathbb E\log^+\lVert X\rVert<\infty$, $t^{-1}\log\lVert X_t\cdots X_1\rVert$ converges almost surely to a constant [Furstenberg–Kesten theorem](../furstenberg-kesten.md); for nonnegative projection matrices whose products are eventually positive, that constant is the growth rate of total abundance and of every stage, the same for almost every realization. In the simplest continuous-time model, $dX=X(\mu\,dt+\sigma\,dB)$, the stochastic growth rate is $\mu-\sigma^2/2$ while $\mathbb EX_t=X_0e^{\mu t}$; when $0<\mu<\sigma^2/2$ the mean grows although almost every path tends to zero.

Spatial structure changes the variance penalty. With $n$ patches, local mean growth rates $\mu$, environmental noise covariance $\Sigma$ of full rank and irreducible dispersal, total abundance satisfies $t^{-1}\log S_t\to\mu^\top\mathbb E[Y_\infty]-\tfrac12\mathbb E[Y_\infty^\top\Sigma Y_\infty]$ almost surely, where $Y_\infty$ has the stationary law of the patch proportions [Stochastic growth rate of a dispersing population in randomly fluctuating patches](../../../evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-01/stochastic-metapopulation-growth-with-dispersal/stochastic-growth-rate-of-a-dispersing-population-in-random-patches.md). Under fast dispersal with stationary distribution $\pi$ the limit is $\mu^\top\pi-\tfrac12\pi^\top\Sigma\pi$, so imperfectly correlated patches can give a positive growth rate even when every patch on its own has $\mu_i-\sigma_{ii}/2<0$.

For interacting species, persistence is decided on the boundary of the state space, where some species are absent. The invasion rate of species $i$ at an ergodic invariant measure $\mu$ of the boundary dynamics is $r_i(\mu)=\int\mathbb E[\log F_i(z,\xi)]\,\mu(dz)$, the average per-capita log growth of $i$ while rare. If every invariant measure on the extinction set, mixtures included, has some species with $r_i(\mu)>0$, the community is almost surely stochastically persistent [Stochastic persistence from positive invasion rates](stochastic-coexistence-and-invasion-rates/persistence-from-positive-invasion-rates.md); if instead positive weights give $\sum_ip_ir_i(\mu)<0$ at every boundary ergodic measure and the boundary is accessible, some species goes extinct exponentially fast with probability one. Both conclusions need moment and Lyapunov conditions that exclude unbounded growth and violent one-step crashes, and neither follows from a stable coexistence equilibrium of the noise-free model.

## Depends on

- [Furstenberg–Kesten theorem](../furstenberg-kesten.md)
- [Stochastic growth rate of a dispersing population in randomly fluctuating patches](../../../evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-01/stochastic-metapopulation-growth-with-dispersal/stochastic-growth-rate-of-a-dispersing-population-in-random-patches.md)
- [Stochastic persistence from positive invasion rates](stochastic-coexistence-and-invasion-rates/persistence-from-positive-invasion-rates.md)

## Sources

- [Stochastic population growth in spatially heterogeneous environments](<https://doi.org/10.1007/s00285-012-0514-0>), Section 2 (one-patch rate mu - sigma^2/2), Theorem 3.2 and Proposition 4.1, in the numbering of the arXiv version (arXiv:1105.2280). Stochastic growth rate of a dispersing population as an expectation under the stationary patch distribution, and its fast-dispersal limit with a reduced variance penalty.
- [A general theory of coexistence and extinction for stochastic ecological communities](<https://doi.org/10.1007/s00285-021-01606-1>), Equations 2.1–2.5 (invasion rates), Theorems 2.1–2.2 (persistence) and Theorem 2.4 under Assumption 2.2 (extinction). Almost-sure stochastic persistence when every boundary invariant measure has a positive invasion rate; exponential extinction when a positive weighting of invasion rates is negative at every boundary ergodic measure.
- [Persistence in fluctuating environments for interacting structured populations](<https://doi.org/10.1007/s00285-013-0739-6>), Definition 2.1 and Theorem 3.1, in the numbering of the arXiv version (arXiv:1304.1862). The boundary invasion-rate criterion for stochastic persistence of interacting stage-structured populations in ergodic stationary environments, stated through random matrix products.

## Reading list

These 100 publications are ordered by year. A link to a mathematical article identifies a related result; the other citations are not additional graph nodes or proof dependencies.

### 2001

- [Spatially Structured Metapopulation Models: Global and Local Assessment of Metapopulation Capacity](<https://doi.org/10.1006/tpbi.2001.1548>). *Theoretical Population Biology*.

### 2002

- [Patchy Populations in Stochastic Environments: Critical Number of Patches for Persistence](<https://doi.org/10.2307/3078973>). *The American Naturalist*.
- [Interference competition and species coexistence](<https://doi.org/10.1098/rspb.2002.2181>). *Proceedings of the Royal Society B Biological Sciences*.

### 2003

- [Evolution of complex flowering strategies: an age– and size–structured integral projection model](<https://doi.org/10.1098/rspb.2003.2399>). *Proceedings of the Royal Society B Biological Sciences*.

### 2004

- [Evolution of size–dependent flowering in a variable environment: construction and analysis of a stochastic integral projection model](<https://doi.org/10.1098/rspb.2003.2597>). *Proceedings of the Royal Society B Biological Sciences*.
- [Elasticity analysis of density-dependent matrix population models: the invasion exponent and its substitutes](<https://doi.org/10.1016/j.tpb.2003.09.007>). *Theoretical Population Biology*.
- [A Note on Attenuant Cycles of Population Models with Periodic Carrying Capacity](<https://doi.org/10.1080/10236190410001703949>). *The Journal of Difference Equations and Applications*.
- [How the Spatial Scales of Dispersal, Competition, and Environmental Heterogeneity Interact to Affect Coexistence](<https://doi.org/10.2307/3473174>). *The American Naturalist*.
- [Measure dynamics on a one-dimensional continuous trait space: theoretical foundations for adaptive dynamics](<https://doi.org/10.1016/j.tpb.2004.08.001>). *Theoretical Population Biology*.

### 2005

<<<<<<<< HEAD:graph/roadmap/Biology/population-dynamics/age-and-stage-structured-populations/matrix-population-models/stochastic-and-random-environment-dynamics/population-dynamics-reading-guide.md
- [Evolutionary dynamics on graphs](<https://doi.org/10.1038/nature03204>). *Nature*. Cited on the roadmap: [Universality of Moran fixation on random graphs](../../../replicator-dynamics-and-evolutionary-stability/isothermal-theorem-for-evolutionary-graph-dynami/universality-of-moran-fixation-on-random-graphs.md).
========
- [Evolutionary dynamics on graphs](<https://doi.org/10.1038/nature03204>). *Nature*. Cited on the roadmap: [Universality of Moran fixation on random graphs](../../../replicator-dynamics-and-evolutionary-stability/isothermal-theorem-for-evolutionary-graph-dynami/universality-of-moran-fixation-on-random-graphs.md).
>>>>>>>> origin/main:graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/stochastic-and-random-environment-dynamics/population-dynamics-reading-guide.md
- [Population extinction in discrete-time stochastic population models with an Allee effect](<https://doi.org/10.1080/10236190412331335373>). *The Journal of Difference Equations and Applications*.
- [Temporal Autocorrelation Can Enhance the Persistence and Abundance of Metapopulations Comprised of Coupled Sinks](<https://doi.org/10.1086/431286>). *The American Naturalist*.
- [Scale-Free Networks Provide a Unifying Framework for the Emergence of Cooperation](<https://doi.org/10.1103/physrevlett.95.098104>). *Physical Review Letters*.
- [Coevolutionary Dynamics: From Finite to Infinite Populations](<https://doi.org/10.1103/physrevlett.95.238701>). *Physical Review Letters*.

### 2006

- [On the linearized stability of age‐structured multispecies populations](<https://doi.org/10.1155/jam/2006/60643>). *Journal of Applied Mathematics*.
<<<<<<<< HEAD:graph/roadmap/Biology/population-dynamics/age-and-stage-structured-populations/matrix-population-models/stochastic-and-random-environment-dynamics/population-dynamics-reading-guide.md
- [Unifying evolutionary dynamics: From individual stochastic processes to macroscopic models](<https://doi.org/10.1016/j.tpb.2005.10.004>). *Theoretical Population Biology*. Cited on the roadmap: [Canonical equation of adaptive dynamics from a logistic birth–death–mutation process](../../../adaptive-dynamics-and-selection-mutation-models/classification-of-adaptive-dynamics-singular-str/canonical-equation-of-adaptive-dynamics.md).
========
- [Unifying evolutionary dynamics: From individual stochastic processes to macroscopic models](<https://doi.org/10.1016/j.tpb.2005.10.004>). *Theoretical Population Biology*. Cited on the roadmap: [Canonical equation of adaptive dynamics from a logistic birth–death–mutation process](../../../adaptive-dynamics-and-selection-mutation-models/classification-of-adaptive-dynamics-singular-str/canonical-equation-of-adaptive-dynamics.md).
>>>>>>>> origin/main:graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/stochastic-and-random-environment-dynamics/population-dynamics-reading-guide.md
- [A microscopic interpretation for adaptive dynamics trait substitution sequence models](<https://doi.org/10.1016/j.spa.2006.01.004>). *Stochastic Processes and their Applications*.
- [A simple rule for the evolution of cooperation on graphs and social networks](<https://doi.org/10.1038/nature04605>). *Nature*.
- [Fixation of Strategies for an Evolutionary Game in Finite Populations](<https://doi.org/10.1007/s11538-006-9061-4>). *Bulletin of Mathematical Biology*.
- [TRANSIENT POPULATION DYNAMICS IN PERIODIC MATRIX MODELS: METHODOLOGY AND EFFECTS OF CYCLIC PERMUTATIONS](<https://doi.org/10.1890/0012-9658(2006)87[2338:tpdipm]2.0.co;2>). *Ecology*.

### 2007

- [Pairwise comparison and selection temperature in evolutionary game dynamics](<https://doi.org/10.1016/j.jtbi.2007.01.002>). *Journal of Theoretical Biology*.
- [Breaking the Symmetry between Interaction and Replacement in Evolutionary Dynamics on Graphs](<https://doi.org/10.1103/physrevlett.98.108106>). *Physical Review Letters*.
- [NEW METHODS FOR QUANTIFYING THE SPATIAL STORAGE EFFECT: AN ILLUSTRATION WITH DESERT ANNUALS](<https://doi.org/10.1890/06-0645.1>). *Ecology*.
- [Adaptive dynamics for physiologically structured population models](<https://doi.org/10.1007/s00285-007-0134-2>). *Journal of Mathematical Biology*.

### 2008

- [Perturbation analysis of nonlinear matrix population models](<https://doi.org/10.4054/demres.2008.18.3>). *Demographic Research*.
- [Evolutionary demography of long‐lived monocarpic perennials: a time‐lagged integral projection model](<https://doi.org/10.1111/j.1365-2745.2008.01374.x>). *Journal of Ecology*.
- [Predicting extinction risks under climate change: coupling stochastic population models with dynamic bioclimatic habitat models](<https://doi.org/10.1098/rsbl.2008.0049>). *Biology Letters*.
- [Effects of Sample Size on Estimates of Population Growth Rates Calculated with Matrix Models](<https://doi.org/10.1371/journal.pone.0003080>). *PLoS ONE*.
- [Environmental Variation, Stochastic Extinction, and Competitive Coexistence](<https://doi.org/10.1086/591678>). *The American Naturalist*.
- [Can a Species Keep Pace with a Shifting Climate?](<https://doi.org/10.1007/s11538-008-9367-5>). *Bulletin of Mathematical Biology*.

### 2009

- [Sensitivity and elasticity of density-dependent population models](<https://doi.org/10.1080/10236190802282669>). *The Journal of Difference Equations and Applications*.
- [The stratification theory for plant coexistence promoted by one‐sided competition](<https://doi.org/10.1111/j.1365-2745.2009.01490.x>). *Journal of Ecology*.
- [Evolutionary dynamics on graphs: Efficient method for weak selection](<https://doi.org/10.1103/physreve.79.046707>). *Physical Review E*.
- [From discrete to continuous evolution models: A unifying approach to drift-diffusion and replicator dynamics](<https://doi.org/10.1016/j.tpb.2009.08.006>). *Theoretical Population Biology*.
- [Integral projection models for populations in temporally varying environments](<https://doi.org/10.1890/08-1474.1>). *Ecological Monographs*.
- [Evolutionary games on graphs and the speed of the evolutionary process](<https://doi.org/10.1098/rspa.2009.0487>). *Proceedings of the Royal Society A Mathematical Physical and Engineering Sciences*.

### 2010

- [Integral Projection Models for trees: a new parameterization method and a validation of model output](<https://doi.org/10.1111/j.1365-2745.2009.01626.x>). *Journal of Ecology*.
- [Effects of Demographic Stochasticity on Population Persistence in Advective Media](<https://doi.org/10.1007/s11538-009-9489-4>). *Bulletin of Mathematical Biology*.
- [Relative nonlinearity and permanence](<https://doi.org/10.1016/j.tpb.2010.04.002>). *Theoretical Population Biology*.
- [Importance of individual and environmental variation for invasive species spread: a spatial integral projection model](<https://doi.org/10.1890/09-2226.1>). *Ecology*.
- [On reducibility and ergodicity of population projection matrix models](<https://doi.org/10.1111/j.2041-210x.2010.00032.x>). *Methods in Ecology and Evolution*.
- [A unified analysis of niche overlap incorporating data of different types](<https://doi.org/10.1111/j.2041-210x.2010.00070.x>). *Methods in Ecology and Evolution*.
- [Integral projection models for finite populations in a stochastic environment](<https://doi.org/10.1890/i0012-9658-92-5-1146>). *Ecology*.
- [Local Replicator Dynamics: A Simple Link Between Deterministic and Stochastic Models of Evolutionary Game Theory](<https://doi.org/10.1007/s11538-010-9608-2>). *Bulletin of Mathematical Biology*.

### 2012

- [Modelling dispersal: an eco‐evolutionary framework incorporating emigration, movement, settlement behaviour and the multiple costs involved](<https://doi.org/10.1111/j.2041-210x.2012.00193.x>). *Methods in Ecology and Evolution*.
- [Stochastic population growth in spatially heterogeneous environments](<https://doi.org/10.1007/s00285-012-0514-0>). *Journal of Mathematical Biology*.
- [A rigorous model study of the adaptive dynamics of Mendelian diploids](<https://doi.org/10.1007/s00285-012-0562-5>). *Journal of Mathematical Biology*.

### 2013

- [Scaling up predator–prey dynamics using spatial moment equations](<https://doi.org/10.1111/2041-210x.12014>). *Methods in Ecology and Evolution*.
- [Adaptive Dynamics with Interaction Structure](<https://doi.org/10.1086/670192>). *The American Naturalist*.
- [Density games](<https://doi.org/10.1016/j.jtbi.2013.05.029>). *Journal of Theoretical Biology*.
- [Adaptation in a stochastic multi-resources chemostat model](<https://doi.org/10.1016/j.matpur.2013.10.003>). *Journal de Mathématiques Pures et Appliquées*.
- [Scaling Integral Projection Models for Analyzing Size Demography](<https://doi.org/10.1214/13-sts444>). *Statistical Science*.
- [Persistence in fluctuating environments for interacting structured populations](<https://doi.org/10.1007/s00285-013-0739-6>). *Journal of Mathematical Biology*.

### 2014

- [Accounting for Sampling Error When Inferring Population Synchrony from Time-Series Data: A Bayesian State-Space Modelling Approach with Applications](<https://doi.org/10.1371/journal.pone.0087084>). *PLoS ONE*.
- [On using integral projection models to generate demographically driven predictions of species' distributions: development and validation using sparse data](<https://doi.org/10.1111/ecog.00839>). *Ecography*.
- [Sensitivity analysis of coexistence in ecological communities: theory and application](<https://doi.org/10.1111/ele.12350>). *Ecology Letters*.

### 2015

- [Hopf bifurcation in an age-structured population model with two delays](<https://doi.org/10.3934/cpaa.2015.14.657>). *Communications on Pure &amp Applied Analysis*.
- [The Branching Bifurcation of Adaptive Dynamics](<https://doi.org/10.1142/s0218127415400015>). *International Journal of Bifurcation and Chaos*.
- [EVOLUTIONARILY INDUCED ALTERNATIVE STATES AND COEXISTENCE IN SYSTEMS WITH APPARENT COMPETITION](<https://doi.org/10.1111/nrm.12076>). *Natural Resource Modeling*.

### 2016

- [Quantifying demographic uncertainty: Bayesian methods for integral projection models](<https://doi.org/10.1890/15-1526.1>). *Ecological Monographs*.
- [Individual‐based integral projection models: the role of size‐structure on extinction risk and establishment success](<https://doi.org/10.1111/2041-210x.12537>). *Methods in Ecology and Evolution*.
- [Evolutionary Games of Multiplayer Cooperation on Graphs](<https://doi.org/10.1371/journal.pcbi.1005059>). *PLoS Computational Biology*.
- [Fitting state‐space integral projection models to size‐structured time series data to estimate unknown parameters](<https://doi.org/10.1002/eap.1398>). *Ecological Applications*.
- [Universal Asymptotic Clone Size Distribution for General Population Growth](<https://doi.org/10.1007/s11538-016-0221-x>). *Bulletin of Mathematical Biology*.
- [Mechanistic description of population dynamics using dynamic energy budget theory incorporated into integral projection models](<https://doi.org/10.1111/2041-210x.12675>). *Methods in Ecology and Evolution*.
- [Towards robust evolutionary inference with integral projection models](<https://doi.org/10.1111/jeb.13000>). *Journal of Evolutionary Biology*.

### 2017

- [From stochastic, individual-based models to the canonical equation of adaptive dynamics in one step](<https://doi.org/10.1214/16-aap1227>). *The Annals of Applied Probability*.
- [Incorporating variability in simulations of seasonally forced phenology using integral projection models](<https://doi.org/10.1002/ece3.3590>). *Ecology and Evolution*.
- [Demography when history matters: construction and analysis of second-order matrix population models](<https://doi.org/10.1007/s12080-017-0353-0>). *Theoretical Ecology*.

### 2018

- [Demographic variance in heterogeneous populations: matrix models and sensitivity analysis](<https://doi.org/10.1111/oik.04708>). *Oikos*.
- [Coexistence and extinction for stochastic Kolmogorov systems](<https://doi.org/10.1214/17-aap1347>). *The Annals of Applied Probability*. Cited on the roadmap: [Nonlinear environmental noise allows two species to coexist on one resource](competitive-exclusion-in-stochastic-environments/coexistence-on-one-resource-under-nonlinear-noise.md).
- [Fitting functional responses: Direct parameter estimation by simulating differential equations](<https://doi.org/10.1111/2041-210x.13039>). *Methods in Ecology and Evolution*.
- [An expanded modern coexistence theory for empirical applications](<https://doi.org/10.1111/ele.13159>). *Ecology Letters*.
- [Fixation probabilities for the Moran process in evolutionary games with two strategies: graph shapes and large population asymptotics](<https://doi.org/10.1007/s00285-018-1300-4>). *Journal of Mathematical Biology*.

### 2019

- [Regularized S‐map for inference and forecasting with noisy ecological time series](<https://doi.org/10.1111/2041-210x.13150>). *Methods in Ecology and Evolution*.
- [Applying modern coexistence theory to priority effects](<https://doi.org/10.1073/pnas.1803122116>). *Proceedings of the National Academy of Sciences*.
- [Metastability as a Coexistence Mechanism in a Model for Dryland Vegetation Patterns](<https://doi.org/10.1007/s11538-019-00606-z>). *Bulletin of Mathematical Biology*.
- [Persistence and extinction for stochastic ecological models with internal and external variables](<https://doi.org/10.1007/s00285-019-01361-4>). *Journal of Mathematical Biology*.
- [Computation and Simulation of Evolutionary Game Dynamics in Finite Populations](<https://doi.org/10.1038/s41598-019-43102-z>). *Scientific Reports*.
- [Modeling competition, niche, and coexistence between an invasive and a native species in a two‐species metapopulation](<https://doi.org/10.1002/ecy.2700>). *Ecology*.
- [On the Consequences of the Interdependence of Stabilizing and Equalizing Mechanisms](<https://doi.org/10.1086/705347>). *The American Naturalist*.
- [Persistence probability of a random polynomial arising from evolutionary game theory](<https://doi.org/10.1017/jpr.2019.50>). *Journal of Applied Probability*.
- [Mean growth rate when rare is not a reliable metric for persistence of species](<https://doi.org/10.1111/ele.13430>). *Ecology Letters*.

### 2020

<<<<<<<< HEAD:graph/roadmap/Biology/population-dynamics/age-and-stage-structured-populations/matrix-population-models/stochastic-and-random-environment-dynamics/population-dynamics-reading-guide.md
- [A temporal model of territorial defence with antagonistic interactions](<https://doi.org/10.1016/j.tpb.2020.03.005>). *Theoretical Population Biology*. Cited on the roadmap: [Intake rate and active fraction in time-constrained encounter models](../../../species-interactions-and-chemostats/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/ecological-evolutionary-and-tumour-population-models/time-constrained-encounter-models/intake-rate-and-active-fraction.md).
========
- [A temporal model of territorial defence with antagonistic interactions](<https://doi.org/10.1016/j.tpb.2020.03.005>). *Theoretical Population Biology*. Cited on the roadmap: [Intake rate and active fraction in time-constrained encounter models](../../../species-interactions-and-chemostats/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/ecological-evolutionary-and-tumour-population-models/time-constrained-encounter-models/intake-rate-and-active-fraction.md).
>>>>>>>> origin/main:graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/stochastic-and-random-environment-dynamics/population-dynamics-reading-guide.md
- [Intuitive and broadly applicable definitions of niche and fitness differences](<https://doi.org/10.1111/ele.13511>). *Ecology Letters*.

### 2021

- [A general theory of coexistence and extinction for stochastic ecological communities](<https://doi.org/10.1007/s00285-021-01606-1>). *Journal of Mathematical Biology*. Cited on the roadmap: [Extinction from negative weighted invasion rates](stochastic-coexistence-and-invasion-rates/extinction-from-negative-invasion-rates.md).
- [Applying symmetries of elasticities in matrix population models](<https://doi.org/10.1007/s12080-021-00513-x>). *Theoretical Ecology*.
<<<<<<<< HEAD:graph/roadmap/Biology/population-dynamics/age-and-stage-structured-populations/matrix-population-models/stochastic-and-random-environment-dynamics/population-dynamics-reading-guide.md
- [Bifurcation analysis of the predator–prey model with the Allee effect in the predator](<https://doi.org/10.1007/s00285-021-01707-x>). *Journal of Mathematical Biology*. Cited on the roadmap: [Local bifurcations of the predator–prey model with predator Allee effect](../../../species-interactions-and-chemostats/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/predator-prey-model-with-allee-effect-in-the-predator/local-bifurcations.md).
========
- [Bifurcation analysis of the predator–prey model with the Allee effect in the predator](<https://doi.org/10.1007/s00285-021-01707-x>). *Journal of Mathematical Biology*. Cited on the roadmap: [Local bifurcations of the predator–prey model with predator Allee effect](../../../species-interactions-and-chemostats/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/predator-prey-model-with-allee-effect-in-the-predator/local-bifurcations.md).
>>>>>>>> origin/main:graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/stochastic-and-random-environment-dynamics/population-dynamics-reading-guide.md

### 2022

- [Extinction threshold and large population limit of a plant metapopulation model with recurrent extinction events and a seed bank component](<https://doi.org/10.1016/j.tpb.2022.02.003>). *Theoretical Population Biology*.
- [Evaluating the structure-coefficient theorem of evolutionary game theory](<https://doi.org/10.1073/pnas.2119656119>). *Proceedings of the National Academy of Sciences*.
- [Integrating eco‐evolutionary dynamics and modern coexistence theory](<https://doi.org/10.1111/ele.14078>). *Ecology Letters*.
- [Multispecies coexistence in fragmented landscapes](<https://doi.org/10.1073/pnas.2201503119>). *Proceedings of the National Academy of Sciences*.
- [Does deterministic coexistence theory matter in a finite world?](<https://doi.org/10.1002/ecy.3838>). *Ecology*.
- [Permanence via invasion graphs: incorporating community assembly into modern coexistence theory](<https://doi.org/10.1007/s00285-022-01815-2>). *Journal of Mathematical Biology*.

### 2023

- [Heteroclinic cycling and extinction in May–Leonard models with demographic stochasticity](<https://doi.org/10.1007/s00285-022-01859-4>). *Journal of Mathematical Biology*.
- [Integrating eco‐evolutionary dynamics into matrix population models for structured populations: Discrete and continuous frameworks](<https://doi.org/10.1111/2041-210x.14111>). *Methods in Ecology and Evolution*.

### 2024

- [Interstage flow matrices: Population statistic derived from matrix population models](<https://doi.org/10.1111/1365-2745.14303>). *Journal of Ecology*.
- [Impact of a block structure on the Lotka-Volterra model](<https://doi.org/10.24072/pcjournal.460>). *Peer Community Journal*.
- [Unpacking sublinear growth: diversity, stability and coexistence](<https://doi.org/10.1111/oik.10980>). *Oikos*.

### 2025

- [Impacts of Tempo and Mode of Environmental Fluctuations on Population Growth: Slow- and Fast-Limit Approximations of Lyapunov Exponents for Periodic and Random Environments](<https://doi.org/10.1007/s11538-025-01443-z>). *Bulletin of Mathematical Biology*.
