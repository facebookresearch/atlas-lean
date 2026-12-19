# Flux balance: the optimal value versus the set of optimizers

Suppose that $P=\{v:Sv=0,\;\ell\leq v\leq u\}$ is nonempty and the coordinate bounds are finite. Maximizing a linear objective $c^\mathsf{T}v$ gives a value $z^*$, but not necessarily a unique vector. To ask whether coordinate $j$ is determined at the optimum, minimize and maximize $v_j$ on $P\cap\{v:c^\mathsf{T}v=z^*\}$. Different endpoints exhibit alternate optima. These are coordinate ranges, not independent choices: endpoints for two coordinates need not be attainable together.

The [Feasible fluxes of flux balance analysis](../systems-biology/stochastic-reaction-networks-and-simulation/stochastic-mass-action-metabolic-control-and-flu/fba-feasible.md) and the [Optimal value of flux balance analysis](../systems-biology/stochastic-reaction-networks-and-simulation/stochastic-mass-action-metabolic-control-and-flu/fba-value.md) distinguish the input set from the number returned by optimization. Thermodynamic estimation supplies different information. Component contribution estimates consistent standard reaction Gibbs energies; those estimates are not measurements of the individual fluxes. The first question is about a feasible set, the second about energetic data constraining a model.

## Depends on

- [Feasible fluxes of flux balance analysis](../systems-biology/stochastic-reaction-networks-and-simulation/stochastic-mass-action-metabolic-control-and-flu/fba-feasible.md)
- [Optimal value of flux balance analysis](../systems-biology/stochastic-reaction-networks-and-simulation/stochastic-mass-action-metabolic-control-and-flu/fba-value.md)

## Sources

- [The effects of alternate optimal solutions in constraint-based genome-scale metabolic models](<https://doi.org/10.1016/j.ymben.2003.09.002>), Abstract, alternate optimal solutions and flux ranges. A common optimal objective can coexist with different feasible flux distributions.
- [Consistent Estimation of Gibbs Energy Using Component Contributions](<https://doi.org/10.1371/journal.pcbi.1003098>), Abstract and Author Summary. Decomposition of reaction Gibbs-energy estimates into reactant and group contributions subject to consistency.

## Reading list

These 88 publications are ordered by year. A link to a mathematical article identifies a related result; the other citations are not additional graph nodes or proof dependencies.

### 2002

- [Analysis of optimality in natural and perturbed metabolic networks](<https://doi.org/10.1073/pnas.232349399>). *Proceedings of the National Academy of Sciences*.
- [Combinatorial Complexity of Pathway Analysis in Metabolic Networks](<https://doi.org/10.1023/a:1020390132244>). *Molecular Biology Reports*.
- [Control Analysis for Autonomously Oscillating Biochemical Networks](<https://doi.org/10.1016/s0006-3495(02)75377-0>). *Biophysical Journal*.
- [Cumulative bondomers: A new concept in flux analysis from 2D \[13C,1H\] COSY NMR data](<https://doi.org/10.1002/bit.10429>). *Biotechnology and Bioengineering*.
- [Dynamic Flux Balance Analysis of Diauxic Growth in Escherichia coli](<https://doi.org/10.1016/s0006-3495(02)73903-9>). *Biophysical Journal*.
- [Energy Balance for Analysis of Complex Metabolic Networks](<https://doi.org/10.1016/s0006-3495(02)75150-3>). *Biophysical Journal*.
- [Evolutionary Consequences of Tradeoffs between Yield and Rate of ATP Production](<https://doi.org/10.1524/zpch.2002.216.1.051>). *Zeitschrift für Physikalische Chemie*.
- [Metabolic network structure determines key aspects of functionality and regulation](<https://doi.org/10.1038/nature01166>). *Nature*.
- [Reaction routes in biochemical reaction systems: Algebraic properties, validated calculation procedure and example from nucleotide metabolism](<https://doi.org/10.1007/s002850200143>). *Journal of Mathematical Biology*.

### 2003

- [A Frequency Domain Approach to Sensitivity Analysis of Biochemical Networks](<https://doi.org/10.1021/jp036567u>). *The Journal of Physical Chemistry B*.
- [An Integrated Model of Cardiac Mitochondrial Energy Metabolism and Calcium Dynamics](<https://doi.org/10.1016/s0006-3495(03)75079-6>). *Biophysical Journal*.
- [Metabolic isotopomer labeling systems. Part II: structural flux identifiability analysis](<https://doi.org/10.1016/s0025-5564(02)00222-5>). *Mathematical Biosciences*.
- [Optimization‐based framework for inferring and testing hypothesized metabolic objective functions](<https://doi.org/10.1002/bit.10617>). *Biotechnology and Bioengineering*.
- [Sensitivity analysis of stoichiometric networks: an extension of metabolic control analysis to non-steady state trajectories](<https://doi.org/10.1016/s0022-5193(03)00011-0>). *Journal of Theoretical Biology*.
- [Stoichiometric network theory for nonequilibrium biochemical systems](<https://doi.org/10.1046/j.1432-1033.2003.03357.x>). *European Journal of Biochemistry*.
- [The Convex Basis of the Left Null Space of the Stoichiometric Matrix Leads to the Definition of Metabolically Meaningful Pools](<https://doi.org/10.1016/s0006-3495(03)74450-6>). *Biophysical Journal*.
- [The effects of alternate optimal solutions in constraint-based genome-scale metabolic models](<https://doi.org/10.1016/j.ymben.2003.09.002>). *Metabolic Engineering*.

### 2004

- [Computation of elementary modes: a unifying framework and the new binary approach](<https://doi.org/10.1186/1471-2105-5-175>). *BMC Bioinformatics*.
- [Flux Coupling Analysis of Genome-Scale Metabolic Network Reconstructions](<https://doi.org/10.1101/gr.1926504>). *Genome Research*. Cited on the roadmap: [Flux coupling relations and their feasibility tests](../systems-biology/metabolic-networks/flux-coupling-analysis/flux-coupling-relations-and-feasibility-tests.md).
- [Metabolic Control Analysis under Uncertainty: Framework Development and Case Studies](<https://doi.org/10.1529/biophysj.104.048090>). *Biophysical Journal*.
- [The principle of flux minimization and its application to estimate stationary fluxes in metabolic networks](<https://doi.org/10.1111/j.1432-1033.2004.04213.x>). *European Journal of Biochemistry*.
- [Thermodynamic constraints for biochemical networks](<https://doi.org/10.1016/j.jtbi.2004.01.008>). *Journal of Theoretical Biology*.

### 2005

- [A Biophysical Model of the Mitochondrial Respiratory System and Oxidative Phosphorylation](<https://doi.org/10.1371/journal.pcbi.0010036>). *PLoS Computational Biology*.
- [Expanding Metabolic Networks: Scopes of Compounds, Robustness, and Evolution](<https://doi.org/10.1007/s00239-005-0027-1>). *Journal of Molecular Evolution*.
- [Functional stoichiometric analysis of metabolic networks](<https://doi.org/10.1093/bioinformatics/bti674>). *Bioinformatics*.

### 2006

- [Bringing metabolic networks to life: convenience rate law and thermodynamic constraints](<https://doi.org/10.1186/1742-4682-3-41>). *Theoretical Biology and Medical Modelling*.
- [Determination of confidence intervals of metabolic fluxes estimated from stable isotope measurements](<https://doi.org/10.1016/j.ymben.2006.01.004>). *Metabolic Engineering*.
- [Experimental design principles for isotopically instationary 13C labeling experiments](<https://doi.org/10.1002/bit.20803>). *Biotechnology and Bioengineering*.
- [Modular metabolic control analysis of large responses](<https://doi.org/10.1111/j.1742-4658.2006.05575.x>). *The FEBS Journal*.
- [Putative regulatory sites unraveled by network‐embedded thermodynamic analysis of metabolome data](<https://doi.org/10.1038/msb4100074>). *Molecular Systems Biology*.
- [Structural kinetic modeling of metabolic networks](<https://doi.org/10.1073/pnas.0600013103>). *Proceedings of the National Academy of Sciences*.
- [Systematic assignment of thermodynamic constraints in metabolic network models](<https://doi.org/10.1186/1471-2105-7-512>). *BMC Bioinformatics*. Cited on the roadmap: [Flux balance with fixed chemical potentials is a bounded linear program](../systems-biology/stochastic-reaction-networks-and-simulation/stochastic-mass-action-metabolic-control-and-flu/thermodynamic-flux-balance/fixed-potential-flux-balance-bounds.md).

### 2007

- [An elementary metabolite unit (EMU) based method of isotopically nonstationary flux analysis](<https://doi.org/10.1002/bit.21632>). *Biotechnology and Bioengineering*.
- [Elementary metabolite units (EMU): A novel framework for modeling isotopic distributions](<https://doi.org/10.1016/j.ymben.2006.09.001>). *Metabolic Engineering*.
- [Intracellular crowding defines the mode and sequence of substrate uptake by Escherichia coli and constrains its metabolic activity](<https://doi.org/10.1073/pnas.0609845104>). *Proceedings of the National Academy of Sciences*.
- [Relationship between Thermodynamic Driving Force and One-Way Fluxes in Reversible Processes](<https://doi.org/10.1371/journal.pone.0000144>). *PLoS ONE*.
- [Something from nothing − bridging the gap between constraint‐based and kinetic modelling](<https://doi.org/10.1111/j.1742-4658.2007.06076.x>). *The FEBS Journal*.
- [Thermodynamics-Based Metabolic Flux Analysis](<https://doi.org/10.1529/biophysj.106.093138>). *Biophysical Journal*.
- [The stability and robustness of metabolic states: identifying stabilizing sites in metabolic networks](<https://doi.org/10.1038/msb4100186>). *Molecular Systems Biology*.
- [The Thermodynamic Meaning of Metabolic Exchange Fluxes](<https://doi.org/10.1529/biophysj.106.099895>). *Biophysical Journal*.
- [The thermodynamics and kinetics of microbial metabolism](<https://doi.org/10.2475/04.2007.01>). *American Journal of Science*.
- [The topology of metabolic isotope labeling networks](<https://doi.org/10.1186/1471-2105-8-315>). *BMC Bioinformatics*. Cited on the roadmap: [Edge counts on the weight levels of the cumomer cascade](../systems-biology/metabolic-networks/cumomer-labeling-networks/edge-counts-on-the-weight-levels-of-the-cumomer-cascade.md).

### 2008

- [An analytic and systematic framework for estimating metabolic flux ratios from 13C tracer experiments](<https://doi.org/10.1186/1471-2105-9-266>). *BMC Bioinformatics*.
- [Ensemble Modeling of Metabolic Networks](<https://doi.org/10.1529/biophysj.108.135442>). *Biophysical Journal*.
- [Identification of optimal measurement sets for complete flux elucidation in metabolic flux analysis experiments](<https://doi.org/10.1002/bit.21926>). *Biotechnology and Bioengineering*.
- [Identifying and characterising regulatory metabolites with generalised supply–demand analysis](<https://doi.org/10.1016/j.jtbi.2007.10.032>). *Journal of Theoretical Biology*.
- [Large-scale computation of elementary flux modes with bit pattern trees](<https://doi.org/10.1093/bioinformatics/btn401>). *Bioinformatics*.

### 2009

- [A new constraint-based description of the steady-state flux cone of metabolic networks](<https://doi.org/10.1016/j.dam.2008.06.039>). *Discrete Applied Mathematics*. Cited on the roadmap: [Flux coupling relations and their feasibility tests](../systems-biology/metabolic-networks/flux-coupling-analysis/flux-coupling-relations-and-feasibility-tests.md).
- [Can the whole be less than the sum of its parts? Pathway analysis in genome-scale metabolic networks using elementary flux patterns](<https://doi.org/10.1101/gr.090639.108>). *Genome Research*.
- [Modes and cuts in metabolic networks: Complexity and algorithms](<https://doi.org/10.1016/j.biosystems.2008.06.015>). *Biosystems*.
- [Shifts in growth strategies reflect tradeoffs in cellular economics](<https://doi.org/10.1038/msb.2009.82>). *Molecular Systems Biology*.

### 2010

- [Interdependence of Cell Growth and Gene Expression: Origins and Consequences](<https://doi.org/10.1126/science.1192588>). *Science*.

### 2011

- [Elimination of Thermodynamically Infeasible Loops in Steady-State Metabolic Models](<https://doi.org/10.1016/j.bpj.2010.12.3707>). *Biophysical Journal*.
- [Fast computation of minimal elementary decompositions of metabolic flux vectors](<https://doi.org/10.1016/j.automatica.2011.01.011>). *Automatica*.
- [Fluxomers: a new approach for 13C metabolic flux analysis](<https://doi.org/10.1186/1752-0509-5-129>). *BMC Systems Biology*.
- [influx_s: increasing numerical stability and precision for metabolic flux analysis in isotope labelling experiments](<https://doi.org/10.1093/bioinformatics/btr716>). *Bioinformatics*.

### 2012

- [Analysis of Metabolic Subnetworks by Flux Cone Projection](<https://doi.org/10.1186/1748-7188-7-17>). *Algorithms for Molecular Biology*. Cited on the roadmap: [Elementary flux patterns are supports of projected cone elementary modes](../systems-biology/metabolic-networks/projected-flux-cones/elementary-flux-patterns-are-supports-of-projected-cone-elementary-modes.md).
- [A proof for loop-law constraints in stoichiometric metabolic networks](<https://doi.org/10.1186/1752-0509-6-140>). *BMC Systems Biology*. Cited on the roadmap: [Loopless flux constraint is equivalent to the absence of internal loops](../systems-biology/metabolic-networks/thermodynamic-loop-law-in-constraint-based-models/loopless-flux-constraint-is-equivalent-to-absence-of-loops.md).
- [A variational principle for computing nonequilibrium fluxes and potentials in genome-scale biochemical networks](<https://doi.org/10.1016/j.jtbi.2011.09.029>). *Journal of Theoretical Biology*.
- [F2C2: a fast tool for the computation of flux coupling in genome-scale metabolic networks](<https://doi.org/10.1186/1471-2105-13-57>). *BMC Bioinformatics*. Cited on the roadmap: [Flux coupling relations and the kernel test for full coupling](../systems-biology/metabolic-networks/flux-coupling-analysis/flux-coupling-relations-and-kernel-test-for-full-coupling.md).
- [OptCom: A Multi-Level Optimization Framework for the Metabolic Modeling and Analysis of Microbial Communities](<https://doi.org/10.1371/journal.pcbi.1002363>). *PLoS Computational Biology*.
- [Selection of tracers for 13C-Metabolic Flux Analysis using Elementary Metabolite Units (EMU) basis vector methodology](<https://doi.org/10.1016/j.ymben.2011.12.005>). *Metabolic Engineering*.

### 2013

- [Consistent Estimation of Gibbs Energy Using Component Contributions](<https://doi.org/10.1371/journal.pcbi.1003098>). *PLoS Computational Biology*.
- [Fast thermodynamically constrained flux variability analysis](<https://doi.org/10.1093/bioinformatics/btt059>). *Bioinformatics*.
- [Flux modules in metabolic networks](<https://doi.org/10.1007/s00285-013-0731-1>). *Journal of Mathematical Biology*.
- [Glycolytic strategy as a tradeoff between energy yield and protein cost](<https://doi.org/10.1073/pnas.1215283110>). *Proceedings of the National Academy of Sciences*.

### 2014

- [Emergence of robust growth laws from optimal regulation of ribosome synthesis](<https://doi.org/10.15252/msb.20145379>). *Molecular Systems Biology*.
- [Enzyme allocation problems in kinetic metabolic networks: Optimal solutions are elementary flux modes](<https://doi.org/10.1016/j.jtbi.2013.11.015>). *Journal of Theoretical Biology*.
- [Pathway Thermodynamics Highlights Kinetic Obstacles in Central Metabolism](<https://doi.org/10.1371/journal.pcbi.1003483>). *PLoS Computational Biology*.

### 2015

- [CycleFreeFlux: efficient removal of thermodynamically infeasible loops from flux distributions](<https://doi.org/10.1093/bioinformatics/btv096>). *Bioinformatics*.
- [Efficient solution of ordinary differential equations with a parametric lexicographic linear program embedded](<https://doi.org/10.1007/s00211-015-0760-3>). *Numerische Mathematik*.
- [Mechanistic links between cellular trade-offs, gene expression, and growth](<https://doi.org/10.1073/pnas.1416533112>). *Proceedings of the National Academy of Sciences*.
- [Sensitivity of chemical reaction networks: A structural approach. 1. Examples and the carbon metabolic network](<https://doi.org/10.1016/j.jtbi.2014.10.025>). *Journal of Theoretical Biology*.

### 2016

- [Constrained Allocation Flux Balance Analysis](<https://doi.org/10.1371/journal.pcbi.1004913>). *PLOS Computational Biology*.
- [Dynamical Allocation of Cellular Resources as an Optimal Control Problem: Novel Insights into Microbial Growth Strategies](<https://doi.org/10.1371/journal.pcbi.1004802>). *PLOS Computational Biology*.
- [Elementary Vectors and Conformal Sums in Polyhedral Geometry and their Relevance for Metabolic Pathway Analysis](<https://doi.org/10.3389/fgene.2016.00090>). *Frontiers in Genetics*. Cited on the roadmap: [Conformal sums of elementary vectors in polyhedral cones](../systems-biology/metabolic-networks/conformal-decomposition-into-elementary-vectors/conformal-sums-of-elementary-vectors-in-polyhedral-cones.md).
- [Identification of Conserved Moieties in Metabolic Networks by Graph Theoretical Analysis of Atom Transition Networks](<https://doi.org/10.1371/journal.pcbi.1004999>). *PLOS Computational Biology*.
- [Law of Localization in Chemical Reaction Networks](<https://doi.org/10.1103/physrevlett.117.048101>). *Physical Review Letters*.
- [The Protein Cost of Metabolic Fluxes: Prediction from Enzymatic Rate Laws and Cost Minimization](<https://doi.org/10.1371/journal.pcbi.1005167>). *PLOS Computational Biology*.

### 2017

- [Improving the phenotype predictions of a yeast genome‐scale metabolic model by incorporating enzymatic constraints](<https://doi.org/10.15252/msb.20167411>). *Molecular Systems Biology*.

### 2018

- [Flux tope analysis: studying the coordination of reaction directions in metabolic networks](<https://doi.org/10.1093/bioinformatics/bty550>). *Bioinformatics*.
- [Statistical mechanics for metabolic networks during steady state growth](<https://doi.org/10.1038/s41467-018-05417-9>). *Nature Communications*.

### 2019

- [The number of active metabolic pathways is bounded by the number of cellular constraints at maximal metabolic rates](<https://doi.org/10.1371/journal.pcbi.1006858>). *PLOS Computational Biology*.

### 2020

- [An analytical theory of balanced cellular growth](<https://doi.org/10.1038/s41467-020-14751-w>). *Nature Communications*. Cited on the roadmap: [Balance equation of optimal density-constrained growth](../systems-biology/metabolic-networks/growth-balance-analysis/balance-equation-of-optimal-density-constrained-growth.md).
- [Ribosome Composition Maximizes Cellular Growth Rates in E. coli](<https://doi.org/10.1103/physrevlett.125.028103>). *Physical Review Letters*.

### 2021

- [Emergence and propagation of epistasis in metabolic networks](<https://doi.org/10.7554/elife.60200>). *eLife*.

### 2023

- [Geometric algorithms for sampling the flux space of metabolic networks](<https://doi.org/10.20382/jocg.v14i1a8>). *Journal of Computational Geometry*.
- [Mathematical properties of optimal fluxes in cellular reaction networks at balanced growth](<https://doi.org/10.1371/journal.pcbi.1011156>). *PLOS Computational Biology*.
