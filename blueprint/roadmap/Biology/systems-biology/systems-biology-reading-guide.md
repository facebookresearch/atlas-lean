# Observability, structural identifiability and profile likelihood in systems-biology models

Structural identifiability asks whether the input–output map of a model determines its parameters. For a linear compartmental model $\dot x=Ax+u$ with outputs $y_j=x_j$, eliminating unobserved states gives input–output equations whose coefficients are characteristic-polynomial coefficients of $A$ and of a submatrix, and generic local identifiability means that this coefficient map is generically finite-to-one [Identifiable bidirected-tree and directed-cycle compartmental models](identifiability-and-inference/identifiability-of-linear-compartmental-models/identifiable-bidirected-tree-and-directed-cycle-compartmental-models.md). In two compartments with input and output in compartment 1, exchange rates $k_{21},k_{12}$ and leaks $k_{01},k_{02}$, the transfer function is $(s+k_{02}+k_{12})/(s^2+(k_{01}+k_{21}+k_{02}+k_{12})s+(k_{01}+k_{21})(k_{02}+k_{12})-k_{12}k_{21})$: three coefficients for four rates, so the model is unidentifiable. With $k_{02}=0$ the coefficients $k_{12}$, $k_{01}+k_{21}+k_{12}$ and $k_{01}k_{12}$ determine all three remaining rates. Removing leaks or adding inputs and outputs are the standard ways to restore identifiability.

Observability asks which states can be recovered from the outputs, and identifiability can be posed as observability of parameters regarded as states with zero dynamics. The rank of the resulting generalized observability–identifiability matrix, built from Lie derivatives of the outputs, decides local identifiability, for individual parameters as well when the model as a whole is unidentifiable. For an observable linear single-output model, after accounting for known inputs, the successive output derivatives $CA^kx$ give the observable canonical form, whose only parameters are the characteristic-polynomial coefficients; these are globally identifiable and provide an identifiable reparametrization of the original model [Identifiable reparametrization of rational ODE models](identifiability-and-inference/identifiable-reparametrization-of-ode-models/reparametrization-algorithm-for-rational-odes.md).

Structural results assume ideal, noise-free data. With finite noisy measurements the profile likelihood $\mathrm{PL}(\theta_i)=\max_{\theta_j,\,j\ne i}L(\theta)$ separates two failures: a structural non-identifiability, in which functionally related parameters leave the profile flat, and a practical non-identifiability, in which the amount and quality of the data leave the profile too shallow to bound the parameter in one or both directions. Likelihood-based confidence intervals are read from the same profile. A unique optimizer of a fitted objective is not on its own evidence that the data determine the parameters.

## Depends on

- [Identifiable bidirected-tree and directed-cycle compartmental models](identifiability-and-inference/identifiability-of-linear-compartmental-models/identifiable-bidirected-tree-and-directed-cycle-compartmental-models.md)
- [Reparametrization algorithm for rational ODEs](identifiability-and-inference/identifiable-reparametrization-of-ode-models/reparametrization-algorithm-for-rational-odes.md)
- [Global reparametrization of linear ODE models](identifiability-and-inference/identifiable-reparametrization-of-ode-models/global-reparametrization-of-linear-ode-models.md)
- [Compartmental companion-form reparametrization](identifiability-and-inference/identifiable-reparametrization-of-ode-models/compartmental-companion-form-reparametrization.md)
- [Independence of observability-matrix states](identifiability-and-inference/identifiable-reparametrization-of-ode-models/independence-of-observability-matrix-states.md)

## Sources

- [Identifiability Results for Several Classes of Linear Compartment Models](<https://doi.org/10.1007/s11538-015-0098-0>), author abstract. Linear compartment models can be made identifiable by adding inputs, adding outputs or removing leaks, and identifiable strongly connected models can be combined into larger identifiable models.
- [Structural Identifiability Analysis via Extended Observability and Decomposition](<https://doi.org/10.1016/j.ifacol.2016.12.121>), author abstract. Structural identifiability assessed as nonlinear observability by treating parameters as states with zero dynamics and computing the rank of a generalized observability–identifiability matrix, including for individual parameters.
- [Structural and practical identifiability analysis of partially observed dynamical models by exploiting the profile likelihood](<https://doi.org/10.1093/bioinformatics/btp358>), author abstract (Results). The profile likelihood detects structural non-identifiabilities from functionally related parameters and practical non-identifiabilities from limited data, and yields confidence intervals.

## Reading list

These 100 publications are ordered by year. A link to a mathematical article identifies a related result; the other citations are not additional graph nodes or proof dependencies.

### 2002

- [A Probabilistic Algorithm to Test Local Algebraic Observability in Polynomial Time](<https://doi.org/10.1006/jsco.2002.0532>). *Journal of Symbolic Computation*.
- [Untangling the wires: A strategy to trace functional interactions in signaling and gene networks](<https://doi.org/10.1073/pnas.192442699>). *Proceedings of the National Academy of Sciences*.

### 2003

- [Parameter identifiability of nonlinear systems: the role of initial conditions](<https://doi.org/10.1016/s0005-1098(02)00302-3>). *Automatica*.
- [Inferring Genetic Networks and Identifying Compound Mode of Action via Expression Profiling](<https://doi.org/10.1126/science.1081900>). *Science*.
- [Statistical mechanical approaches to models with many poorly known parameters](<https://doi.org/10.1103/physreve.68.021904>). *Physical review. E, Statistical physics, plasmas, fluids, and related interdisciplinary topics*.
- [Simulation Methods for Optimal Experimental Design in Systems Biology](<https://doi.org/10.1177/0037549703040937>). *SIMULATION*.

### 2004

- [Optimal sampling time selection for parameter estimation in dynamic pathway modeling](<https://doi.org/10.1016/j.biosystems.2004.03.007>). *Biosystems*.

### 2005

- [A Shrinkage Approach to Large-Scale Covariance Matrix Estimation and Implications for Functional Genomics](<https://doi.org/10.2202/1544-6115.1175>). *Statistical Applications in Genetics and Molecular Biology*.
- [Causal Protein-Signaling Networks Derived from Multiparameter Single-Cell Data](<https://doi.org/10.1126/science.1105809>). *Science*.

### 2006

- [ARACNE: An Algorithm for the Reconstruction of Gene Regulatory Networks in a Mammalian Cellular Context](<https://doi.org/10.1186/1471-2105-7-s1-s7>). *BMC Bioinformatics*.
- [The Inferelator: an algorithm for learning parsimonious regulatory networks from systems-biology data sets de novo](<https://doi.org/10.1186/gb-2006-7-5-r36>). *Genome biology*.

### 2007

- [Data-based identifiability analysis of non-linear dynamical models](<https://doi.org/10.1093/bioinformatics/btm382>). *Bioinformatics*.
- [From correlation to causation networks: a simple approximate learning algorithm and its application to high-dimensional plant gene expression data](<https://doi.org/10.1186/1752-0509-1-37>). *BMC Systems Biology*.
- [Universally Sloppy Parameter Sensitivities in Systems Biology Models](<https://doi.org/10.1371/journal.pcbi.0030189>). *PLoS Computational Biology*.
- [Parameter Estimation for Differential Equations: a Generalized Smoothing Approach](<https://doi.org/10.1111/j.1467-9868.2007.00610.x>). *Journal of the Royal Statistical Society Series B (Statistical Methodology)*.
- [Bayesian ranking of biochemical system models](<https://doi.org/10.1093/bioinformatics/btm607>). *Bioinformatics*.

### 2008

- [Parameter estimation of ODE’s via nonparametric estimators](<https://doi.org/10.1214/07-ejs132>). *Electronic Journal of Statistics*.
- [A methodology for performing global uncertainty and sensitivity analysis in systems biology](<https://doi.org/10.1016/j.jtbi.2008.04.011>). *Journal of Theoretical Biology*.
- [Mapping global sensitivity of cellular network dynamics: sensitivity heat maps and a global summation law](<https://doi.org/10.1098/rsif.2008.0084.focus>). *Journal of The Royal Society Interface*.
- [Approximate Bayesian computation scheme for parameter inference and model selection in dynamical systems](<https://doi.org/10.1098/rsif.2008.0172>). *Journal of The Royal Society Interface*.
- [Extended Kalman Filter for Estimation of Parameters in Nonlinear State-Space Models of Biochemical Networks](<https://doi.org/10.1371/journal.pone.0003758>). *PLoS ONE*.

### 2009

- [Inferring Dynamic Genetic Networks with Low Order Independencies](<https://doi.org/10.2202/1544-6115.1294>). *Statistical Applications in Genetics and Molecular Biology*.
- [Structural and practical identifiability analysis of partially observed dynamical models by exploiting the profile likelihood](<https://doi.org/10.1093/bioinformatics/btp358>). *Bioinformatics*.
- [An algorithm for finding globally identifiable parameter combinations of nonlinear ODE models using Gröbner Bases](<https://doi.org/10.1016/j.mbs.2009.08.010>). *Mathematical Biosciences*.
- [Optimal Experimental Design for Parameter Estimation of a Cell Signaling Model](<https://doi.org/10.1371/journal.pcbi.1000558>). *PLoS Computational Biology*.
- [Asymptotic efficiency and finite-sample properties of the generalized profiling estimation of parameters in ordinary differential equations](<https://doi.org/10.1214/09-aos724>). *The Annals of Statistics*.

### 2010

- [An iterative identification procedure for dynamic modeling of biochemical networks](<https://doi.org/10.1186/1752-0509-4-11>). *BMC Systems Biology*.
- [Sloppy models, parameter uncertainty, and the role of experimental design](<https://doi.org/10.1039/b918098b>). *Molecular BioSystems*.
- [Inferring Regulatory Networks from Expression Data Using Tree-Based Methods](<https://doi.org/10.1371/journal.pone.0012776>). *PLoS ONE*.

### 2011

- [Parameter estimation in systems biology models using spline approximation](<https://doi.org/10.1186/1752-0509-5-14>). *BMC Systems Biology*.
- [Geometry of nonlinear least squares with applications to sloppy models and optimization](<https://doi.org/10.1103/physreve.83.036701>). *Physical Review E*.
- [Practical limits for reverse engineering of dynamical systems: a statistical analysis of sensitivity and parameter inferability in systems biology models](<https://doi.org/10.1039/c0mb00107d>). *Molecular BioSystems*.
- [Smooth functional tempering for nonlinear differential equation models](<https://doi.org/10.1007/s11222-011-9234-3>). *Statistics and Computing*.
- [Identification of models of heterogeneous cell populations from population snapshot data](<https://doi.org/10.1186/1471-2105-12-125>). *BMC Bioinformatics*.

### 2012

- [An integrated strategy for prediction uncertainty analysis](<https://doi.org/10.1093/bioinformatics/bts088>). *Bioinformatics*.
- [A Bayesian approach to targeted experiment design](<https://doi.org/10.1093/bioinformatics/bts092>). *Bioinformatics*.
- [A methodology for global-sensitivity analysis of time-dependent outputs in systems biology modelling](<https://doi.org/10.1098/rsif.2011.0891>). *Journal of The Royal Society Interface*.
- [Minimal output sets for identifiability](<https://doi.org/10.1016/j.mbs.2012.04.005>). *Mathematical Biosciences*.
- [Bayesian Inference of Signaling Network Topology in a Cancer Cell Line](<https://doi.org/10.1093/bioinformatics/bts514>). *Bioinformatics*.
- [Network inference and biological dynamics](<https://doi.org/10.1214/11-aoas532>). *The Annals of Applied Statistics*.
- [Likelihood based observability analysis and confidence intervals for predictions of dynamic models](<https://doi.org/10.1186/1752-0509-6-120>). *BMC Systems Biology*.
- [The input–output relationship approach to structural identifiability analysis](<https://doi.org/10.1016/j.cmpb.2012.10.012>). *Computer Methods and Programs in Biomedicine*.

### 2013

- [Observability of complex systems](<https://doi.org/10.1073/pnas.1215508110>). *Proceedings of the National Academy of Sciences*.
- [Maximizing the Information Content of Experiments in Systems Biology](<https://doi.org/10.1371/journal.pcbi.1002888>). *PLoS Computational Biology*.
- [Joining forces of Bayesian and frequentist methodology: a study for inference in the presence of non-identifiability](<https://doi.org/10.1098/rsta.2011.0544>). *Philosophical Transactions of the Royal Society A Mathematical Physical and Engineering Sciences*.
- [Near-optimal experimental design for model selection in systems biology](<https://doi.org/10.1093/bioinformatics/btt436>). *Bioinformatics*.
- [Parameter Space Compression Underlies Emergent Theories and Predictive Models](<https://doi.org/10.1126/science.1238723>). *Science*.
- [Identifiable reparametrizations of linear compartment models](<https://doi.org/10.1016/j.jsc.2013.11.002>). *Journal of Symbolic Computation*.

### 2014

- [Bayesian Model Comparison and Parameter Inference in Systems Biology Using Nested Sampling](<https://doi.org/10.1371/journal.pone.0088419>). *PLoS ONE*.
- [Model Selection in Systems Biology Depends on Experimental Design](<https://doi.org/10.1371/journal.pcbi.1003650>). *PLoS Computational Biology*.
- [Prediction uncertainty assessment of a systems biology model requires a sample of the full probability distribution of its parameters](<https://doi.org/10.7717/peerj.433>). *PeerJ*.
- [Bayesian Parameter Inference and Model Selection by Population Annealing in Systems Biology](<https://doi.org/10.1371/journal.pone.0104057>). *PLoS ONE*.
- [Cause and cure of sloppiness in ordinary differential equation models](<https://doi.org/10.1103/physreve.90.023303>). *Physical Review E*.
- [Determining identifiable parameter combinations using subset profiling](<https://doi.org/10.1016/j.mbs.2014.08.008>). *Mathematical Biosciences*.
- [Model Reduction by Manifold Boundaries](<https://doi.org/10.1103/physrevlett.113.098701>). *Physical Review Letters*.
- [A Bayesian active learning strategy for sequential experimental design in systems biology](<https://doi.org/10.1186/s12918-014-0102-6>). *BMC Systems Biology*.
- [Topological sensitivity analysis for systems biology](<https://doi.org/10.1073/pnas.1414026112>). *Proceedings of the National Academy of Sciences*.

### 2015

- [A fast algorithm to assess local structural identifiability](<https://doi.org/10.1016/j.automatica.2015.05.004>). *Automatica*.
- [Higher-order Lie symmetries in identifiability and predictability analysis of dynamic models](<https://doi.org/10.1103/physreve.92.012920>). *Physical Review E*.
- [Identifiability Results for Several Classes of Linear Compartment Models](<https://doi.org/10.1007/s11538-015-0098-0>). *Bulletin of Mathematical Biology*.
- [Robust and efficient parameter estimation in dynamic models of biological systems](<https://doi.org/10.1186/s12918-015-0219-2>). *BMC Systems Biology*.

### 2016

- [On the Existence of Identifiable Reparametrizations for Linear Compartment Models](<https://doi.org/10.1137/15m1038013>). *SIAM Journal on Applied Mathematics*.
- [Structural Identifiability Analysis via Extended Observability and Decomposition](<https://doi.org/10.1016/j.ifacol.2016.12.121>). *IFAC-PapersOnLine*.
- [Learning (from) the errors of a systems biology model](<https://doi.org/10.1038/srep20772>). *Scientific Reports*.
- [Customized Steady-State Constraints for Parameter Estimation in Non-Linear Ordinary Differential Equation Models](<https://doi.org/10.3389/fcell.2016.00041>). *Frontiers in Cell and Developmental Biology*. Cited on the roadmap: [Acyclic steady-state graphs give explicit nonnegative steady states](reaction-network-structure/analytic-steady-states-of-reaction-network-odes/acyclic-steady-state-graphs-give-explicit-nonnegative-steady-states.md).
- [Driving the Model to Its Limit: Profile Likelihood Based Model Reduction](<https://doi.org/10.1371/journal.pone.0162366>). *PLoS ONE*.
- [On the relationship between sloppiness and identifiability](<https://doi.org/10.1016/j.mbs.2016.10.009>). *Mathematical Biosciences*.
- [Structural Identifiability of Dynamic Systems Biology Models](<https://doi.org/10.1371/journal.pcbi.1005153>). *PLoS Computational Biology*.
- [The Limitations of Model-Based Experimental Design and Parameter Estimation in Sloppy Systems](<https://doi.org/10.1371/journal.pcbi.1005227>). *PLoS Computational Biology*.

### 2017

- [Delineating parameter unidentifiabilities in complex models](<https://doi.org/10.1103/physreve.95.032314>). *Physical review. E*.
- [Gene Regulatory Network Inference from Single-Cell Data Using Multivariate Information Measures](<https://doi.org/10.1016/j.cels.2017.08.014>). *Cell Systems*.
- [Observability of Complex Systems: Finding the Gap](<https://doi.org/10.1038/s41598-017-16682-x>). *Scientific Reports*.

### 2018

- [Model Rejection and Parameter Reduction via Time Series](<https://doi.org/10.1137/17m1134548>). *SIAM Journal on Applied Dynamical Systems*.
- [Sufficiently Exciting Inputs for Structurally Identifiable Systems Biology Models](<https://doi.org/10.1016/j.ifacol.2018.09.015>). *IFAC-PapersOnLine*.
- [Optimality and identification of dynamic models in systems biology: an inverse optimal control framework](<https://doi.org/10.1093/bioinformatics/bty139>). *Bioinformatics*.
- [Robust Calibration of High Dimension Nonlinear Dynamical Models for Omics Data: An Application in Cancer Systems Biology](<https://doi.org/10.1109/tcst.2018.2844362>). *IEEE Transactions on Control Systems Technology*.
- [Optimization and profile calculation of ODE models using second order adjoint sensitivity analysis](<https://doi.org/10.1093/bioinformatics/bty230>). *Bioinformatics*.
- [Input-Dependent Structural Identifiability of Nonlinear Systems](<https://doi.org/10.1109/lcsys.2018.2868608>). *IEEE Control Systems Letters*.
- [Determining minimal output sets that ensure structural identifiability](<https://doi.org/10.1371/journal.pone.0207334>). *PLoS ONE*.
- [Experimental design and model reduction in systems biology](<https://doi.org/10.1007/s40484-018-0150-9>). *Quantitative Biology*.

### 2019

- [Linear Compartmental Models: Input-Output Equations and Operations That Preserve Identifiability](<https://doi.org/10.1137/18m1204826>). *SIAM Journal on Applied Mathematics*.
- [Full observability and estimation of unknown inputs, states and parameters of nonlinear biological models](<https://doi.org/10.1098/rsif.2019.0043>). *Journal of The Royal Society Interface*.

### 2020

- [Practical parameter identifiability for spatio-temporal models of cell invasion](<https://doi.org/10.1098/rsif.2020.0055>). *Journal of The Royal Society Interface*.
- [Finding and Breaking Lie Symmetries: Implications for Structural Identifiability and Observability in Biological Modelling](<https://doi.org/10.3390/sym12030469>). *Symmetry*.
- [Global Identifiability of Differential Models](<https://doi.org/10.1002/cpa.21921>). *Communications on Pure and Applied Mathematics*.
- [Efficient exact inference for dynamical systems with noisy measurements using sequential approximate Bayesian computation](<https://doi.org/10.1093/bioinformatics/btaa397>). *Bioinformatics*.
- [Testing structural identifiability by a simple scaling method](<https://doi.org/10.1371/journal.pcbi.1008248>). *PLoS Computational Biology*.
- [Systems biology informed deep learning for inferring parameters and hidden dynamics](<https://doi.org/10.1371/journal.pcbi.1007575>). *PLoS Computational Biology*.
- [Confidence intervals by constrained optimization—An algorithm and software package for practical identifiability analysis in systems biology](<https://doi.org/10.1371/journal.pcbi.1008495>). *PLoS Computational Biology*.

### 2021

- [Structural identifiability of the generalized Lotka–Volterra model for microbiome studies](<https://doi.org/10.1098/rsos.201378>). *Royal Society Open Science*.
- [Computing all identifiable functions of parameters for ODE models](<https://doi.org/10.1016/j.sysconle.2021.105030>). *Systems & Control Letters*.

### 2022

- [Input-Output Equations and Identifiability of Linear ODE Models](<https://doi.org/10.1109/tac.2022.3145571>). *IEEE Transactions on Automatic Control*.
- [Identifiable Paths and Cycles in Linear Compartmental Models](<https://doi.org/10.1007/s11538-022-01007-5>). *Bulletin of Mathematical Biology*.

### 2023

- [Differential Elimination for Dynamical Models via Projections with Applications to Structural Identifiability](<https://doi.org/10.1137/22m1469067>). *SIAM Journal on Applied Algebra and Geometry*.
- [Structural identifiability of biomolecular controller motifs with and without flow measurements as model output](<https://doi.org/10.1371/journal.pcbi.1011398>). *PLoS Computational Biology*.
- [Posterior marginalization accelerates Bayesian inference for dynamical models of biological processes](<https://doi.org/10.1016/j.isci.2023.108083>). *iScience*.
- [Profile-Wise Analysis: A profile likelihood-based workflow for identifiability analysis, estimation, and prediction with mechanistic mathematical models](<https://doi.org/10.1371/journal.pcbi.1011515>). *PLoS Computational Biology*.

### 2025

- [Minimum uncertainty as Bayesian network model selection principle](<https://doi.org/10.1186/s12859-025-06104-5>). *BMC Bioinformatics*.
- [Conformal prediction for uncertainty quantification in dynamic biological systems](<https://doi.org/10.1371/journal.pcbi.1013098>). *PLoS Computational Biology*.

### 2026

- [Simulation-based inference for stochastic nonlinear mixed-effects models with applications in systems biology](<https://doi.org/10.1007/s11222-026-10850-8>). *Statistics and Computing*.
