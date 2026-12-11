# Enzyme kinetics: a nullcline is not a reduced trajectory

In the single-substrate Michaelis–Menten mechanism, let $s$ be free substrate, $c$ the enzyme–substrate complex and $e_0$ total enzyme. With mass-action rates $k_1,k_2>0$, $k_{-1}\geq0$ and $K_M=(k_{-1}+k_2)/k_1$, setting the complex derivative to zero gives the curve $c=e_0s/(K_M+s)$. This is an algebraic statement about the vector field. A solution that reaches this curve need not remain on it as $s$ changes.

A quasi-steady-state approximation makes a stronger claim: after choosing a small parameter, an initial condition and a time scale, the reduced trajectory approximates the full trajectory. For example, the [Rigorous QSSA](../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/abs-sub-reduced-le.md) compares substrate trajectories on a fixed interval of slow time for initially unbound enzyme. It does not assert equality for all times or at every enzyme concentration. Goeke and Walcher explain why the fast subsystem matters even for choosing the initial value of the reduced equation.

## Depends on

- [Rigorous QSSA](../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/abs-sub-reduced-le.md)

## Sources

- [The quasi-steady-state approximations revisited: Timescales, small parameters, singularities, and normal forms in enzyme kinetics](<https://doi.org/10.1016/j.mbs.2020.108339>), §§1–2 and Figure 1. The complex nullcline, the fast transient and the distinction from the slow manifold.
- [A constructive approach to quasi-steady state reductions](<https://doi.org/10.1007/s10910-014-0402-5>), Abstract and introductory statement of the reduction problem. Reduced dynamics and the choice of initial values using first integrals of the fast subsystem.

## Reading list

These 100 publications are ordered by year. A link to a mathematical article identifies a related result; the other citations are not additional graph nodes or proof dependencies.

### 2002

- [A Family of Sparse Polynomial Systems Arising in Chemical Reaction Systems](<https://doi.org/10.1006/jsco.2001.0512>). *Journal of Symbolic Computation*.
- [Asymptotic analysis of two reduction methods for systems of chemical reactions](<https://doi.org/10.1016/s0167-2789(02)00386-x>). *Physica D: Nonlinear Phenomena*.

### 2003

- [Michaelis–Menten kinetics at high enzyme concentrations](<https://doi.org/10.1016/s0092-8240(03)00059-4>). *Bulletin of Mathematical Biology*.

### 2004

- [Analysis of the Computational Singular Perturbation Reduction Method for Chemical Kinetics](<https://doi.org/10.1007/s00332-003-0582-9>). *Journal of Nonlinear Science*.
- [The total quasi-steady-state approximation is valid for reversible enzyme kinetics](<https://doi.org/10.1016/j.jtbi.2003.09.006>). *Journal of Theoretical Biology*.

### 2005

- [Multiple Equilibria in Complex Chemical Reaction Networks: I. The Injectivity Property](<https://doi.org/10.1137/s0036139904440278>). *SIAM Journal on Applied Mathematics*.
- [Projecting to a Slow Manifold: Singularly Perturbed Systems and Legacy Codes](<https://doi.org/10.1137/040608295>). *SIAM Journal on Applied Dynamical Systems*.

### 2006

- [Multiple Equilibria in Complex Chemical Reaction Networks: II. The Species-Reaction Graph](<https://doi.org/10.1137/050634177>). *SIAM Journal on Applied Mathematics*.
- [The Total Quasi-Steady-State Approximation for Fully Competitive Enzyme Reactions](<https://doi.org/10.1007/s11538-006-9136-2>). *Bulletin of Mathematical Biology*.
- [Understanding bistability in complex enzyme-driven reaction networks](<https://doi.org/10.1073/pnas.0602767103>). *Proceedings of the National Academy of Sciences*.

### 2007

- [A Petri net approach to the study of persistence in chemical reaction networks](<https://doi.org/10.1016/j.mbs.2007.07.003>). *Mathematical Biosciences*.
- [Graph-theoretic methods for the analysis of chemical and biochemical networks. I. Multistability and oscillations in ordinary differential equation models](<https://doi.org/10.1007/s00285-007-0099-1>). *Journal of Mathematical Biology*.
- [Modeling Networks of Coupled Enzymatic Reactions Using the Total Quasi-Steady State Approximation](<https://doi.org/10.1371/journal.pcbi.0030045>). *PLoS Computational Biology*.
- [P Matrix Properties, Injectivity, and Stability in Chemical Reaction Systems](<https://doi.org/10.1137/060673412>). *SIAM Journal on Applied Mathematics*.
- [Quasi-steady state in the Michaelis–Menten system](<https://doi.org/10.1016/j.nonrwa.2006.08.004>). *Nonlinear Analysis: Real World Applications*.
- [Quasi-steady-state kinetics at enzyme and substrate concentrations in excess of the Michaelis–Menten constant](<https://doi.org/10.1016/j.jtbi.2006.12.005>). *Journal of Theoretical Biology*.
- [Subnetwork analysis reveals dynamic features of complex (bio)chemical networks](<https://doi.org/10.1073/pnas.0705731104>). *Proceedings of the National Academy of Sciences*.

### 2008

- [Bistability and oscillations in chemical reaction networks](<https://doi.org/10.1007/s00285-008-0234-7>). *Journal of Mathematical Biology*.
- [Global Asymptotic Stability for a Class of Nonlinear Chemical Equations](<https://doi.org/10.1137/070698282>). *SIAM Journal on Applied Mathematics*.
- [Properties of the Michaelis–Menten mechanism in phase space](<https://doi.org/10.1016/j.jmaa.2007.06.078>). *Journal of Mathematical Analysis and Applications*.
- [Reactant Stationary Approximation in Enzyme Kinetics](<https://doi.org/10.1021/jp8026226>). *The Journal of Physical Chemistry A*.
- [Translation-invariant monotone systems, and a global convergence result for enzymatic futile cycles](<https://doi.org/10.1016/j.nonrwa.2006.09.006>). *Nonlinear Analysis: Real World Applications*.

### 2009

- [A multi-time-scale analysis of chemical reaction networks: I. Deterministic systems](<https://doi.org/10.1007/s00285-009-0269-4>). *Journal of Mathematical Biology*.
- [Graph-theoretic characterizations of monotonicity of chemical networks in reaction coordinates](<https://doi.org/10.1007/s00285-009-0309-0>). *Journal of Mathematical Biology*.
- [The smallest chemical reaction system with bistability](<https://doi.org/10.1186/1752-0509-3-90>). *BMC Systems Biology*.
- [Toric dynamical systems](<https://doi.org/10.1016/j.jsc.2008.08.006>). *Journal of Symbolic Computation*.

### 2010

- [Asymptotology of chemical reaction networks](<https://doi.org/10.1016/j.ces.2009.09.005>). *Chemical Engineering Science*.
- [Graph-theoretic criteria for injectivity and unique equilibria in general chemical reaction systems](<https://doi.org/10.1016/j.aam.2009.07.003>). *Advances in Applied Mathematics*.
- [Siphons in Chemical Reaction Networks](<https://doi.org/10.1007/s11538-010-9502-y>). *Bulletin of Mathematical Biology*.
- [Structural Sources of Robustness in Biochemical Reaction Networks](<https://doi.org/10.1126/science.1183372>). *Science*.
- [The Dynamics of Weakly Reversible Population Processes near Facets](<https://doi.org/10.1137/090764098>). *SIAM Journal on Applied Mathematics*.

### 2011

- [A Proof of the Global Attractor Conjecture in the Single Linkage Class Case](<https://doi.org/10.1137/11082631x>). *SIAM Journal on Applied Mathematics*.
- [Chemical Reaction Systems with Toric Steady States](<https://doi.org/10.1007/s11538-011-9685-x>). *Bulletin of Mathematical Biology*.
- [Linear conjugacy of chemical reaction networks](<https://doi.org/10.1007/s10910-011-9817-4>). *Journal of Mathematical Chemistry*.
- [Reduced models of networks of coupled enzymatic reactions](<https://doi.org/10.1016/j.jtbi.2011.02.025>). *Journal of Theoretical Biology*.
- [The Michaelis-Menten-Stueckelberg Theorem](<https://doi.org/10.3390/e13050966>). *Entropy*.
- [Tikhonov's theorem and quasi-steady state](<https://doi.org/10.3934/dcdsb.2011.16.945>). *Discrete and Continuous Dynamical Systems - B*.

### 2012

- [A Linear Framework for Time-Scale Separation in Nonlinear Biochemical Systems](<https://doi.org/10.1371/journal.pone.0036321>). *PLoS ONE*.
- [Atoms of multistationarity in chemical reaction networks](<https://doi.org/10.1007/s10910-012-0072-0>). *Journal of Mathematical Chemistry*.
- [Concordant chemical reaction networks](<https://doi.org/10.1016/j.mbs.2012.05.004>). *Mathematical Biosciences*.
- [Generalized Mass Action Systems: Complex Balancing Equilibria and Sign Vectors of the Stoichiometric and Kinetic-Order Subspaces](<https://doi.org/10.1137/110847056>). *SIAM Journal on Applied Mathematics*.
- [Notes on the Deficiency-One Theorem: Multiple linkage classes](<https://doi.org/10.1016/j.mbs.2011.11.004>). *Mathematical Biosciences*.
- [On the Persistence and Global Stability of Mass-Action Systems](<https://doi.org/10.1137/110840509>). *SIAM Journal on Mathematical Analysis*.
- [Variable Elimination in Chemical Reaction Networks with Mass-Action Kinetics](<https://doi.org/10.1137/110847305>). *SIAM Journal on Applied Mathematics*.

### 2013

- [A graph-theoretical approach for the analysis and model reduction of complex-balanced chemical reaction networks](<https://doi.org/10.1007/s10910-013-0218-8>). *Journal of Mathematical Chemistry*.
- [Laplacian Dynamics on General Graphs](<https://doi.org/10.1007/s11538-013-9884-8>). *Bulletin of Mathematical Biology*.
- [Local and Global Stability of Equilibria for a Class of Chemical Reaction Networks](<https://doi.org/10.1137/120898486>). *SIAM Journal on Applied Dynamical Systems*.
- [On the Mathematical Structure of Balanced Chemical Reaction Networks Governed by Mass Action Kinetics](<https://doi.org/10.1137/11085431x>). *SIAM Journal on Applied Mathematics*.
- [Persistence and Permanence of Mass-Action and Power-Law Dynamical Systems](<https://doi.org/10.1137/100812355>). *SIAM Journal on Applied Mathematics*.
- [Power-Law Kinetics and Determinant Criteria for the Preclusion of Multistationarity in Networks of Interacting Species](<https://doi.org/10.1137/120873388>). *SIAM Journal on Applied Dynamical Systems*.

### 2014

- [A constructive approach to quasi-steady state reductions](<https://doi.org/10.1007/s10910-014-0402-5>). *Journal of Mathematical Chemistry*.
- [A Geometric Approach to the Global Attractor Conjecture](<https://doi.org/10.1137/130928170>). *SIAM Journal on Applied Dynamical Systems*.
- [Autocatalysis in Reaction Networks](<https://doi.org/10.1007/s11538-014-0024-x>). *Bulletin of Mathematical Biology*.
- [Piecewise-linear Lyapunov functions for structural stability of biochemical networks](<https://doi.org/10.1016/j.automatica.2014.08.012>). *Automatica*.
- [Translated Chemical Reaction Networks](<https://doi.org/10.1007/s11538-014-9947-5>). *Bulletin of Mathematical Biology*.

### 2015

- [A Geometric Method for Model Reduction of Biochemical Networks with Polynomial Rate Functions](<https://doi.org/10.1007/s11538-015-0118-0>). *Bulletin of Mathematical Biology*.
- [Detection of Hopf bifurcations in chemical reaction networks using convex coordinates](<https://doi.org/10.1016/j.jcp.2015.02.050>). *Journal of Computational Physics*.
- [Determining “small parameters” for quasi-steady state](<https://doi.org/10.1016/j.jde.2015.02.038>). *Journal of Differential Equations*.
- [Model Reduction of Biochemical Reactions Networks by Tropical Analysis Methods](<https://doi.org/10.1051/mmnp/201510310>). *Mathematical Modelling of Natural Phenomena*.
- [Sign Conditions for Injectivity of Generalized Polynomial Maps with Applications to Chemical Reaction Networks and Real Algebraic Geometry](<https://doi.org/10.1007/s10208-014-9239-3>). *Foundations of Computational Mathematics*.

### 2016

- [Graphical reduction of reaction networks by linear elimination of species](<https://doi.org/10.1007/s00285-016-1028-y>). *Journal of Mathematical Biology*.
- [New Approach to the Stability of Chemical Reaction Networks: Piecewise Linear in Rates Lyapunov Functions](<https://doi.org/10.1109/tac.2015.2427691>). *IEEE Transactions on Automatic Control*.
- [Nonequilibrium Thermodynamics of Chemical Reaction Networks: Wisdom from Stochastic Thermodynamics](<https://doi.org/10.1103/physrevx.6.041064>). *Physical Review X*.
- [Some Results on Injectivity and Multistationarity in Chemical Reaction Networks](<https://doi.org/10.1137/15m1034441>). *SIAM Journal on Applied Dynamical Systems*.

### 2017

- [Classical quasi-steady state reduction—A mathematical characterization](<https://doi.org/10.1016/j.physd.2016.12.002>). *Physica D: Nonlinear Phenomena*.
- [Identifying parameter regions for multistationarity](<https://doi.org/10.1371/journal.pcbi.1005751>). *PLOS Computational Biology*.
- [Polyhedral Lyapunov functions structurally ensure global asymptotic stability of dynamical networks iff the Jacobian is non-singular](<https://doi.org/10.1016/j.automatica.2017.08.022>). *Automatica*.
- [Uniform Approximation of Solutions by Elimination of Intermediate Species in Deterministic Reaction Networks](<https://doi.org/10.1137/16m109260x>). *SIAM Journal on Applied Dynamical Systems*.
- [Which Small Reaction Networks Are Multistationary?](<https://doi.org/10.1137/16m1069705>). *SIAM Journal on Applied Dynamical Systems*.

### 2018

- [A Deficiency-Based Approach to Parametrizing Positive Equilibria of Biochemical Reaction Systems](<https://doi.org/10.1007/s11538-018-00562-0>). *Bulletin of Mathematical Biology*.
- [A Kinetic Analysis of Coupled (or Auxiliary) Enzyme Reactions](<https://doi.org/10.1007/s11538-018-0513-4>). *Bulletin of Mathematical Biology*.
- [Inheritance of oscillation in chemical reaction networks](<https://doi.org/10.1016/j.amc.2017.12.012>). *Applied Mathematics and Computation*.
- [Structural conditions on complex networks for the Michaelis–Menten input–output response](<https://doi.org/10.1073/pnas.1808053115>). *Proceedings of the National Academy of Sciences*.
- [The Inheritance of Nondegenerate Multistationarity in Chemical Reaction Networks](<https://doi.org/10.1137/16m1103506>). *SIAM Journal on Applied Mathematics*.
- [The Structure of MESSI Biological Systems](<https://doi.org/10.1137/17m1113722>). *SIAM Journal on Applied Dynamical Systems*.
- [Towards Differential Geometric Characterization of Slow Invariant Manifolds in Extended Phase Space: Sectional Curvature and Flow Invariance](<https://doi.org/10.1137/16m1106353>). *SIAM Journal on Applied Dynamical Systems*.

### 2019

- [A new Michaelis-Menten equation valid everywhere multi-scale dynamics prevails](<https://doi.org/10.1016/j.mbs.2019.108220>). *Mathematical Biosciences*.
- [Existence of Positive Steady States for Weakly Reversible Mass-Action Systems](<https://doi.org/10.1137/17m115534x>). *SIAM Journal on Mathematical Analysis*.
- [Multistationarity in Structured Reaction Networks](<https://doi.org/10.1007/s11538-019-00572-6>). *Bulletin of Mathematical Biology*.
- [Polynomial Dynamical Systems, Reaction Networks, and Toric Differential Inclusions](<https://doi.org/10.1137/17m1129076>). *SIAM Journal on Applied Algebra and Geometry*.

### 2020

- [An Efficient Characterization of Complex-Balanced, Detailed-Balanced, and Weakly Reversible Systems](<https://doi.org/10.1137/19m1244494>). *SIAM Journal on Applied Mathematics*.
- [Joining and decomposing reaction networks](<https://doi.org/10.1007/s00285-020-01477-y>). *Journal of Mathematical Biology*. Cited on the roadmap: [Monomolecular networks are not nondegenerately multistationary](../systems-biology/chemical-reaction-network-theory/monomolecular-networks-are-not-nondegenerately-multistationary.md).
- [Lower bounds for positive roots and regions of multistationarity in chemical reaction networks](<https://doi.org/10.1016/j.jalgebra.2019.10.002>). *Journal of Algebra*.
- [The quasi-steady-state approximations revisited: Timescales, small parameters, singularities, and normal forms in enzyme kinetics](<https://doi.org/10.1016/j.mbs.2020.108339>). *Mathematical Biosciences*.
- [Tikhonov–Fenichel Reduction for Parameterized Critical Manifolds with Applications to Chemical Reaction Networks](<https://doi.org/10.1007/s00332-020-09610-3>). *Journal of Nonlinear Science*.
- [Universal motifs and the diversity of autocatalytic systems](<https://doi.org/10.1073/pnas.2013527117>). *Proceedings of the National Academy of Sciences*. Cited on the roadmap: [Topological criterion for autocatalysis in diluted reaction networks](../systems-biology/chemical-reaction-network-theory/topological-criterion-for-autocatalysis-in-diluted-networks.md).
- [Weakly Reversible Mass-Action Systems With Infinitely Many Positive Steady States](<https://doi.org/10.1137/19m1303034>). *SIAM Journal on Applied Mathematics*.

### 2022

- [Adding species to chemical reaction networks: Preserving rank preserves nondegenerate behaviours](<https://doi.org/10.1016/j.amc.2022.127109>). *Applied Mathematics and Computation*.
- [Critical Parameters for Singular Perturbation Reductions of Chemical Reaction Networks](<https://doi.org/10.1007/s00332-022-09843-4>). *Journal of Nonlinear Science*.
- [Foundations of static and dynamic absolute concentration robustness](<https://doi.org/10.1007/s00285-022-01823-2>). *Journal of Mathematical Biology*.
- [Kinetic derivation of the Hessian geometric structure in chemical reaction networks](<https://doi.org/10.1103/physrevresearch.4.033066>). *Physical Review Research*.
- [Limit cycles in mass-conserving deficiency-one mass-action systems](<https://doi.org/10.14232/ejqtde.2022.1.42>). *Electronic Journal of Qualitative Theory of Differential Equations*.
- [Multistability of Reaction Networks with One-Dimensional Stoichiometric Subspaces](<https://doi.org/10.1137/21m1424676>). *SIAM Journal on Applied Dynamical Systems*.
- [Quasi-Steady-State and Singular Perturbation Reduction for Reaction Networks with Noninteracting Species](<https://doi.org/10.1137/20m1364503>). *SIAM Journal on Applied Dynamical Systems*.

### 2023

- [Natural Parameter Conditions for Singular Perturbations of Chemical and Biochemical Reaction Networks](<https://doi.org/10.1007/s11538-023-01150-7>). *Bulletin of Mathematical Biology*. Cited on the roadmap: [Competitive-inhibition mechanism](../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/enzyme-inhibition-mechanisms/competitive-inhibition-mechanism.md).
- [The smallest bimolecular mass action reaction networks admitting Andronov–Hopf bifurcation](<https://doi.org/10.1088/1361-6544/acb0a8>). *Nonlinearity*.

### 2024

- [Absolute concentration robustness and multistationarity in reaction networks: Conditions for coexistence](<https://doi.org/10.1017/s0956792523000335>). *European Journal of Applied Mathematics*.
- [Reduction of Chemical Reaction Networks with Approximate Conservation Laws](<https://doi.org/10.1137/22m1543963>). *SIAM Journal on Applied Dynamical Systems*.
- [Rigorous estimates for the quasi-steady state approximation of the Michaelis–Menten reaction mechanism at low enzyme concentrations](<https://doi.org/10.1016/j.nonrwa.2024.104088>). *Nonlinear Analysis: Real World Applications*. Cited on the roadmap: [The hypotheses of the QSSA contract are satisfiable](../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/the-michaelis-menten-qssa-contract-small-paramet/qssa-contract-hypotheses-are-satisfiable.md).

### 2025

- [Accuracy Versus Predominance: Reassessing the Validity of the Quasi-Steady-State Approximation](<https://doi.org/10.1007/s11538-025-01451-z>). *Bulletin of Mathematical Biology*. Cited on the roadmap: [Predominance of the standard QSSA and the Van Slyke-Cullen constant](../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/predominance-of-the-standard-qssa-and-the-van-slyke-cullen-constant.md).
