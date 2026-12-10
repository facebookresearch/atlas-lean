# Stochastic kinetics: paths, transient laws and stationary laws

A sample path records a particular history of a continuous-time jump process. In the [Gillespie direct method (stochastic simulation algorithm)](../systems-biology/stochastic-biochemical-dynamics/gillespie-direct-method.md), the total propensity determines the waiting time to the next event. By contrast the master equation advances an entire probability vector. Finite state projection restricts this evolution to a finite set; its accuracy certificate concerns the transient distribution, not the sampling error of one trajectory.

A stationary law answers a third question. For stochastic mass-action kinetics with the rate convention of Anderson, Craciun and Kurtz, suppose the corresponding deterministic system has a positive complex-balanced equilibrium $c$. On a closed irreducible class $\Gamma$, the stationary weight of $x$ is proportional to $\prod_i c_i^{x_i}/x_i!$ for $x\in\Gamma$, and zero outside it. Conditioning on a conservation class can couple the coordinates: the product weights do not imply unconditional independence inside every class. Weak reversibility and deficiency zero give one route to the hypothesis; they are not the definition of stationarity.

## Depends on

- [Gillespie direct method (stochastic simulation algorithm)](../systems-biology/stochastic-biochemical-dynamics/gillespie-direct-method.md)
- [Stochastic deficiency zero theorem](../systems-biology/stochastic-reaction-networks-and-simulation/stochastic-reaction-networks/stochastic-complex-balance-and-deficiency-zero/stochastic-deficiency-zero-theorem.md)

## Sources

- [The finite state projection algorithm for the solution of the chemical master equation](<https://doi.org/10.1063/1.2145882>), Abstract, finite state projection and its error certificate. Propagation of transient probability mass as distinct from Monte Carlo sampling.
- [Product-Form Stationary Distributions for Deficiency Zero Chemical Reaction Networks](<https://doi.org/10.1007/s11538-010-9517-4>), Theorem 4.1 and equation (4.2). Product-form stationary weights and the normalization on an irreducible class.

## Reading list

These 99 publications are ordered by year. A link to a mathematical article identifies a related result; the other citations are not additional graph nodes or proof dependencies.

### 2002

- [Approximate simulation of coupled fast and slow reactions for stochastic chemical kinetics](<https://doi.org/10.1063/1.1505860>). *The Journal of Chemical Physics*.
- [Intrinsic and extrinsic contributions to stochasticity in gene expression](<https://doi.org/10.1073/pnas.162041399>). *Proceedings of the National Academy of Sciences*.

### 2003

- [Fast Evaluation of Fluctuations in Biochemical Networks With the Linear Noise Approximation](<https://doi.org/10.1101/gr.1196503>). *Genome Research*.
- [Stiffness in stochastic chemically reacting systems: The implicit tau-leaping method](<https://doi.org/10.1063/1.1627296>). *The Journal of Chemical Physics*.
- [Stochastic chemical kinetics and the quasi-steady-state assumption: Application to the Gillespie algorithm](<https://doi.org/10.1063/1.1545446>). *The Journal of Chemical Physics*.

### 2004

- [Efficient formulation of the stochastic simulation algorithm for chemically reacting systems](<https://doi.org/10.1063/1.1778376>). *The Journal of Chemical Physics*.
- [Summing up the noise in gene networks](<https://doi.org/10.1038/nature02257>). *Nature*.
- [The slow-scale stochastic simulation algorithm](<https://doi.org/10.1063/1.1824902>). *The Journal of Chemical Physics*.

### 2005

- [Consistency and Stability of Tau-Leaping Schemes for Chemical Reaction Systems](<https://doi.org/10.1137/040603206>). *Multiscale Modeling & Simulation*.
- [Extinction Times for Birth-Death Processes: Exact Results, Continuum Asymptotics, and the Failure of the Fokker--Planck Approximation](<https://doi.org/10.1137/030602800>). *Multiscale Modeling & Simulation*.
- [Nested stochastic simulation algorithm for chemical kinetic systems with disparate rates](<https://doi.org/10.1063/1.2109987>). *The Journal of Chemical Physics*.
- [Sampling Rare Switching Events in Biochemical Networks](<https://doi.org/10.1103/physrevlett.94.018104>). *Physical Review Letters*.
- [Self-regulating gene: An exact solution](<https://doi.org/10.1103/physreve.72.051907>). *Physical Review E*.

### 2006

- [Asymptotic analysis of multiscale approximations to reaction networks](<https://doi.org/10.1214/105051606000000420>). *The Annals of Applied Probability*.
- [Efficient step size selection for the tau-leaping simulation method](<https://doi.org/10.1063/1.2159468>). *The Journal of Chemical Physics*.
- [Linking Stochastic Dynamics to Population Distribution: An Analytical Framework of Gene Expression](<https://doi.org/10.1103/physrevlett.97.168302>). *Physical Review Letters*.
- [Solving the chemical master equation for monomolecular reaction systems analytically](<https://doi.org/10.1007/s00285-006-0034-x>). *Journal of Mathematical Biology*.
- [The finite state projection algorithm for the solution of the chemical master equation](<https://doi.org/10.1063/1.2145882>). *The Journal of Chemical Physics*.

### 2007

- [A modified next reaction method for simulating chemical systems with time dependent propensities and delays](<https://doi.org/10.1063/1.2799998>). *The Journal of Chemical Physics*.
- [Exact stochastic simulation of coupled chemical reactions with delays](<https://doi.org/10.1063/1.2710253>). *The Journal of Chemical Physics*.

### 2008

- [Adaptive Discrete Galerkin Methods Applied to the Chemical Master Equation](<https://doi.org/10.1137/070689759>). *SIAM Journal on Scientific Computing*.
- [A Dynamical Low-Rank Approach to the Chemical Master Equation](<https://doi.org/10.1007/s11538-008-9346-x>). *Bulletin of Mathematical Biology*.
- [Analytical distributions for stochastic gene expression](<https://doi.org/10.1073/pnas.0803850105>). *Proceedings of the National Academy of Sciences*.
- [Differential equation approximations for Markov chains](<https://doi.org/10.1214/07-ps121>). *Probability Surveys*.
- [Effects of Molecular Memory and Bursting on Fluctuations in Gene Expression](<https://doi.org/10.1126/science.1144331>). *Science*.

### 2009

- [The simplicity of completion time distributions for common complex biochemical processes](<https://doi.org/10.1088/1478-3975/7/1/016003>). *Physical Biology*.

### 2010

- [An effective rate equation approach to reaction kinetics in small volumes: Theory and application to biochemical reactions in nonequilibrium steady-state conditions](<https://doi.org/10.1063/1.3454685>). *The Journal of Chemical Physics*.
- [Efficient computation of parameter sensitivities of discrete stochastic chemical reaction networks](<https://doi.org/10.1063/1.3280166>). *The Journal of Chemical Physics*.
- [Product-Form Stationary Distributions for Deficiency Zero Chemical Reaction Networks](<https://doi.org/10.1007/s11538-010-9517-4>). *Bulletin of Mathematical Biology*.

### 2011

- [Approximate Moment Dynamics for Chemically Reacting Systems](<https://doi.org/10.1109/tac.2010.2088631>). *IEEE Transactions on Automatic Control*.
- [Automated estimation of rare event probabilities in biochemical systems](<https://doi.org/10.1063/1.3522769>). *The Journal of Chemical Physics*.
- [Error analysis of tau-leap simulation methods](<https://doi.org/10.1214/10-aap756>). *The Annals of Applied Probability*.
- [How accurate are the nonlinear chemical Fokker-Planck and chemical Langevin equations?](<https://doi.org/10.1063/1.3625958>). *The Journal of Chemical Physics*.
- [Random partitioning of molecules at cell division](<https://doi.org/10.1073/pnas.1013171108>). *Proceedings of the National Academy of Sciences*.
- [Separating intrinsic from extrinsic fluctuations in dynamic biological systems](<https://doi.org/10.1073/pnas.1018832108>). *Proceedings of the National Academy of Sciences*.

### 2012

- [Analytical Results for a Multistate Gene Model](<https://doi.org/10.1137/110852887>). *SIAM Journal on Applied Mathematics*.
- [An Efficient Finite Difference Method for Parameter Sensitivities of Continuous Time Markov Chains](<https://doi.org/10.1137/110849079>). *SIAM Journal on Numerical Analysis*.
- [A study of the accuracy of moment-closure approximations for stochastic chemical kinetics](<https://doi.org/10.1063/1.3702848>). *The Journal of Chemical Physics*.
- [Convergence of stochastic gene networks to hybrid piecewise deterministic processes](<https://doi.org/10.1214/11-aap814>). *The Annals of Applied Probability*.
- [Error Bound for Piecewise Deterministic Processes Modeling Stochastic Reaction Systems](<https://doi.org/10.1137/120871894>). *Multiscale Modeling & Simulation*.
- [Hybrid Stochastic--Deterministic Solution of the Chemical Master Equation](<https://doi.org/10.1137/110825716>). *Multiscale Modeling & Simulation*.
- [Multilevel Monte Carlo for Continuous Time Markov Chains, with Applications in Biochemical Kinetics](<https://doi.org/10.1137/110840546>). *Multiscale Modeling & Simulation*.
- [Weak Error Analysis of Numerical Methods for Stochastic Models of Population Processes](<https://doi.org/10.1137/110849699>). *Multiscale Modeling & Simulation*.

### 2013

- [A closure scheme for chemical master equations](<https://doi.org/10.1073/pnas.1306481110>). *Proceedings of the National Academy of Sciences*.
- [Dynamic Behavior of Stochastic Gene Expression Models in the Presence of Bursting](<https://doi.org/10.1137/12090229x>). *SIAM Journal on Applied Mathematics*.
- [Metastable behavior in Markov processes with internal states](<https://doi.org/10.1007/s00285-013-0723-1>). *Journal of Mathematical Biology*.
- [Separation of time-scales and model reduction for stochastic reaction networks](<https://doi.org/10.1214/12-aap841>). *The Annals of Applied Probability*.
- [Unbiased Estimation of Parameter Sensitivities for Stochastic Chemical Reaction Networks](<https://doi.org/10.1137/120898747>). *SIAM Journal on Scientific Computing*.

### 2014

- [A Scalable Computational Framework for Establishing Long-Term Behavior of Stochastic Reaction Networks](<https://doi.org/10.1371/journal.pcbi.1003669>). *PLoS Computational Biology*.
- [Central limit theorems and diffusion approximations for multiscale Markov chain models](<https://doi.org/10.1214/13-aap934>). *The Annals of Applied Probability*.
- [Complexity of Multilevel Monte Carlo Tau-Leaping](<https://doi.org/10.1137/130940761>). *SIAM Journal on Numerical Analysis*.
- [Direct Solution of the Chemical Master Equation Using Quantized Tensor Trains](<https://doi.org/10.1371/journal.pcbi.1003359>). *PLoS Computational Biology*.
- [Efficient rejection-based simulation of biochemical reactions with stochastic noise and delays](<https://doi.org/10.1063/1.4896985>). *The Journal of Chemical Physics*.
- [Exact Distributions for Stochastic Gene Expression Models with Bursting and Feedback](<https://doi.org/10.1103/physrevlett.113.268105>). *Physical Review Letters*.
- [Regularity and approximability of the solutions to the chemical master equation](<https://doi.org/10.1051/m2an/2014018>). *ESAIM: Mathematical Modelling and Numerical Analysis*.
- [Stochastically-induced bistability in chemical reaction systems](<https://doi.org/10.1214/13-aap946>). *The Annals of Applied Probability*.
- [Stochastic analysis of biochemical reaction networks with absolute concentration robustness](<https://doi.org/10.1098/rsif.2013.0943>). *Journal of The Royal Society Interface*.
- [The complex chemical Langevin equation](<https://doi.org/10.1063/1.4885345>). *The Journal of Chemical Physics*.
- [The Validity of Quasi-Steady-State Approximations in Discrete Stochastic Simulations](<https://doi.org/10.1016/j.bpj.2014.06.012>). *Biophysical Journal*.
- [Validity conditions for moment closure approximations in stochastic chemical kinetics](<https://doi.org/10.1063/1.4892838>). *The Journal of Chemical Physics*.

### 2015

- [A detailed balanced reaction network is sufficient but not necessary for its Markov chain to be detailed balanced](<https://doi.org/10.3934/dcdsb.2015.20.1077>). *Discrete and Continuous Dynamical Systems - B*.
- [Approximate probability distributions of the master equation](<https://doi.org/10.1103/physreve.92.012120>). *Physical Review E*.
- [Jump-Diffusion Approximation of Stochastic Reaction Dynamics: Error Bounds and Algorithms](<https://doi.org/10.1137/140983471>). *Multiscale Modeling & Simulation*.
- [Linear-noise approximation and the chemical master equation agree up to second-order moments for a class of chemical systems](<https://doi.org/10.1103/physreve.92.042124>). *Physical Review E*.
- [Lyapunov Functions, Stationary Distributions, and Non-equilibrium Potential for Reaction Networks](<https://doi.org/10.1007/s11538-015-0102-8>). *Bulletin of Mathematical Biology*.

### 2016

- [Accurate Chemical Master Equation Solution Using Multi-Finite Buffers](<https://doi.org/10.1137/15m1034180>). *Multiscale Modeling & Simulation*.
- [Elimination of intermediate species in multiscale stochastic reaction networks](<https://doi.org/10.1214/15-aap1166>). *The Annals of Applied Probability*.
- [Intercellular Variability in Protein Levels from Stochastic Expression and Noisy Cell Cycle Processes](<https://doi.org/10.1371/journal.pcbi.1004972>). *PLOS Computational Biology*.
- [Product-Form Poisson-Like Distributions and Complex Balanced Reaction Systems](<https://doi.org/10.1137/15m1029916>). *SIAM Journal on Applied Mathematics*. Cited on the roadmap: [Stochastic complex balance is equivalent to deterministic complex balance](../systems-biology/stochastic-reaction-networks-and-simulation/stochastic-reaction-networks/stochastic-complex-balance-and-deficiency-zero/stochastic-complex-balance-is-equivalent-to-deterministic-complex-balance.md).
- [Stochastic Simulation of Biomolecular Networks in Dynamic Environments](<https://doi.org/10.1371/journal.pcbi.1004923>). *PLOS Computational Biology*.

### 2017

- [A finite state projection algorithm for the stationary solution of the chemical master equation](<https://doi.org/10.1063/1.5006484>). *The Journal of Chemical Physics*.
- [Exact lower and upper bounds on stationary moments in stochastic biochemical systems](<https://doi.org/10.1088/1478-3975/aa75c6>). *Physical Biology*.
- [Simplification of Markov chains with infinite state space and the mathematical theory of random gene expression bursts](<https://doi.org/10.1103/physreve.96.032402>). *Physical Review E*.

### 2018

- [Large deviations theory for Markov jump models of chemical reaction networks](<https://doi.org/10.1214/17-aap1344>). *The Annals of Applied Probability*.
- [Linear mapping approximation of gene regulatory networks with stochastic dynamics](<https://doi.org/10.1038/s41467-018-05822-0>). *Nature Communications*.
- [Non-explosivity of Stochastically Modeled Reaction Networks that are Complex Balanced](<https://doi.org/10.1007/s11538-018-0473-8>). *Bulletin of Mathematical Biology*. Cited on the roadmap: [Non-explosivity of complex-balanced stochastic reaction networks](../systems-biology/stochastic-reaction-networks-and-simulation/stochastic-reaction-networks/non-explosivity-of-complex-balanced-stochastic-reaction-networks.md).
- [Some Network Conditions for Positive Recurrence of Stochastically Modeled Reaction Networks](<https://doi.org/10.1137/17m1161427>). *SIAM Journal on Applied Mathematics*.

### 2019

- [A constrained Langevin approximation for chemical reaction networks](<https://doi.org/10.1214/18-aap1421>). *The Annals of Applied Probability*.
- [Bounding the stationary distributions of the chemical master equation via mathematical programming](<https://doi.org/10.1063/1.5100670>). *The Journal of Chemical Physics*.
- [Large deviations of Markov chains with multiple time-scales](<https://doi.org/10.1016/j.spa.2018.09.009>). *Stochastic Processes and their Applications*.
- [Limit theorems for generalized density-dependent Markov chains and bursty stochastic gene regulatory networks](<https://doi.org/10.1007/s00285-019-01445-1>). *Journal of Mathematical Biology*.
- [Quasi-Steady-State Approximations Derived from the Stochastic Model of Enzyme Kinetics](<https://doi.org/10.1007/s11538-019-00574-4>). *Bulletin of Mathematical Biology*.
- [Stationary Distributions and Condensation in Autocatalytic Reaction Networks](<https://doi.org/10.1137/18m1220340>). *SIAM Journal on Applied Mathematics*.
- [Stochastic Gene Expression with a Multistate Promoter: Breaking Down Exact Distributions](<https://doi.org/10.1137/18m1181006>). *SIAM Journal on Applied Mathematics*.
- [The Exit Time Finite State Projection Scheme: Bounding Exit Distributions and Occupation Measures of Continuous-Time Markov Chains](<https://doi.org/10.1137/18m1168261>). *SIAM Journal on Scientific Computing*.

### 2020

- [Analytical distributions for detailed models of stochastic gene expression in eukaryotic cells](<https://doi.org/10.1073/pnas.1910888117>). *Proceedings of the National Academy of Sciences*.
- [Exact solution of stochastic gene expression models with bursting, cell cycle and replication dynamics](<https://doi.org/10.1103/physreve.101.032403>). *Physical Review E*.
- [Seemingly stable chemical kinetics can be stable, marginally stable, or unstable](<https://doi.org/10.4310/cms.2020.v18.n6.a5>). *Communications in Mathematical Sciences*.
- [Tier structure of strongly endotactic reaction networks](<https://doi.org/10.1016/j.spa.2020.07.012>). *Stochastic Processes and their Applications*.

### 2021

- [Frequency Domain Analysis of Fluctuations of mRNA and Protein Copy Numbers within a Cell Lineage: Theory and Experimental Validation](<https://doi.org/10.1103/physrevx.11.021032>). *Physical Review X*.

### 2022

- [Exact Distribution of Threshold Crossing Times for Protein Concentrations: Implication for Biological Timekeeping](<https://doi.org/10.1103/physrevlett.128.048101>). *Physical Review Letters*.
- [Full classification of dynamics for one-dimensional continuous-time Markov chains with polynomial transition rates](<https://doi.org/10.1017/apr.2022.20>). *Advances in Applied Probability*.

### 2023

- [Large Deviation Principle and Thermodynamic Limit of Chemical Master Equation via Nonlinear Semigroup](<https://doi.org/10.1137/22m1505633>). *Multiscale Modeling & Simulation*.
- [Slowest first passage times, redundancy, and menopause timing](<https://doi.org/10.1007/s00285-023-01921-9>). *Journal of Mathematical Biology*. Cited on the roadmap: [Fréchet-type limit of the slowest first passage times under power-law decay](../systems-biology/stochastic-biochemical-dynamics/slowest-first-passage-times/frechet-type-limit-of-the-slowest-first-passage-times.md).
- [Stochastic Reaction Networks Within Interacting Compartments](<https://doi.org/10.1007/s11538-023-01185-w>). *Bulletin of Mathematical Biology*. Cited on the roadmap: [Recurrence and stationary law of reaction networks within interacting compartments](../systems-biology/stochastic-biochemical-dynamics/reaction-networks-in-interacting-compartments/recurrence-and-stationary-law-of-reaction-networks-in-compartments.md).

### 2024

- [Exact Power Spectrum in a Minimal Hybrid Model of Stochastic Gene Expression Oscillations](<https://doi.org/10.1137/23m1560914>). *SIAM Journal on Applied Mathematics*.

### 2025

- [Algebraic formulas for first-passage times of Markov processes in the linear framework](<https://doi.org/10.1007/s11538-025-01524-z>). *Bulletin of Mathematical Biology*.
- [Stationary measures of continuous-time Markov chains with applications to stochastic reaction networks](<https://doi.org/10.1017/apr.2024.70>). *Advances in Applied Probability*.

### 2026

- [Simulating Stochastic Population Dynamics: The Linear Noise Approximation Can Capture Nonlinear Phenomena](<https://doi.org/10.1137/25m1789792>). *SIAM Journal on Applied Dynamical Systems*. Cited on the roadmap: [Linear noise approximation of density-dependent reaction networks](../systems-biology/stochastic-biochemical-dynamics/linear-noise-approximation/linear-noise-approximation-of-density-dependent-reaction-networks.md).
