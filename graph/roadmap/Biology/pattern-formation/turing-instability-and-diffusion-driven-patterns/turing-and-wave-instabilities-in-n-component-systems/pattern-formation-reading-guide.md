# From a Turing band to a pattern: what linear diffusion-driven instability decides

A Turing analysis linearizes a two-species reaction–diffusion system at a homogeneous steady state with kinetic Jacobian $J$ and diffusion matrix $D=\mathrm{diag}(d_u,d_v)$. A Fourier mode of wavenumber $k$ evolves under $J-k^2D$, and when $\operatorname{tr}J<0$ it is unstable exactly when the dispersion polynomial $h(k^2)=\det(J-k^2D)$ is negative [Mode instability iff the dispersion polynomial is negative](../turing-patterns-and-diffusion-driven-instability/is-unstable-mode-iff-dispersion-det-neg.md). In nondimensional form, with linearized kinetics $u+v$ and $-Fu-Gv$ and diffusion ratio $D$, stability without diffusion together with a nonempty unstable band requires $F>G>1$ and $D>D_c=(\sqrt{F-G}+\sqrt F)^2$; the band is $k_-^2<k^2<k_+^2$, between the roots of $Dk^4-(D-G)k^2+(F-G)$ [Nondimensional Turing conditions and the critical diffusion ratio](../bespoke-turing-systems/nondimensional-turing-conditions-and-critical-diffusion-ratio.md). On a bounded interval with Neumann conditions only the wavenumbers $n\pi/L$ occur, so a short domain may contain no unstable mode at all.

Linear instability predicts initial growth of the unstable modes, not the final state. For the bistable model $\partial_tu=-D\nabla^2u-\nabla^4u+au(c-u)(u-b)$ with $c>b>0$, linearized at $u_0=c$, the mode with Laplacian eigenvalue $\rho_k$ grows at rate $\lambda_k=D\rho_k-\rho_k^2+ac(b-c)$, which is positive exactly when $\rho_k$ lies strictly between the roots of $\rho^2-D\rho+ac(c-b)=0$ [Turing instability is not sufficient for a patterned state: bistable examples](../turing-patterns-and-diffusion-driven-instability/turing-instability-insufficient-under-bistability.md). In simulations with Turing-unstable parameters, many trajectories nevertheless showed only transient patterns and settled at the other stable homogeneous equilibrium. That is a finite numerical observation, not a proof that no patterned state exists; existence and stability of a nonlinear pattern are separate questions from the sign of $\lambda_k$.

Growth of the domain changes the spectral problem itself. Under isotropic dilation $X=r(t)x$ the Laplace–Beltrami eigenvalues scale as $\rho_k(t)=\rho_k(0)/r(t)^2$, dilution adds $-(\dot\mu/\mu)U$ to the kinetics with $\mu=r^n$, and the homogeneous base state is in general time-dependent. A sufficient condition for exponential growth of a mode on a time interval then involves $\dot\mu/\mu$, $\ddot\mu/\mu$ and the time derivative of $J$, and it reduces to $\det(J-\rho_kD)<0$ on a static domain [Turing instability conditions on an evolving manifold](../turing-patterns-and-diffusion-driven-instability/turing-conditions-on-evolving-manifolds.md). Instability can hold on a bounded time window only, which is one way domain growth selects the modes that appear.

## Depends on

- [Mode instability iff the dispersion polynomial is negative](../turing-patterns-and-diffusion-driven-instability/is-unstable-mode-iff-dispersion-det-neg.md)
- [Turing instability is not sufficient for a patterned state: bistable examples](../turing-patterns-and-diffusion-driven-instability/turing-instability-insufficient-under-bistability.md)
- [Turing instability conditions on an evolving manifold](../turing-patterns-and-diffusion-driven-instability/turing-conditions-on-evolving-manifolds.md)

## Sources

- [Bespoke Turing Systems](<https://doi.org/10.1007/s11538-021-00870-y>), Section 2.1, Equations (4)–(19). Nondimensional two-species Turing conditions, the unstable wavenumber band and the critical diffusion ratio.
- [Turing Instabilities are Not Enough to Ensure Pattern Formation](<https://doi.org/10.1007/s11538-023-01250-4>), Section 2, equations (1) and (4)–(7), and the simulation results of Section 3. Dispersion relations for bistable Turing-unstable models, and numerical evidence that Turing instability of one equilibrium does not ensure a final patterned state.
- [Turing conditions for pattern forming systems on evolving manifolds](<https://doi.org/10.1007/s00285-021-01552-y>), Sections 2–3, Theorem 3.3 and its static limit, in the numbering of the preprint (arXiv:1904.09683). Sufficient conditions for diffusion-driven growth of a mode on an evolving manifold, involving the dilation rate, and their reduction to the classical determinant condition on a static domain.

## Reading list

These 100 publications are ordered by year. A link to a mathematical article identifies a related result; the other citations are not additional graph nodes or proof dependencies.

### 2002

- [The Dynamics of Multispike Solutions to the One-Dimensional Gierer--Meinhardt Model](<https://doi.org/10.1137/s0036139901393676>). *SIAM Journal on Applied Mathematics*.
- [Mode-doubling and tripling in reaction-diffusion patterns on growing domains: A piecewise linear model](<https://doi.org/10.1007/s002850100112>). *Journal of Mathematical Biology*.
- [Do Morphogen Gradients Arise by Diffusion?](<https://doi.org/10.1016/s1534-5807(02)00179-x>). *Developmental Cell*.
- [Pattern Formation in Reaction–Diffusion Models with Nonuniform Domain Growth](<https://doi.org/10.1006/bulm.2002.0295>). *Bulletin of Mathematical Biology*.
- [Robustness of the BMP morphogen gradient in Drosophila embryonic patterning](<https://doi.org/10.1038/nature01061>). *Nature*.

### 2003

- [Hopf Bifurcations and Oscillatory Instabilities of Spike Solutions for the One-Dimensional Gierer-Meinhardt Model](<https://doi.org/10.1007/s00332-002-0531-z>). *Journal of Nonlinear Science*.
- [A mechanochemical model of angiogenesis and vasculogenesis](<https://doi.org/10.1051/m2an:2003046>). *ESAIM Mathematical Modelling and Numerical Analysis*.
- [Self-Enhanced Ligand Degradation Underlies Robustness of Morphogen Gradients](<https://doi.org/10.1016/s1534-5807(03)00292-2>). *Developmental Cell*.

### 2004

- [Stability analysis of Turing patterns generated by the Schnakenberg model](<https://doi.org/10.1007/s00285-003-0258-y>). *Journal of Mathematical Biology*.

### 2005

- [Stability of spatially periodic pulse patterns in a class of singularly perturbed reaction-diffusion equations](<https://doi.org/10.1512/iumj.2005.54.2792>). *Indiana University Mathematics Journal*.
- [Robust Formation of Morphogen Gradients](<https://doi.org/10.1103/physrevlett.94.018103>). *Physical Review Letters*.
- [Mathematical Modeling of Planar Cell Polarity to Understand Domineering Nonautonomy](<https://doi.org/10.1126/science.1105471>). *Science*.
- [The Existence and Stability of Spike Equilibria in the One‐Dimensional Gray–Scott Model: The Low Feed‐Rate Regime](<https://doi.org/10.1111/j.1467-9590.2005.01554>). *Studies in Applied Mathematics*.
- [Morphogen gradient formation in a complex environment: An anomalous diffusion model](<https://doi.org/10.1103/physreve.72.041916>). *Physical Review E*.
- [Diffusion and scaling during early embryonic pattern formation](<https://doi.org/10.1073/pnas.0509483102>). *Proceedings of the National Academy of Sciences*.
- [Membrane-bound Turing patterns](<https://doi.org/10.1103/physreve.72.061912>). *Physical Review E*.
- [Precise domain specification in the developing Drosophila embryo](<https://doi.org/10.1103/physreve.72.061920>). *Physical Review E*.

### 2006

- [Gene Expression Time Delays and Turing Pattern Formation Systems](<https://doi.org/10.1007/s11538-006-9066-z>). *Bulletin of Mathematical Biology*.
- [Receptor-based models with hysteresis for pattern formation in hydra](<https://doi.org/10.1016/j.mbs.2005.10.004>). *Mathematical Biosciences*.
- [Embryonic pattern scaling achieved by oppositely directed morphogen gradients](<https://doi.org/10.1088/1478-3975/3/2/003>). *Physical Biology*.
- [Mode Transitions in a Model Reaction–Diffusion System Driven by Domain Growth and Noise](<https://doi.org/10.1007/s11538-006-9106-8>). *Bulletin of Mathematical Biology*.
- [Two-stage Turing model for generating pigment patterns on the leopard and the jaguar](<https://doi.org/10.1103/physreve.74.011914>). *Physical Review E*.

### 2007

- [A Mass Conserved Reaction-Diffusion System Captures Properties of Cell Polarity](<https://doi.org/10.1371/journal.pcbi.0030108>). *PLoS Computational Biology*.
- [Finite-Difference Schemes for Reaction–Diffusion Equations Modeling Predator–Prey Interactions in MATLAB](<https://doi.org/10.1007/s11538-006-9062-3>). *Bulletin of Mathematical Biology*.
- [On the mechanism of wing size determination in fly development](<https://doi.org/10.1073/pnas.0607134104>). *Proceedings of the National Academy of Sciences*.
- [The Morphostatic Limit for a Model of Skeletal Pattern Formation in the Vertebrate Limb](<https://doi.org/10.1007/s11538-007-9264-3>). *Bulletin of Mathematical Biology*.
- [The Influence of Cell Mechanics, Cell-Cell Interactions, and Proliferation on Epithelial Packing](<https://doi.org/10.1016/j.cub.2007.11.049>). *Current Biology*.

### 2008

- [Wave-Pinning and Cell Polarity from a Bistable Reaction-Diffusion System](<https://doi.org/10.1529/biophysj.107.120824>). *Biophysical Journal*.
- [Dynamics of Cdc42 network embodies a Turing‐type mechanism of yeast cell polarity](<https://doi.org/10.1016/j.febslet.2008.03.029>). *FEBS Letters*.

### 2009

- [Stability analysis of non-autonomous reaction-diffusion systems: the effects of growing domains](<https://doi.org/10.1007/s00285-009-0293-4>). *Journal of Mathematical Biology*.
- [Analysis of stability and convergence of finite-difference methods for a reaction-diffusion problem on a one-dimensional growing domain](<https://doi.org/10.1093/imanum/drp030>). *IMA Journal of Numerical Analysis*.
- [A Lagrangian particle method for reaction–diffusion systems on deforming surfaces](<https://doi.org/10.1007/s00285-009-0315-2>). *Journal of Mathematical Biology*.

### 2010

- [Scaling of morphogen gradients by an expansion-repression integral feedback control](<https://doi.org/10.1073/pnas.0912734107>). *Proceedings of the National Academy of Sciences*.
- [Stability and bifurcation of nonconstant solutions to a reaction–diffusion system with conservation of mass](<https://doi.org/10.1088/0951-7715/23/6/007>). *Nonlinearity*.
- [Mechanics and remodelling of cell packings in epithelia](<https://doi.org/10.1140/epje/i2010-10677-0>). *The European Physical Journal E*.

### 2011

- [Asymptotic and Bifurcation Analysis of Wave-Pinning in a Reaction-Diffusion Model for Cell Polarization](<https://doi.org/10.1137/10079118x>). *SIAM Journal on Applied Mathematics*.
- [The surface finite element method for pattern formation on evolving biological surfaces](<https://doi.org/10.1007/s00285-011-0401-0>). *Journal of Mathematical Biology*.
- [A Nonlinear Stability Analysis of Vegetative Turing Pattern Formation for an Interaction–Diffusion Plant-Surface Water Model System in an Arid Flat Environment](<https://doi.org/10.1007/s11538-011-9688-7>). *Bulletin of Mathematical Biology*.
- [Stochastic reaction and diffusion on growing domains: Understanding the breakdown of robust pattern formation](<https://doi.org/10.1103/physreve.84.046216>). *Physical Review E*.
- [Turing instabilities in a mathematical model for signaling networks](<https://doi.org/10.1007/s00285-011-0495-4>). *Journal of Mathematical Biology*.

### 2012

- [Mechanistic mathematical model of polarity in yeast](<https://doi.org/10.1091/mbc.e11-10-0837>). *Molecular Biology of the Cell*.
- [Stochastic model for cell polarity](<https://doi.org/10.1214/11-aap788>). *The Annals of Applied Probability*.
- [Turing patterns and apparent competition in predator-prey food webs on networks](<https://doi.org/10.1103/physreve.86.056203>). *Physical Review E*.

### 2013

- [Stochastic Pattern Formation and Spontaneous Polarisation: The Linear Noise Approximation and Beyond](<https://doi.org/10.1007/s11538-013-9827-4>). *Bulletin of Mathematical Biology*.
- [Noise-induced temporal dynamics in Turing systems](<https://doi.org/10.1103/physreve.87.042719>). *Physical Review E*.
- [Spike patterns in a reaction–diffusion ODE model with Turing instability](<https://doi.org/10.1002/mma.2899>). *Mathematical Methods in the Applied Sciences*.
- [Positional information, in bits](<https://doi.org/10.1073/pnas.1315642110>). *Proceedings of the National Academy of Sciences*.
- [An Efficient, Nonlinear Stability Analysis for Detecting Pattern Formation in Reaction Diffusion Systems](<https://doi.org/10.1007/s11538-013-9914-6>). *Bulletin of Mathematical Biology*.
- [A Mechanochemical Model for Embryonic Pattern Formation: Coupling Tissue Mechanics and Morphogen Expression](<https://doi.org/10.1371/journal.pone.0082617>). *PLoS ONE*.

### 2014

- [A selection criterion for patterns in reaction–diffusion systems](<https://doi.org/10.1186/1742-4682-11-7>). *Theoretical Biology and Medical Modelling*.
- [Scaling morphogen gradients during tissue growth by a cell division rule](<https://doi.org/10.1242/dev.107011>). *Development*.
- [Parameter-space topology of models for cell polarity](<https://doi.org/10.1088/1367-2630/16/6/065009>). *New Journal of Physics*.
- [Symmetry breaking in a bulk–surface reaction–diffusion model for signalling networks](<https://doi.org/10.1088/0951-7715/27/8/1805>). *Nonlinearity*.
- [Shaping wave patterns in reaction-diffusion systems](<https://doi.org/10.1103/physreve.90.062911>). *Physical Review E*.

### 2015

- [Ring patterns and their bifurcations in a nonlocal model of biological swarms](<https://doi.org/10.4310/cms.2015.v13.n4.a6>). *Communications in Mathematical Sciences*.
- [Exact Solutions of Linear Reaction-Diffusion Processes on a Uniformly Growing Domain: Criteria for Successful Colonization](<https://doi.org/10.1371/journal.pone.0117949>). *PLoS ONE*.
- [Stability analysis and simulations of coupled bulk-surface reaction–diffusion systems](<https://doi.org/10.1098/rspa.2014.0546>). *Proceedings of the Royal Society A Mathematical Physical and Engineering Sciences*.
- [Theoretical analysis of degradation mechanisms in the formation of morphogen gradients](<https://doi.org/10.1063/1.4926461>). *The Journal of Chemical Physics*.
- [Exact Solutions of Coupled Multispecies Linear Reaction–Diffusion Equations on a Uniformly Growing Domain](<https://doi.org/10.1371/journal.pone.0138894>). *PLoS ONE*.
- [The bulk-surface finite element method for reaction–diffusion systems on stationary volumes](<https://doi.org/10.1016/j.finel.2015.09.002>). *Finite Elements in Analysis and Design*.
- [Stability analysis of reaction-diffusion models on evolving domains: The effects of cross-diffusion](<https://doi.org/10.3934/dcds.2016.36.2133>). *Discrete and Continuous Dynamical Systems*.

### 2016

- [Quasi-steady-state approximation and numerical simulation for a volume-surface reaction-diffusion system](<https://doi.org/10.4310/cms.2016.v14.n6.a5>). *Communications in Mathematical Sciences*.
- [The Fokker–Planck law of diffusion and pattern formation in heterogeneous environments](<https://doi.org/10.1007/s00285-016-0966-8>). *Journal of Mathematical Biology*.
- [High-throughput mathematical analysis identifies Turing networks for patterning with equally diffusing signals](<https://doi.org/10.7554/elife.14022>). *eLife*.
- [An updated kernel-based Turing model for studying the mechanisms of biological pattern formation](<https://doi.org/10.1016/j.jtbi.2016.11.003>). *Journal of Theoretical Biology*.

### 2017

- [Stability, Steady‐State Bifurcations, and Turing Patterns in a Predator–Prey Model with Herd Behavior and Prey‐taxis](<https://doi.org/10.1111/sapm.12165>). *Studies in Applied Mathematics*.
- [History dependence and the continuum approximation breakdown: the impact of domain growth on Turing’s instability](<https://doi.org/10.1098/rspa.2016.0744>). *Proceedings of the Royal Society A Mathematical Physical and Engineering Sciences*.
- [Active Vertex Model for cell-resolution description of epithelial tissue mechanics](<https://doi.org/10.1371/journal.pcbi.1005569>). *PLoS Computational Biology*.
- [Bifurcation analysis of a diffusion-ODE model with Turing instability and hysteresis](<https://doi.org/10.32917/hmj/1499392826>). *Hiroshima Mathematical Journal*.
- [Cross-diffusion-driven Turing instability and weakly nonlinear analysis of Turing patterns in a uni-directional consumer-resource system](<https://doi.org/10.1186/s13661-017-0856-z>). *Boundary Value Problems*.

### 2018

- [Combining Turing and 3D vertex models reproduces autonomous multicellular morphogenesis with undulation, tubulation, and branching](<https://doi.org/10.1038/s41598-018-20678-6>). *Scientific Reports*.
- [Bidirectional transport model of morphogen gradient formation via cytonemes](<https://doi.org/10.1088/1478-3975/aaa64c>). *Physical Biology*.
- [Epithelial vertex models with active biochemical regulation of contractility can explain organized collective cell motility](<https://doi.org/10.1063/1.5023410>). *APL Bioengineering*.
- [Influence of Curvature, Growth, and Anisotropy on the Evolution of Turing Patterns on Growing Manifolds](<https://doi.org/10.1007/s11538-018-0535-y>). *Bulletin of Mathematical Biology*. Cited on the roadmap: [Reaction–diffusion on an anisotropically growing manifold pulled back to a fixed domain](../turing-patterns-and-diffusion-driven-instability/reaction-diffusion-on-anisotropically-growing-manifolds.md).

### 2019

- [Using Experimental Data and Information Criteria to Guide Model Selection for Reaction–Diffusion Problems in Mathematical Biology](<https://doi.org/10.1007/s11538-019-00589-x>). *Bulletin of Mathematical Biology*.
- [Theory of mechanochemical patterning in biphasic biological tissues](<https://doi.org/10.1073/pnas.1813255116>). *Proceedings of the National Academy of Sciences*.
- [Spatial Memory and Taxis-Driven Pattern Formation in Model Ecosystems](<https://doi.org/10.1007/s11538-019-00626-9>). *Bulletin of Mathematical Biology*.
- [Spot patterns of the Schnakenberg reaction–diffusion system on a curved torus](<https://doi.org/10.1088/1361-6544/ab5161>). *Nonlinearity*.

### 2020

- [Stability Analysis of a Bulk–Surface Reaction Model for Membrane Protein Clustering](<https://doi.org/10.1007/s11538-020-00703-4>). *Bulletin of Mathematical Biology*.
- [Large-Scale Dynamics of Self-propelled Particles Moving Through Obstacles: Model Derivation and Pattern Formation](<https://doi.org/10.1007/s11538-020-00805-z>). *Bulletin of Mathematical Biology*.
- [Turing Patterning in Stratified Domains](<https://doi.org/10.1007/s11538-020-00809-9>). *Bulletin of Mathematical Biology*.

### 2021

- [Turing conditions for pattern forming systems on evolving manifolds](<https://doi.org/10.1007/s00285-021-01552-y>). *Journal of Mathematical Biology*. Cited on the roadmap: [Riccati comparison bound for growth of a second-order non-autonomous linear ODE](../turing-patterns-and-diffusion-driven-instability/riccati-comparison-growth-bound.md).
- [Cell polarisation in a bulk-surface model can be driven by both classic and non-classic Turing instability](<https://doi.org/10.1038/s41540-021-00173-x>). *npj Systems Biology and Applications*. Cited on the roadmap: [Bulk-surface activator–inhibitor model of Cdc42 polarisation](../../morphogens-positional-information-and-polarity/wave-pinning-and-local-perturbation-analysis/bulk-surface-turing-model-of-cdc42-polarisation/bulk-surface-activator-inhibitor-model-of-cdc42-polarisation.md).
- [Spots, stripes, and spiral waves in models for static and motile cells: GTPase patterns in cells](<https://doi.org/10.1007/s00285-021-01550-0>). *Journal of Mathematical Biology*. Cited on the roadmap: [Wave-pinning model of GTPase polarization](../../morphogens-positional-information-and-polarity/wave-pinning-and-local-perturbation-analysis/wave-pinning-model-of-gtpase-polarization.md).
- [Bespoke Turing Systems](<https://doi.org/10.1007/s11538-021-00870-y>). *Bulletin of Mathematical Biology*. Cited on the roadmap: [Polynomial kinetics with a prescribed Turing parameter region](../bespoke-turing-systems/polynomial-kinetics-with-a-prescribed-turing-region.md).
- [Incorporating domain growth into hybrid methods for reaction–diffusion systems](<https://doi.org/10.1098/rsif.2020.1047>). *Journal of The Royal Society Interface*.
- [Isolating Patterns in Open Reaction–Diffusion Systems](<https://doi.org/10.1007/s11538-021-00913-4>). *Bulletin of Mathematical Biology*. Cited on the roadmap: [Mixed boundary conditions for activator–inhibitor systems from a heterogeneous medium](../turing-patterns-and-diffusion-driven-instability/mixed-boundary-conditions-from-a-heterogeneous-medium.md).

### 2022

- [Reaction-diffusion equations derived from kinetic models and their Turing instability](<https://doi.org/10.4310/cms.2022.v20.n3.a7>). *Communications in Mathematical Sciences*.
- [Boundary Conditions Cause Different Generic Bifurcation Structures in Turing Systems](<https://doi.org/10.1007/s11538-022-01055-x>). *Bulletin of Mathematical Biology*.
- [Double Hopf bifurcation in nonlocal reaction-diffusion systems with spatial average kernel](<https://doi.org/10.3934/dcdsb.2022176>). *Discrete and Continuous Dynamical Systems - B*.

### 2023

- [The Bulk-Surface Virtual Element Method for Reaction-Diffusion PDEs: Analysis and Applications](<https://doi.org/10.4208/cicp.oa-2022-0204>). *Communications in Computational Physics*.
- [Patterning of nonlocal transport models in biology: The impact of spatial dimension](<https://doi.org/10.1016/j.mbs.2023.109093>). *Mathematical Biosciences*.
- [Optimal control of gene regulatory networks for morphogen-driven tissue patterning](<https://doi.org/10.1016/j.cels.2023.10.004>). *Cell Systems*.
- [Analysing transitions from a Turing instability to large periodic patterns in a reaction-diffusion system](<https://doi.org/10.1088/1361-6544/ad043c>). *Nonlinearity*.
- [A domain-dependent stability analysis of reaction–diffusion systems with linear cross-diffusion on circular domains](<https://doi.org/10.1016/j.nonrwa.2023.104042>). *Nonlinear Analysis Real World Applications*.
- [Bridging the gap between collective motility and epithelial–mesenchymal transitions through the active finite voronoi model](<https://doi.org/10.1039/d3sm00327b>). *Soft Matter*.

### 2024

- [Turing Instabilities are Not Enough to Ensure Pattern Formation](<https://doi.org/10.1007/s11538-023-01250-4>). *Bulletin of Mathematical Biology*. Cited on the roadmap: [Turing instability is not sufficient for a patterned state: bistable examples](../turing-patterns-and-diffusion-driven-instability/turing-instability-insufficient-under-bistability.md).
- [Wave-Pinned Patterns for Cell Polarity—A Catastrophe Theory Explanation](<https://doi.org/10.1137/22m1509758>). *SIAM Journal on Applied Dynamical Systems*.
- [A geometric-tension-dynamics model of epithelial convergent extension](<https://doi.org/10.1073/pnas.2321928121>). *Proceedings of the National Academy of Sciences*.

### 2025

- [Turing pattern theory on homogeneous and heterogeneous higher-order temporal network system](<https://doi.org/10.1063/5.0211728>). *Journal of Mathematical Physics*.
