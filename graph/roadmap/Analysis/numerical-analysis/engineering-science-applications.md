# Engineering and science applications of scientific computing

This guide maps the applications side of a scientific and engineering computing curriculum, from the undergraduate core to graduate electives. For each application area it names the models a course works with, the computational tasks they lead to, the pages of this graph that hold the mathematics, and course projects. Every project states its model, its computational task, the diagnostics that check the computation, the regime in which the model is valid, and outcomes that can be measured and graded. The guide states no result of its own; the statements it relies on are on the pages it links.

Physical, chemical and biological laws are not restated here. The guide links the existing pages for them and adds only what computation needs on top: how a model is discretized and solved, how the result is checked, and how far it can be trusted.

## How to read the guide

Each project is tagged by level: **U** for the undergraduate core, **G** for the graduate core and **E** for electives, mostly at graduate level. A student meets the areas in roughly the order below, but a course in one discipline can take its own area first and borrow the cross-cutting practice of the last three sections.

Every project follows one template.

- **Model**: the equations and their assumptions.
- **Task**: what is discretized, solved or sampled, and with which class of method.
- **Diagnostics**: the checks that the computation is right (conservation, convergence at the expected order, comparison with exact or published solutions, residuals).
- **Validity**: where the model describes the physical system, usually through dimensionless groups or explicit bounds.
- **Outcomes**: the numbers the student reports and the threshold or trend against which they are graded.

## Prerequisites

- **Calculus, linear algebra and differential equations**, at the level of a first course in each. MIT's 18.085 lists multivariable calculus and differential equations as its prerequisites.
- **Programming** in a high-level language, with version control and scripting habits ([Reproducible computational workflows](simulation-verification-and-validation/reproducible-computational-workflows.md)).
- **Core numerical methods**: [Floating-point rounding](../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/floating-point-rounding/README.md), [Matrix decompositions and linear systems](../../LinearAlgebra/matrix-decompositions/README.md), [Newton's method](nonlinear-equations-and-optimisation-methods/newton-s-method/README.md), [Polynomial and spline interpolation](quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/README.md), [Numerical quadrature](quadrature-interpolation-and-differentiation/numerical-quadrature/README.md), [Euler method](discretization-of-differential-equations/euler-method/README.md) and [Runge–Kutta methods](discretization-of-differential-equations/runge-kutta-methods/README.md).
- **Discretization of PDEs**: [Finite element method in one dimension](discretization-of-differential-equations/finite-element-methods/finite-element-method-in-one-dimension/README.md), [Conservative finite-volume schemes](discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/conservative-finite-volume-schemes/README.md), [Upwind scheme](discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/upwind-scheme/README.md) and the [CFL condition](discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/cfl-condition-numerical-domain-of-dependence-must-contain-th.md).
- **Probability and statistics**: [Statistical estimation](../../Probability/statistical-estimation/README.md), [Markov chains](../../Probability/markov-chains/README.md) and [Monte Carlo estimation](../../ComputerScience/randomized-algorithms/monte-carlo-estimation/README.md).
- **Modelling with units**: [Quantity calculus and dimensionless groups](../../Physics/quantities-and-measurement/quantity-calculus-and-dimensionless-groups/README.md).

## Learning outcomes

A student who completes the undergraduate core can:

1. turn a physical description into a dimensionless mathematical model and name its assumptions and the parameter ranges where they hold;
2. choose a discretization and a solver for a linear or nonlinear algebraic system, an initial-value problem and a model elliptic, parabolic or hyperbolic PDE, and justify the choice by accuracy, stability and cost;
3. verify a code by a convergence study at the expected order, including a manufactured solution;
4. check conservation, symmetry and limiting cases of computed results and explain any discrepancy;
5. report a result with an estimate of its numerical error and a reproducible record of how it was produced.

A student who completes the graduate core can, in addition:

6. formulate and solve a coupled or multiscale problem, choosing between monolithic and partitioned coupling, and test the coupling for stability and conservation;
7. compute gradients of an objective by an adjoint method, check them against finite differences, and use them in a design optimization; and build a reduced-order model whose error is estimated on parameters it was not trained on;
8. propagate input uncertainty to an output of interest, compare the result with experimental data by a quantitative validation metric, and state the domain in which the model is validated;
9. measure and model the parallel performance of a code (strong and weak scaling, roofline placement) and identify its bottleneck;
10. read the research literature of one application area critically, reproducing a published computation and assessing its verification and validation.

## Course sequences

The scope below follows public course pages listed under Sources.

- **Undergraduate core, two semesters.** A first course in applied linear algebra, differential equations, Fourier methods and the algorithms behind them (LU, QR, eigenvalues, the SVD, finite differences, finite elements, the FFT), with applications to networks, structures and estimation, as in 18.085. A second course in modelling and simulation across continuum, atomistic and quantum descriptions, as in 3.021J, or in one discipline's numerical methods, as in the undergraduate finite element course 2.092 or a computational astrophysics course built on applications. Projects: S1, F1, C1, P1, B1, Ea1, A1, A4, H1, V1 and V4 below.
- **Graduate core, two semesters.** Initial-value problems and large linear systems, as in 18.086; simulation of engineering and physical systems through network formulation, sparse direct and iterative solvers, Newton methods, ODE and PDE discretization, fast methods, model reduction and molecular dynamics, as in 6.336J. The CSE doctoral programme at MIT organizes its core into ways of thinking: discretization and numerical methods for PDEs; optimization; inference, statistical computing and data-driven modelling; high-performance computing, software engineering and algorithms; mathematical foundations; and computational modelling in a discipline. Projects: S2, F2, F3, C2, P2, M1, B2, Ea2, A2, X1, O1, R1, H2, V2 and V3.
- **Graduate electives.** Numerical fluid mechanics (2.29), atomistic modelling of materials (3.320), atmospheric and oceanic modelling (12.950), numerical methods in chemical engineering (10.34), parallel computing (18.337J), performance engineering (6.172), computational biology (7.91J) and computational electromagnetics by the finite-difference time-domain method. Projects: those tagged E in each area.

## Structural and solid mechanics

Linear elasticity leads to symmetric positive definite systems from the stiffness method and the finite element method, and to generalized eigenproblems for vibration and buckling; plasticity and contact lead to nonlinear, path-dependent problems solved by load stepping and Newton iterations.

Graph pages: [Pin-jointed trusses](../../Physics/elasticity-and-structures/pin-jointed-trusses/README.md), [Stiffness method for beams and frames](../../Physics/elasticity-and-structures/stiffness-method-for-beams-and-frames/README.md), [Stiffness method for space frames](../../Physics/elasticity-and-structures/stiffness-method-for-space-frames/README.md), [Euler–Bernoulli beam under uniform load](../../Physics/elasticity-and-structures/euler-bernoulli-beam-under-uniform-load/README.md), [Column buckling](../../Physics/elasticity-and-structures/column-buckling/README.md), [Linear elastostatics](../../Physics/elasticity-and-structures/linear-elastostatics/README.md), [Elasticity boundary-value problems](../../Physics/elasticity-and-structures/elasticity-boundary-value-problems/README.md), [Vibration of thin plates](../../Physics/elasticity-and-structures/vibration-of-thin-plates/README.md), [Plasticity](../../Physics/elasticity-and-structures/plasticity/README.md), [Contact and tribology](../../Physics/elasticity-and-structures/contact-and-tribology/README.md), [Modal analysis of multi-degree-of-freedom systems](../../Physics/classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/README.md); for the error theory, [Céa's lemma](discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/README.md), [Aubin–Nitsche lemma](discretization-of-differential-equations/finite-element-methods/aubin-nitsche-lemma/README.md) and [Strang's lemma](discretization-of-differential-equations/finite-element-methods/strang-s-lemma/README.md).

**S1 (U). Plane frame by the direct stiffness method.**
- Model: linear elastic Euler–Bernoulli beam elements with small displacements, rigid joints and prescribed supports.
- Task: assemble the global stiffness matrix from element matrices, impose supports, solve the symmetric positive definite system by a Cholesky factorization and recover member end forces.
- Diagnostics: reactions balance the applied loads to round-off; the reduced stiffness matrix is symmetric and positive definite; a cantilever and a simply supported beam, loaded through consistent nodal loads, reproduce their closed-form deflections exactly at the nodes.
- Validity: slender members (span much larger than depth, so shear deformation is negligible), stresses below yield, and axial forces well below the Euler buckling load of each member.
- Outcomes: relative nodal error against closed forms at round-off level; the equilibrium residual; the largest member stress compared with yield and the largest axial force compared with its buckling load.

**S2 (G). Convergence of finite elements for plane elasticity.**
- Model: plane-stress linear elasticity of a plate with a hole or a notch under tension.
- Task: solve with linear and quadratic triangles on a sequence of refined meshes; verify the code first with a manufactured displacement field.
- Diagnostics: energy-norm and $L^2$ error rates on the manufactured solution match the orders predicted by Céa's lemma and the Aubin–Nitsche lemma; the observed order and the grid convergence index of the peak stress on the physical problem ([Grid convergence index](simulation-verification-and-validation/grid-convergence-index.md)).
- Validity: small strains, isotropic material below yield; the corner of a sharp notch is singular, so its stress does not converge and must be reported as a stress intensity rather than a peak value.
- Outcomes: observed orders within a stated tolerance of the theoretical ones; the stress concentration factor with its error band compared with the classical infinite-plate value.

**S3 (E). Vibration and buckling eigenproblems.**
- Model: the generalized eigenproblem $K\varphi = \omega^2 M\varphi$ of a plate or frame, and the linearized buckling problem $K\varphi = \lambda K_G\varphi$.
- Task: compute the lowest modes by a shift-and-invert Lanczos iteration ([Arnoldi and Lanczos iterations](../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/arnoldi-and-lanczos-iterations/README.md)).
- Diagnostics: residual norms of the eigenpairs, $M$-orthogonality of the modes, convergence of each frequency under refinement, comparison with analytic plate frequencies and Euler loads.
- Validity: small-amplitude linear vibration about an unstressed or prestressed state; the linear buckling load overestimates the collapse load of imperfection-sensitive structures such as axially compressed shells, while plates can carry loads beyond it in their stable post-buckling range.
- Outcomes: the first several frequencies with their observed order of convergence; for an imperfection-sensitive structure, the knockdown between the linear buckling load and the peak of a geometrically nonlinear load–deflection computation with a seeded imperfection.

## Fluids, transport and heat

Transport models are conservation laws: their discretizations are judged by conservation, by positivity and monotonicity, and by how they trade numerical diffusion against oscillation as the Péclet and Courant numbers vary.

Graph pages: [Heat equation](../partial-differential-equations/parabolic-equations/heat-equation/README.md), [Lumped thermal capacitance limit](../partial-differential-equations/lumped-thermal-capacitance-limit/README.md), [One-phase Stefan problem](../partial-differential-equations/one-phase-stefan-problem/README.md), [Thermal resistance of layers and films in series](../../Physics/thermodynamics-and-heat-transfer/thermal-resistance-of-layers-and-films-in-series/README.md), [Heat exchangers](../../Physics/thermodynamics-and-heat-transfer/heat-exchangers/README.md), [Enclosure radiation](../../Physics/thermodynamics-and-heat-transfer/enclosure-radiation/README.md), [Range-guarded empirical heat-transfer correlations](../../Physics/thermodynamics-and-heat-transfer/range-guarded-empirical-heat-transfer-correlatio/README.md), [Reynolds transport theorem](../../Physics/fluid-mechanics/reynolds-transport-theorem/README.md), [Laminar boundary layers](../../Physics/fluid-mechanics/laminar-boundary-layers/README.md), [Pipe-flow networks](../../Physics/fluid-mechanics/pipe-flow-networks/README.md), [Flow in porous media](../../Physics/fluid-mechanics/flow-in-porous-media/README.md), [Ensemble-averaged momentum](../../Physics/fluid-mechanics/ensemble-averaged-momentum-the-exact-mean-moment/README.md); for the numerics, [Finite-volume schemes for transport](discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/upwind-scheme/finite-volume-schemes-for-transport/README.md), [Maximum principle for linear schemes with nonnegative weights](discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/stability-of-finite-difference-schemes/linear-schemes-with-nonnegative-weights-summing-to-one.md), [Discrete maximum principle for the θ-scheme](discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/stability-of-finite-difference-schemes/discrete-maximum-principle-for-the-theta-scheme.md) and [Operator splitting](discretization-of-differential-equations/operator-splitting/README.md).

**F1 (U). Transient conduction in a slab and a fin.**
- Model: the one-dimensional heat equation with constant properties and convective boundary conditions.
- Task: compare an explicit scheme with the implicit backward Euler and Crank–Nicolson schemes, solving the tridiagonal systems directly.
- Diagnostics: the explicit run blows up above its time-step limit, which scales like $\Delta x^2/\alpha$; the energy stored equals the net boundary heat flow to discretization accuracy; observed orders in space and time against a series solution.
- Validity: conduction-dominated, constant properties, temperatures low enough that radiation is negligible; when the Biot number is small the slab reduces to the lumped model, which gives a second check.
- Outcomes: the measured stability limit compared with the theoretical one; observed orders; the energy-balance residual; the run time of each scheme at equal accuracy.

**F2 (G). Advection–diffusion across Péclet numbers.**
- Model: one- and two-dimensional advection–diffusion of a passive scalar.
- Task: finite-volume discretization with central, upwind and flux-limited fluxes and explicit or implicit–explicit time stepping.
- Diagnostics: exact discrete conservation; positivity and the discrete maximum principle for monotone schemes; observed order on a translating Gaussian; measured numerical diffusion compared with the leading truncation term.
- Validity: dilute scalar that does not affect the flow; cell Péclet and Courant numbers inside the stability and monotonicity limits of each scheme.
- Outcomes: error and order tables as functions of the cell Péclet number; a plot showing where the central scheme oscillates and the upwind scheme smears.

**F3 (G). Incompressible channel and cavity flow.**
- Model: the incompressible Navier–Stokes equations at low to moderate Reynolds number.
- Task: a projection method on a staggered grid, with a fast Poisson solver for the pressure (multigrid or FFT).
- Diagnostics: the discrete divergence at solver tolerance; second-order convergence of the plane Poiseuille velocity profile with centered viscous differences and reflected no-slip ghost velocities (reproduction to solver tolerance instead requires a wall closure that is exact for quadratics); grid convergence and the grid convergence index of the centreline velocity in the cavity, compared with published benchmark tables.
- Validity: steady laminar flow, below the Reynolds number at which the steady solution loses stability; two-dimensional geometry.
- Outcomes: observed order, grid convergence index and difference from the benchmark for each quantity reported.

**F4 (E). Pipe networks.**
- Model: steady flow in a network of pipes with a Darcy friction law and Kirchhoff-type node and loop conditions.
- Task: Newton iteration on nodal heads, or on loop flows, with a sparse Jacobian.
- Diagnostics: mass conservation at every node, head balance around every loop, quadratic convergence of Newton near the solution.
- Validity: fully developed flow, friction correlation used only inside its Reynolds-number and roughness range, minor losses either modelled or shown negligible.
- Outcomes: flows and heads with residuals; a sensitivity of the delivered flow to pipe roughness.

## Circuits and electromagnetics

Circuit simulation formulates Kirchhoff's laws as a sparse, generally stiff, differential-algebraic system; field simulation discretizes Maxwell's equations on staggered grids or with finite and boundary elements.

Graph pages: [Kirchhoff's matrix-tree theorem](../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/README.md), [Graph Laplacians and Cheeger's inequality](../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/README.md), [Signals and linear systems](../control-theory/transfer-functions-and-feedback/signals-and-linear-systems/README.md), [Backward differentiation formulas](discretization-of-differential-equations/linear-multistep-methods/absolute-stability-and-a-stability/backward-differentiation-formulas.md), [Electrostatics](../../Physics/fields-electromagnetism/electrostatics/README.md), [Magnetostatics and induction](../../Physics/fields-electromagnetism/magnetostatics-and-induction/README.md), [Electrodynamics](../../Physics/fields-electromagnetism/electrodynamics/README.md), [Electromagnetic waves in matter](../../Physics/fields-electromagnetism/electromagnetic-waves-in-matter/README.md), [Rectangular waveguides](../../Physics/waves-and-acoustics/rectangular-waveguides/README.md).

**C1 (U). Nodal analysis and transients of linear circuits.**
- Model: lumped resistors, capacitors, inductors and sources; Kirchhoff's current and voltage laws.
- Task: assemble the nodal conductance matrix (a weighted graph Laplacian) by stamping element contributions, solve DC problems by LU, and integrate RC and RLC transients by backward Euler and the trapezoidal rule.
- Diagnostics: current-law residual at every node; the conductance matrix is symmetric and singular until a reference node is grounded; transients against closed-form step responses; the trapezoidal rule rings on stiff circuits where backward Euler does not.
- Validity: lumped elements, valid while the circuit is small compared with the wavelengths of its signals.
- Outcomes: observed orders of the two integrators; the step size each needs for a given accuracy on a stiff circuit.

**C2 (G). Nonlinear operating points and stiff transients.**
- Model: circuits with diodes or transistor models, giving a nonlinear differential-algebraic system.
- Task: DC operating point by damped Newton with source stepping or continuation; transient by a variable-step BDF method.
- Diagnostics: residual and step norms showing quadratic convergence; failure cases of undamped Newton reproduced and repaired; local error estimates of the integrator compared with a reference run.
- Validity: device models inside their calibrated voltage and temperature ranges.
- Outcomes: iteration counts with and without damping and continuation; accuracy against run time.

**C3 (E). Finite-difference time-domain wave propagation.**
- Model: one- and two-dimensional Maxwell equations in linear, isotropic, nondispersive dielectrics.
- Task: the Yee leapfrog scheme with a total-field/scattered-field source and absorbing grid termination.
- Diagnostics: stability as a function of the Courant number; numerical dispersion measured against the discrete dispersion relation; in one dimension, propagation without dispersion at the Courant limit; the transmission coefficient of a dielectric interface against the analytic value, measured with a running discrete Fourier transform.
- Validity: wavelengths resolved by enough cells per wavelength for the target phase error; linear media.
- Outcomes: phase error per wavelength against resolution; transmission-coefficient error; reflection from the grid termination.

**C4 (E). Capacitance by fast elliptic solvers.**
- Model: Laplace's equation for the potential around a set of conductors.
- Task: compare a finite-difference solution accelerated by multigrid with a boundary-element solution.
- Diagnostics: convergence of the capacitance under refinement; symmetry of the capacitance matrix; multigrid convergence factor independent of the grid size.
- Validity: electrostatics with linear dielectrics.
- Outcomes: capacitance with error band; work per digit of accuracy for each method.

## Chemical and process engineering, and molecular simulation

Process models give large sparse algebraic systems (flowsheets) and stiff ODEs (reactors); molecular models sample high-dimensional configuration spaces by dynamics or by Markov chain Monte Carlo.

Graph pages: [Process material balances](../../Chemistry/amounts-and-stoichiometry/process-material-balances/README.md), [Equilibrium-stage separations](../../Chemistry/chemical-thermodynamics/equilibrium-stage-separations/README.md), [Equations of state of gases](../../Chemistry/chemical-thermodynamics/equations-of-state-of-gases/README.md), [Rate laws](../../Chemistry/chemical-kinetics/rate-laws/README.md), [Arrhenius law](../../Chemistry/chemical-kinetics/arrhenius-law/README.md), [Continuous stirred-tank reactor](../../Chemistry/chemical-kinetics/continuous-stirred-tank-reactor/README.md), [Exothermic stirred-tank reactor](../../Chemistry/chemical-kinetics/exothermic-stirred-tank-reactor/README.md), [Plug-flow reactors](../../Chemistry/chemical-kinetics/plug-flow-reactor/README.md), [Residence-time distributions](../../Chemistry/chemical-kinetics/residence-time-distributions/README.md), [Catalyst pellet diffusion and reaction](../../Chemistry/chemical-kinetics/catalyst-pellet-diffusion-and-reaction/README.md), [Particle population balances](../../Chemistry/chemical-kinetics/particle-population-balances/README.md), [Kurtz's law of large numbers for reaction networks](../../Chemistry/chemical-kinetics/kurtz-s-law-of-large-numbers-for-reaction-networ/README.md), [Gillespie's direct method](../../Biology/systems-biology/stochastic-biochemical-dynamics/gillespie-direct-method.md), [Interatomic pair potentials](../../Physics/classical-mechanics/particles-and-oscillations/interatomic-pair-potentials/README.md), [Cut-off restriction of the minimum image convention](../../Physics/classical-mechanics/particles-and-oscillations/interatomic-pair-potentials/cut-off-restriction-of-the-minimum-image-convention.md), [Canonical ensemble of a finite system](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/README.md), [Ising model on a finite graph](../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/README.md), [Markov chain Monte Carlo](../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/README.md), [Langevin Monte Carlo](../../ComputerScience/machine-learning/bayesian-inference-and-sampling/langevin-monte-carlo/README.md).

**P1 (U). Steady flowsheet balances.**
- Model: steady component and energy balances over mixers, reactors with given conversion, and equilibrium flash units.
- Task: a degrees-of-freedom analysis, then the solution of the resulting linear system or of the nonlinear system by Newton's method.
- Diagnostics: element balances close to solver tolerance; the degrees-of-freedom count is zero before solving; results invariant under the choice of tear streams in a sequential solution.
- Validity: steady state, ideal mixing, equilibrium stages, property models inside their range.
- Outcomes: stream table with closure residuals; sensitivity of product purity to a design variable.

**P2 (G). Multiplicity and stiffness of an exothermic reactor.**
- Model: mass and energy balances of a cooled stirred-tank reactor with first-order Arrhenius kinetics.
- Task: trace the steady states against residence time by pseudo-arclength continuation, classify their stability from the Jacobian eigenvalues, and integrate start-up transients with an implicit stiff solver.
- Diagnostics: the number of steady states agrees with the heat-generation and heat-removal curves; turning points and Hopf points located where an eigenvalue crosses zero or the imaginary axis; an explicit integrator needs far smaller steps than the implicit one on the same transient.
- Validity: perfect mixing, constant physical properties, single reaction.
- Outcomes: the bifurcation diagram with located turning points; the ratio of step counts explicit to implicit.

**P3 (E). Catalyst pellet effectiveness.**
- Model: steady reaction–diffusion in a slab or spherical pellet.
- Task: solve the two-point boundary-value problem by collocation or finite differences, with Newton iterations for nonlinear kinetics.
- Diagnostics: for first-order kinetics, the effectiveness factor against its closed form as a function of the Thiele modulus; observed order of the discretization.
- Validity: isothermal pellet, Fickian diffusion with an effective diffusivity, no external mass-transfer resistance unless modelled.
- Outcomes: effectiveness-factor curve with errors; the Thiele modulus beyond which the pellet is diffusion limited.

**P4 (E). Stochastic and deterministic reaction kinetics.**
- Model: a well-mixed reaction network as a continuous-time Markov chain and as its mass-action ODE limit ([Linear noise approximation](../../Biology/systems-biology/stochastic-biochemical-dynamics/linear-noise-approximation/README.md)).
- Task: simulate by Gillespie's direct method and compare with the ODE solution and the linear noise approximation as the system volume grows.
- Diagnostics: for an immigration–death network (zero-order production, first-order degradation), the stationary mean and variance against its Poisson stationary law; the scaled trajectories approach the ODE solution, as the law of large numbers predicts, and the relative fluctuation decreases like the inverse square root of the volume, as the central limit theorem behind the linear noise approximation predicts.
- Validity: well-mixed, dilute system; the ODE limit is accurate only at large copy numbers.
- Outcomes: moment errors with Monte Carlo error bars; the copy number below which the ODE model fails.

**M1 (G). Molecular dynamics of a Lennard-Jones fluid.**
- Model: classical particles with a truncated and shifted Lennard-Jones pair potential in a periodic cubic box.
- Task: integrate Newton's equations with a time-reversible, symplectic integrator and cell or neighbour lists; equilibrate, then sample.
- Diagnostics: energy-error and drift measurements under time-step refinement, including the effect of the cut-off treatment: an energy-only shift can leave a force jump, so the integrator's smooth-force energy-error order must not be assumed at cut-off crossings; the cut-off obeys the minimum image restriction; the radial distribution function tends to one at large distance; temperature and pressure estimates carry error bars from block averaging.
- Validity: classical dynamics (thermal de Broglie wavelength small compared with interparticle spacing), pair-additive forces, system size large enough that finite-size effects are below the statistical error.
- Outcomes: energy-error scaling exponent; the self-diffusion coefficient from the mean-squared displacement with error bars; dependence of the results on box size.

**M2 (E). Metropolis Monte Carlo of the Ising model.**
- Model: the two-dimensional Ising model on periodic square lattices.
- Task: single-spin Metropolis updates, and a cluster algorithm for comparison near the critical point.
- Diagnostics: integrated autocorrelation times; error bars from blocking; agreement with exact small-lattice enumeration; the critical temperature estimated by finite-size scaling compared with [Onsager's solution](../../StatisticalMechanics/exact-solutions/onsager-s-solution-of-the-two-dimensional-ising/README.md).
- Validity: equilibrium sampling only after burn-in; finite-size effects decrease with lattice size.
- Outcomes: critical-temperature estimate with error; critical slowing down measured as the growth of the autocorrelation time with lattice size for each algorithm.

## Materials

Materials computation spans atomistic energy models (pair potentials, density functional theory), statistical sampling of structures and phases, and continuum models of solidification, plasticity and microstructure.

Graph pages: [Vibrations of a monatomic chain](../../Physics/elasticity-and-structures/vibrations-of-a-monatomic-chain/README.md), [Interatomic pair potentials](../../Physics/classical-mechanics/particles-and-oscillations/interatomic-pair-potentials/README.md), [Crystallization for the Lennard-Jones potential in the plane](../../Geometry/discrete-geometry/lattice-energies-and-crystallisation/crystallization-for-the-lennard-jones-potential/README.md), [Variational method, perturbation theory and Hückel theory](../../Chemistry/quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/README.md), [X-ray diffraction](../../Chemistry/analytical-chemistry/x-ray-diffraction/README.md), [Percolation](../../Probability/percolation/README.md), [Viscoelasticity](../../Physics/elasticity-and-structures/viscoelasticity/README.md), [Plasticity](../../Physics/elasticity-and-structures/plasticity/README.md), [One-phase Stefan problem](../partial-differential-equations/one-phase-stefan-problem/README.md), [Existence of minimizers for quasiconvex elastic energies](../convex-analysis-and-variations/calculus-of-variations/existence-of-minimizers-for-quasiconvex-elastic-energies.md).

**Mat1 (E). Lattice dynamics and elastic constants from a pair potential.**
- Model: a harmonic crystal built from a pair potential, starting with the monatomic chain.
- Task: compute the dynamical matrix and phonon dispersion, and elastic constants by finite differences of the energy under strain.
- Diagnostics: acoustic branches vanish at zero wavevector; the long-wavelength sound speed matches the elastic constant; finite-difference strain steps chosen in the window between truncation and round-off error.
- Validity: harmonic approximation at temperatures well below melting; pair potentials miss many-body effects in metals and covalent solids.
- Outcomes: dispersion curves and elastic constants with their finite-difference error estimates.

**Mat2 (E). Total-energy calculations by density functional theory.**
- Model: Kohn–Sham density functional theory with a plane-wave basis and pseudopotentials.
- Task: converge the energy with respect to plane-wave cut-off and Brillouin-zone sampling, then fit energy against volume to obtain a lattice constant and bulk modulus.
- Diagnostics: convergence of energy differences, not total energies, to a stated tolerance; the self-consistency residual; results insensitive to smearing parameters.
- Validity: the accuracy of the chosen exchange–correlation approximation, which typically limits agreement with experiment more than discretization does; ground-state, zero-temperature properties.
- Outcomes: lattice constant and bulk modulus with numerical error bars, compared with experiment and attributing the difference to the approximation.

**Mat3 (E). Percolation thresholds by Monte Carlo.**
- Model: site or bond percolation on square and cubic lattices.
- Task: estimate spanning probabilities by Monte Carlo with a union–find cluster algorithm, and the threshold by finite-size scaling.
- Diagnostics: error bars from independent samples; crossing of spanning-probability curves for different lattice sizes; comparison with the exact bond threshold on the square lattice.
- Validity: finite-size corrections shrink with lattice size; random number quality matters at large sample counts.
- Outcomes: threshold estimates with error; the scaling of run time with lattice size.

**Mat4 (E). Solidification with a moving boundary.**
- Model: the one-phase Stefan problem for melting or freezing of a slab.
- Task: front tracking on a moving grid compared with an enthalpy method on a fixed grid.
- Diagnostics: front position against the similarity solution; energy conservation; observed order of each method.
- Validity: pure substance, sharp interface, constant properties, no convection in the melt.
- Outcomes: front-position error against time and resolution for both methods.

## Biological and medical systems

Biological models are often small ODE systems with poorly known parameters, so parameter estimation, identifiability and uncertainty dominate; excitable media and pattern formation add stiff reaction–diffusion PDEs.

Graph pages: [SIR, SEIR and SIS models](../../Biology/epidemiology/sir-seir-and-sis-models/README.md), [Reproduction numbers](../../Biology/epidemiology/reproduction-numbers/README.md), [Stochastic epidemic models](../../Biology/epidemiology/stochastic-epidemic-models/README.md), [Epidemics on networks](../../Biology/epidemiology/epidemics-on-networks/README.md), [Hodgkin–Huxley model](../../Biology/mathematical-neuroscience/hodgkin-huxley-model/README.md), [FitzHugh–Nagumo model](../../Biology/mathematical-neuroscience/fitzhugh-nagumo-model/README.md), [Time-dependent passive cable equation](../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/README.md), [Threshold for pulse initiation in excitable media](../../Biology/pattern-formation/threshold-for-pulse-initiation-in-excitable-media.md), [Turing patterns and diffusion-driven instability](../../Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/README.md), [Fisher–KPP travelling waves](../../Biology/pattern-formation/fisher-kpp-travelling-waves/README.md), [One-compartment linear pharmacokinetics](../../Biology/pharmacokinetics/one-compartment-linear-pharmacokinetics/README.md), [Two-compartment pharmacokinetics](../../Biology/pharmacokinetics/two-compartment-pharmacokinetics/README.md), [Saturable Michaelis–Menten elimination](../../Biology/pharmacokinetics/saturable-michaelis-menten-elimination/README.md), [Pharmacokinetic observation models](../../Biology/pharmacokinetics/pharmacokinetic-observation-models/README.md), [Drug release kinetics](../../Biology/biochemistry/biomaterials-and-transport/drug-release-kinetics/README.md), [Two-compartment pump–leak model](../../Biology/systems-biology/two-compartment-pump-leak-model/README.md), [Parameter estimation for dynamic models](../../Biology/systems-biology/parameter-estimation-for-dynamic-models/README.md), [Identifiability and inference](../../Biology/systems-biology/identifiability-and-inference/README.md).

**B1 (U). Fitting a transmission model to incidence data.**
- Model: an SEIR model with a time-varying transmission rate and an observation model for reported cases.
- Task: solve the ODEs, fit the parameters by maximum likelihood or least squares, and compute profile likelihoods.
- Diagnostics: the fit recovers known parameters from synthetic data; residuals show no systematic pattern; flat profiles reveal parameters the data cannot identify.
- Validity: homogeneous mixing in a large population; reporting assumptions stated; no behavioural feedback unless modelled.
- Outcomes: reproduction-number estimates with confidence intervals; a comparison of deterministic and stochastic model predictions of the final size in small populations.

**B2 (G). Action potentials and conduction.**
- Model: the Hodgkin–Huxley membrane equations, space clamped and on a cable, and the FitzHugh–Nagumo reduction.
- Task: stiff integration of the membrane equations; method-of-lines discretization of the cable with implicit–explicit or operator-splitting time stepping.
- Diagnostics: threshold behaviour and refractoriness; conduction velocity converges under spatial and temporal refinement at the expected order; a splitting-error study for the split scheme.
- Validity: rate constants at the temperature they were fitted for; the cable model assumes a uniform, passive axial resistance.
- Outcomes: conduction velocity with its grid convergence index; the time step at which each scheme loses the pulse.

**B3 (E). Population pharmacokinetics and dosing.**
- Model: one- and two-compartment models with first-order absorption, linear or saturable elimination, and lognormal between-subject variability.
- Task: simulate repeated dosing; propagate parameter variability by Monte Carlo to the distribution of peak concentration and exposure.
- Diagnostics: the linear model reproduces the closed-form superposition of doses; the Monte Carlo error falls like the inverse square root of the sample size; saturable elimination breaks dose proportionality.
- Validity: linear kinetics only below the concentration at which elimination saturates; well-mixed compartments.
- Outcomes: exposure percentiles with sampling error; the dose at which the linear model's prediction error exceeds a stated tolerance.

**B4 (E). Turing patterns.**
- Model: a two-species reaction–diffusion system with diffusion-driven instability.
- Task: pseudo-spectral or finite-difference simulation on a periodic domain with implicit diffusion.
- Diagnostics: near onset, the dominant wavelength of the emerging pattern is close to the fastest-growing mode of the linear stability analysis; results converge with resolution and domain size.
- Validity: deterministic continuum limit; the pattern depends on the domain and boundary conditions.
- Outcomes: predicted and observed wavelengths; growth rates of small perturbations against the dispersion relation.

## Earth, climate and geophysics

Geophysical models are dominated by conservation on rotating, stratified, often spherical domains; they combine forward simulation with inversion and data assimilation.

Graph pages: [Planetary energy balance](../../EarthScience/atmosphere-and-climate/planetary-energy-balance/README.md), [One-layer grey atmosphere](../../EarthScience/atmosphere-and-climate/one-layer-grey-atmosphere/README.md), [Two-box climate response](../../EarthScience/atmosphere-and-climate/two-box-climate-response/README.md), [Stability of nonlinear climate feedback](../../EarthScience/atmosphere-and-climate/stability-of-nonlinear-climate-feedback/README.md), [Linear shallow-water waves](../../EarthScience/geophysical-fluid-dynamics/linear-shallow-water-waves/README.md), [Nonlinear shallow-water equations](../../EarthScience/geophysical-fluid-dynamics/nonlinear-shallow-water-equations/README.md), [Shallow-water potential vorticity](../../EarthScience/geophysical-fluid-dynamics/shallow-water-potential-vorticity/README.md), [Rossby waves](../../EarthScience/geophysical-fluid-dynamics/rossby-waves/README.md), [Quasigeostrophic energy and enstrophy](../../EarthScience/geophysical-fluid-dynamics/quasigeostrophic-energy-and-enstrophy/README.md), [Stommel's thermohaline box model](../../EarthScience/geophysical-fluid-dynamics/stommel-s-thermohaline-box-model/README.md), [Area weights of spherical grid cells](../../EarthScience/geophysical-data-and-inversion/area-weights-of-spherical-grid-cells/README.md), [Darcy flux and tracer transport in groundwater](../../EarthScience/hydrology-and-surface-processes/part-02/darcy-flux-and-tracer-transport-in-groundwater/README.md), [Solute transport with linear sorption](../../EarthScience/hydrology-and-surface-processes/part-02/solute-transport-with-linear-sorption/README.md), [Seismic travel times and Snell's law](../../EarthScience/solid-earth-geophysics/seismic-travel-times-and-snell-s-law/README.md), [Null space in travel-time tomography](../../EarthScience/geophysical-data-and-inversion/null-space-in-travel-time-tomography/README.md), [Tikhonov regularization](../convex-analysis-and-variations/projections-regularization-and-variational-inequalities/tikhonov-regularization/README.md), [Ordinary kriging is unbiased](../../EarthScience/geophysical-data-and-inversion/ordinary-kriging-unbiased.md), [Data assimilation](../../Probability/statistical-estimation/data-assimilation/README.md).

**Ea1 (U). Energy-balance climate models.**
- Model: zero-dimensional and two-box energy balances with linear feedback, then a temperature-dependent albedo.
- Task: integrate the response to step and ramp forcing; locate equilibria and their stability; with the nonlinear albedo, trace hysteresis.
- Diagnostics: equilibria and time constants against closed forms; energy budget closure; global means computed with correct area weights on a latitude grid.
- Validity: global or zonal means only; linear feedback for small perturbations; no ocean dynamics beyond the boxes.
- Outcomes: equilibrium climate sensitivity and the fast and slow time scales; the forcing range of the hysteresis loop.

**Ea2 (G). Shallow water on a rotating plane.**
- Model: the rotating shallow-water equations on an $f$- or $\beta$-plane.
- Task: a staggered-grid finite-difference or finite-volume scheme with leapfrog or Runge–Kutta time stepping; geostrophic adjustment and Rossby-wave experiments.
- Diagnostics: conservation of mass, energy and potential vorticity to the accuracy the scheme promises; the numerical dispersion relation of gravity and Rossby waves against the continuous one for each grid staggering; adjustment to the geostrophic state predicted by potential-vorticity conservation.
- Validity: hydrostatic, single layer, horizontal scales much larger than the depth.
- Outcomes: dispersion-error curves for the staggerings compared; conservation drift per simulated day.

**Ea3 (E). Groundwater contamination.**
- Model: steady Darcy flow and advection–dispersion of a sorbing solute in a heterogeneous aquifer.
- Task: solve the flow problem by finite volumes, then the transport problem with an upwind or limited scheme; propagate uncertain conductivity by Monte Carlo.
- Diagnostics: mass balance of water and solute; the retarded breakthrough curve against the one-dimensional analytic solution; grid Péclet and Courant numbers inside the scheme's limits.
- Validity: saturated flow, linear equilibrium sorption, Fickian dispersion at the scale of the grid.
- Outcomes: arrival-time percentiles at a well with sampling error; the effect of conductivity variance on spreading.

**Ea4 (E). Travel-time tomography.**
- Model: straight-ray or bent-ray travel times through a slowness field.
- Task: assemble the sparse linear system, solve it by regularized least squares, and choose the regularization parameter by a stated criterion.
- Diagnostics: checkerboard resolution tests; the null space of the ray matrix and the features it hides; residuals at the noise level.
- Validity: high-frequency ray approximation; small perturbations about a reference model for the linearization.
- Outcomes: resolution maps; recovered anomaly amplitudes against a synthetic truth as functions of noise and regularization.

## Astrophysical, nuclear and quantum examples

These problems teach long-time integration with conservation, boundary-value problems, shock capturing, eigenvalue computation and the exponential cost of quantum state spaces.

Graph pages: [Gravitation and orbits](../../Physics/classical-mechanics/gravitation-and-orbits/README.md), [Two-body orbits, vis-viva and impulses](../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/README.md), [Restricted three-body problem](../../Physics/classical-mechanics/gravitation-and-orbits/restricted-three-body-problem-and-thrust-only-re/README.md), [Hyperbolic motions in the N-body problem](../ordinary-differential-equations/hyperbolic-motions-in-the-n-body-problem/README.md), [Lane–Emden equation](../../Physics/astrophysics/stellar-structure/lane-emden-equation.md), [Exact solutions of the Lane–Emden equation](../../Physics/astrophysics/stellar-structure/lane-emden-exact-solutions.md), [Polytrope mass–radius relation](../../Physics/astrophysics/stellar-structure/polytrope-mass-radius-relation.md), [Riemann problem for hyperbolic systems](../partial-differential-equations/riemann-problem-for-hyperbolic-systems/README.md), [Scalar shocks](../../Physics/fluid-mechanics/scalar-shocks-jump-relations-for-one-dimensional/README.md), [One-group criticality of a bare slab reactor](../../Physics/nuclear-reactor-physics/one-group-criticality-of-a-bare-slab-reactor.md), [Particle in a box and one-dimensional models](../../Physics/quantum-mechanics/particle-in-a-box-and-one-dimensional-models/README.md), [Harmonic oscillator eigenstates](../../Physics/quantum-mechanics/harmonic-oscillator-eigenstates/README.md), [Quantum circuits as unitary channels](../../QuantumInformation/quantum-operations/quantum-circuits-as-unitary-channels/README.md), [Tensor network states](../../QuantumInformation/quantum-states-distances-and-entropy/tensor-network-states/README.md).

**A1 (U). Orbits and few-body dynamics.**
- Model: Newtonian point masses; circular primary orbits in the restricted three-body example.
- Task: compare fixed-step fourth-order Runge–Kutta, adaptive Runge–Kutta and fixed-step Störmer–Verlet (a symplectic, time-symmetric method) on the two-body problem; extend the Runge–Kutta experiments to the circular restricted three-body problem.
- Diagnostics: for the Kepler problem, energy and angular-momentum errors over many orbits and the period against Kepler's third law; compare long-time energy behavior after a step-refinement study that resolves closest approach, rather than assuming every time-symmetric method has bounded error. Naive state-dependent step adaptation of Störmer–Verlet can introduce energy drift. For the circular restricted three-body problem, monitor the [Jacobi integral](../../Physics/classical-mechanics/gravitation-and-orbits/restricted-three-body-problem-and-thrust-only-re/jacobi-constant-eq-of-rotating-equations.md), not conservation of the test particle's inertial energy or angular momentum separately.
- Validity: point masses, no relativistic corrections, no close encounters below the softening or regularization scale.
- Outcomes: drift of the appropriate invariant per reference period for each method at equal cost.

**A2 (G). Polytropic stellar structure.**
- Model: the Lane–Emden equation for polytropic index $n$.
- Task: solve the singular initial-value problem from a series start at the centre and locate the first zero when one exists; compare finite-radius cases with a boundary-value solver, and use $n=5$ as a no-finite-zero control.
- Diagnostics: the exact solutions for $n = 0, 1, 5$; convergence of finite first-zero locations under refinement; for $n=5$, positivity at every finite radius and convergence of the enclosed mass to its finite limit as the outer radius increases, rather than a spurious surface.
- Validity: polytropic equation of state, hydrostatic equilibrium, spherical symmetry, no rotation.
- Outcomes: finite first zeros and mass coefficients where applicable, with error estimates; for $n=5$, the large-radius mass limit.

**A3 (E). Shock tubes and the Euler equations.**
- Model: the one-dimensional Euler equations of an ideal gas.
- Task: a Godunov-type finite-volume scheme with an exact or approximate Riemann solver, then a second-order reconstruction with limiters.
- Diagnostics: the exact Riemann solution of a standard shock tube; discrete conservation of mass, momentum and energy; the $L^1$ order, which near discontinuities is at most one whatever the formal order of the scheme.
- Validity: inviscid flow with an ideal-gas law; shocks are captured over a few cells, not resolved.
- Outcomes: $L^1$ error tables by region (smooth, rarefaction, contact, shock).

**A4 (U/G). Schrödinger eigenproblems.**
- Model: the one-dimensional time-independent Schrödinger equation for the infinite well, the harmonic oscillator and a double well.
- Task: second-order finite differences giving a symmetric tridiagonal eigenproblem; time evolution by the Crank–Nicolson scheme.
- Diagnostics: eigenvalues against exact values with an observed order of two; orthonormality of the computed states; the Crank–Nicolson scheme preserves the norm.
- Validity: nonrelativistic single particle; the computational box is large enough that the bound states do not feel its walls.
- Outcomes: eigenvalue error tables; tunnelling splitting of the double well against resolution.

**A5 (E). Criticality by power iteration.**
- Model: one-group neutron diffusion in a bare slab.
- Task: discretize and compute the effective multiplication factor by power iteration on the fission source.
- Diagnostics: the critical half-thickness against the analytic buckling condition; the convergence rate of the power iteration against the dominance ratio of the discrete eigenvalues.
- Validity: diffusion theory away from boundaries and strong absorbers; one energy group.
- Outcomes: $k_{\mathrm{eff}}$ with its grid convergence index; iteration counts against the dominance ratio.

**Q1 (E). State-vector simulation of quantum circuits.**
- Model: pure states of $n$ qubits under unitary gates.
- Task: apply gates to a state vector of length $2^n$; compare with a tensor-network simulation for low-entanglement circuits.
- Diagnostics: norm preservation; known outputs of the quantum Fourier transform and of entangling circuits; memory and time doubling with each added qubit.
- Validity: noiseless gates; tensor networks are efficient only while entanglement stays low.
- Outcomes: the largest $n$ simulable within a memory budget; agreement of the two simulators.

## Multiphysics and multiscale coupling

Coupled problems add questions that single-physics problems do not raise: whether to solve the coupled system at once (monolithic) or alternate between solvers (partitioned), how the splitting error and the stability of the coupling depend on the time step and on the strength of the interaction, and how to keep conserved quantities consistent across interfaces and scales.

Graph pages: [Operator splitting](discretization-of-differential-equations/operator-splitting/README.md), [Coupled heat and moisture transport](../../Physics/thermodynamics-and-heat-transfer/coupled-heat-and-moisture-transport/README.md), [Thermal runaway and combustion acoustics](../../Chemistry/chemical-kinetics/thermal-runaway-and-combustion-acoustics/README.md), [Reaction–diffusion systems and flame fronts](../../Chemistry/chemical-kinetics/reaction-diffusion-and-flame-fronts/README.md), [Terzaghi consolidation](../../EarthScience/hydrology-and-surface-processes/part-02/terzaghi-consolidation/README.md), [Discretized Biot consolidation](../../EarthScience/hydrology-and-surface-processes/part-02/discretized-biot-consolidation/README.md), [Unsteady aerodynamics and flutter](../../Physics/elasticity-and-structures/unsteady-aerodynamics-and-flutter/README.md), [Energy of coupled structural–acoustic systems](../../Physics/waves-and-acoustics/energy-of-coupled-structural-acoustic-systems/README.md), [Effective hydraulic conductivity of layered media](../../EarthScience/hydrology-and-surface-processes/part-02/effective-hydraulic-conductivity-of-layered-medi/README.md), [Kurtz's law of large numbers for reaction networks](../../Chemistry/chemical-kinetics/kurtz-s-law-of-large-numbers-for-reaction-networ/README.md), [Linear noise approximation](../../Biology/systems-biology/stochastic-biochemical-dynamics/linear-noise-approximation/README.md).

**X1 (G). Poroelastic consolidation.**
- Model: Biot's coupled equations for solid displacement and pore pressure, reducing to Terzaghi's equation in one dimension.
- Task: a mixed finite-element or finite-volume discretization solved monolithically and by a fixed-stress or drained splitting iteration.
- Diagnostics: settlement and pore pressure against the Terzaghi solution; spurious pressure oscillations at early times for unstable element pairs; convergence rates of the splitting iterations against coupling strength.
- Validity: linear poroelasticity, small strains, saturated soil with constant permeability.
- Outcomes: error against the analytic solution; iteration counts of each splitting as the coupling grows.

**X2 (E). Thermochemical coupling and runaway.**
- Model: a reacting slab or stirred tank with Arrhenius heat release and heat loss.
- Task: compare monolithic Newton with Strang-split reaction and diffusion steps.
- Diagnostics: the splitting error is second order in the step for Strang splitting and first order for Lie splitting; the ignition threshold is independent of the time step once converged.
- Validity: single-step kinetics, constant properties; the splitting step must resolve the ignition time scale.
- Outcomes: splitting-error orders; ignition delay with its convergence study.

**X3 (E). Flutter of a typical section.**
- Model: a two-degree-of-freedom airfoil section coupled to quasi-steady or unsteady aerodynamic loads.
- Task: compute the eigenvalues of the coupled system against airspeed and locate the flutter speed; confirm by time integration.
- Diagnostics: the flutter speed where an eigenvalue crosses the imaginary axis, confirmed by growth or decay of time-domain responses on either side; sensitivity to the aerodynamic model.
- Validity: linear structure and attached-flow aerodynamics, small amplitudes.
- Outcomes: flutter speed and frequency for each aerodynamic model; the margin between them.

**X4 (E). Bridging scales.**
- Model: two contrasting reductions: the deterministic limit of stochastic reaction kinetics, and the effective conductivity of a layered or random medium.
- Task: for kinetics, compare Gillespie simulations with the ODE limit and the linear noise approximation as the volume grows; for conductivity, compare fine-scale solutions with the upscaled model.
- Diagnostics: scaled concentrations approach the ODE limit (law of large numbers) and fluctuations shrink like the inverse square root of the volume (the central limit scaling of the linear noise approximation); for layered media, flow across the layers follows the harmonic mean and flow along them the arithmetic mean; the upscaled solution converges to the fine one as the scale ratio grows.
- Validity: scale separation; the effective models fail when the fine scale is comparable with the domain or when copy numbers are small.
- Outcomes: the scale ratio, or copy number, at which each reduced model meets a stated error tolerance.

## Design optimization and reduced-order models

Optimization and model reduction reuse a simulation many times, so they reward a cheap gradient and a cheap surrogate. The adjoint method gives the gradient of one objective with respect to any number of design variables for the cost of one extra linear solve; projection onto a few dominant modes turns a large model into a small one whose error must then be estimated rather than assumed.

Graph pages: [Optimality system for linear-quadratic elliptic optimal control](../partial-differential-equations/optimality-system-for-linear-quadratic-elliptic-optimal-control.md), [Line search methods](nonlinear-equations-and-optimisation-methods/line-search-methods/README.md), [Quasi-Newton methods](nonlinear-equations-and-optimisation-methods/quasi-newton-methods/README.md), [Trust-region methods](nonlinear-equations-and-optimisation-methods/trust-region-methods/README.md), [Singular value decomposition](../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/README.md), [Principal component analysis](../../Probability/linear-models-multivariate/principal-component-analysis/README.md), [Randomized range finder](../../LinearAlgebra/matrix-decompositions/randomized-range-finder/README.md), [Arnoldi and Lanczos iterations](../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/arnoldi-and-lanczos-iterations/README.md), [Realization theory](../control-theory/realization-theory/README.md).

**O1 (G). Adjoint-based design of a conducting fin or a stiff structure.**
- Model: steady heat conduction, or linear elasticity, on a fixed domain, with a design field (thickness or material density) in the coefficients and an objective such as mean temperature or compliance under a resource constraint.
- Task: discretize by finite elements; compute the gradient of the objective with respect to every design variable from one adjoint solve; optimize with a bound-constrained quasi-Newton or trust-region method.
- Diagnostics: a Taylor test, in which the remainder of the first-order expansion along random directions falls quadratically with the step until round-off takes over; adjoint gradient components against finite differences; the first-order optimality residual at the end; a monotone objective history under the line search.
- Validity: the validity of the state model itself; designs with checkerboard or mesh-dependent features need a filter or regularization, without which the optimum changes with the mesh.
- Outcomes: the Taylor-test plot; the cost of the adjoint gradient against finite differences (one extra solve against one per design variable); the optimized objective at two mesh resolutions.

**R1 (G). Projection-based model reduction.**
- Model: a linear system from a discretized heat equation with a parameter (conductivity or a Biot number), or a large RC network driven at its ports.
- Task: collect snapshots over training parameters, extract a basis by the SVD (proper orthogonal decomposition) and build a Galerkin reduced model; for the network, compare with a moment-matching reduction built by the Arnoldi process.
- Diagnostics: the decay of the singular values; the sum of squared snapshot-projection errors matches the sum of discarded squared singular values, while the reduced model's own solutions at the training parameters are compared separately with full solves; on test parameters, a residual-based error indicator computed from the reduced solution tracks the true error from full solves; the reduced model is stable.
- Validity: parameters inside the training range; linear or weakly nonlinear models, since nonlinear terms need further approximation (hyper-reduction) before the reduced model saves time.
- Outcomes: error against reduced dimension on test parameters; speedup per online solve; correlation between the error indicator and the true error.

## High-performance computing and parallel performance

Graph pages: [Parallel performance models](../../ComputerScience/parallel-algorithms/parallel-performance-models/README.md), with [Parallel performance practice](../../ComputerScience/parallel-algorithms/parallel-performance-models/parallel-performance-practice.md), [Speedup and parallel efficiency](../../ComputerScience/parallel-algorithms/parallel-performance-models/speedup-and-parallel-efficiency.md), [Amdahl's law](../../ComputerScience/parallel-algorithms/parallel-performance-models/amdahl-s-law.md), [Gustafson's law](../../ComputerScience/parallel-algorithms/parallel-performance-models/gustafson-s-law.md) and [the roofline bound](../../ComputerScience/parallel-algorithms/parallel-performance-models/roofline-bound.md); [Work–span model and Brent's theorem](../../ComputerScience/parallel-algorithms/work-span-model-and-brent-s-theorem/README.md), [Communication lower bounds](../../ComputerScience/algebraic-and-numerical-algorithms/communication-lower-bounds/README.md), [Cache-oblivious algorithms](../../ComputerScience/memory-hierarchy-algorithms/cache-oblivious-algorithms/README.md), [Conjugate gradient method](../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/conjugate-gradient-method/README.md).

**H1 (U). Scaling a parallel heat-equation solver.**
- Model: the explicit two-dimensional heat equation on a uniform grid.
- Task: domain decomposition with halo exchange using message passing, and a shared-memory version.
- Diagnostics: the parallel result matches the serial one to round-off for every process count; timers separate computation, communication and idle time.
- Validity: the performance model assumes a balanced decomposition and a network whose latency and bandwidth are roughly constant over the run.
- Outcomes: strong-scaling and weak-scaling efficiency curves; the serial fraction fitted by Amdahl's law, which absorbs every overhead that grows with the process count, and its breakdown into serial work, communication and idle time.

**H2 (G). Roofline analysis of simulation kernels.**
- Model: an empirical roofline of one compute node, with peak floating-point rate and sustainable DRAM bandwidth estimated from optimized microbenchmarks, using the same byte count as the kernels' traffic.
- Task: measure attained rates of a dense matrix product, a stencil sweep and a sparse matrix–vector product; then optimize the stencil by blocking or fusion.
- Diagnostics: operation and traffic counts checked against hardware counters or analytic estimates; a rate above the empirical roof triggers a check of counting conventions, timings and the bandwidth estimate.
- Validity: kernels whose working sets exceed the caches; single-node behaviour only. A measured bandwidth is an estimate, not a proof that every kernel obeys that ceiling.
- Outcomes: each kernel's attained rate divided by its empirical roof before and after optimization, with the counting conventions and calibration stated.

**H3 (E). A parallel Krylov solver.**
- Model: the Poisson equation discretized by finite differences.
- Task: preconditioned conjugate gradients with a domain-decomposed matrix–vector product and global reductions for inner products.
- Diagnostics: iteration counts against the condition-number estimate; the time per iteration split into halo exchange and global reductions; for a fixed grid and a partition-independent preconditioner, residual histories across process counts agree in exact arithmetic, so floating-point variation can be studied separately. If the smoother or coarse solve depends on the partition, record the change in the preconditioner rather than attributing every difference to round-off.
- Validity: the time per iteration weak-scales only while reductions remain a small share of it; time to solution weak-scales only with a preconditioner whose iteration count stays bounded as the grid is refined (multigrid, for example), since with a fixed grid per process the condition number grows like $h^{-2}$ and the unpreconditioned iteration count like $h^{-1}$.
- Outcomes: time per iteration and iteration count against process count, with Jacobi and with a multigrid preconditioner; the process count at which reductions dominate.

## Numerical software, reproducibility, verification and validation

Graph pages: [Verification, validation and reproducibility of simulations](simulation-verification-and-validation/README.md), with [Verification, validation and uncertainty workflow](simulation-verification-and-validation/verification-validation-and-uncertainty-workflow.md), [Reproducible computational workflows](simulation-verification-and-validation/reproducible-computational-workflows.md), [Observed order of accuracy](simulation-verification-and-validation/observed-order-of-accuracy.md), [Grid convergence index](simulation-verification-and-validation/grid-convergence-index.md) and [Confidence-interval validation metric](simulation-verification-and-validation/confidence-interval-validation-metric.md); [Method of manufactured solutions](method-of-manufactured-solutions/README.md), [Propagation of measurement uncertainty](../../Physics/quantities-and-measurement/propagation-of-measurement-uncertainty/README.md), [Rounding error analysis](../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/rounding-error-analysis/README.md), [Interval arithmetic](interval-arithmetic-and-certified-computation/interval-arithmetic/README.md).

**V1 (U). Verifying one's own PDE code.**
- Model: any code written in the course, for example F1 or C3.
- Task: construct a manufactured solution that exercises every term and boundary condition, and run a refinement study.
- Diagnostics: observed order equal to the formal order; a deliberately planted error (a wrong coefficient or a first-order boundary condition) detected by the study.
- Validity: the manufactured solution is smooth; the study says nothing about whether the equations describe the physics.
- Outcomes: observed-order table; the planted defects found and how the order revealed them.

**V2 (G). Solution verification and validation of a flow quantity.**
- Model: a simulation with experimental data available, for example the drag of a cylinder at low Reynolds number or a heat-transfer coefficient.
- Task: a three-grid study, then comparison with repeated measurements.
- Diagnostics: observed order compared with the formal order (and its stability across a fourth grid) and the grid convergence index; iterative convergence well below the discretization error; the confidence-interval validation metric with the experimental scatter.
- Validity: the validated range is the range of conditions of the experiments; anything outside it is prediction.
- Outcomes: the numerical error band and the estimated model error with its confidence interval; a written judgment against a stated accuracy requirement.

**V3 (G). Forward uncertainty propagation.**
- Model: a heat-transfer or structural model with uncertain material parameters described by probability distributions.
- Task: Monte Carlo propagation compared with first-order linearized propagation; ranking of inputs by their contribution to the output variance.
- Diagnostics: Monte Carlo standard error falling like the inverse square root of the sample size; agreement with the linearized result for small input variances and divergence for large ones.
- Validity: the input distributions are justified by data; numerical error is shown to be small against the propagated uncertainty.
- Outcomes: output mean and percentiles with sampling error; the input variance at which linearization fails.

**V4 (U/G). Reproducibility capstone.**
- Model: any earlier project.
- Task: package it with version control, an environment specification, a driver that regenerates every figure, and tests; another student reruns it from scratch.
- Diagnostics: the rerun reproduces every reported number within stated tolerances; tests fail when a planted defect is introduced.
- Validity: tolerances are justified by floating-point reordering and convergence studies, not chosen after the fact.
- Outcomes: the time a second student needs to reproduce the results; the list of discrepancies found and fixed.

## Sources

Course pages establish the scope of the curriculum; they are not sources for mathematical statements, which come from the linked pages.

- MIT Center for Computational Science and Engineering, *CSE PhD Program*, sections "CSE PhD Program Overview" and "CSE PhD Program Requirements", subsection "Program of Study" (the six ways of thinking and the core requirement in numerical linear algebra). <https://cse.mit.edu/programs-admissions/cse-phd-program/>
- G. Strang, *18.085 Computational Science and Engineering I*, MIT OpenCourseWare, Fall 2008, course description and syllabus (prerequisites; course outline: applied linear algebra, applied differential equations, Fourier methods, algorithms). <https://ocw.mit.edu/courses/18-085-computational-science-and-engineering-i-fall-2008/pages/syllabus/>
- G. Strang, *18.086 Mathematical Methods for Engineers II*, MIT OpenCourseWare, Spring 2006, course description and Projects page (project areas: initial-value problems; direct and iterative methods for large systems; topics students chose). <https://ocw.mit.edu/courses/18-086-mathematical-methods-for-engineers-ii-spring-2006/pages/projects/>
- J. White, J. Peraire, L. Daniel and others, *6.336J Introduction to Numerical Simulation*, MIT OpenCourseWare, Fall 2003, course description and calendar (stamping techniques, sparse and Krylov solvers, Newton methods, ODE methods, time-periodic methods, molecular dynamics, elliptic solvers, model order reduction). <https://ocw.mit.edu/courses/6-336j-introduction-to-numerical-simulation-sma-5211-fall-2003/pages/calendar/>
- P. Lermusiaux, *2.29 Numerical Fluid Mechanics*, MIT OpenCourseWare, Spring 2015, course description and syllabus (prerequisites, objectives, final project). <https://ocw.mit.edu/courses/2-29-numerical-fluid-mechanics-spring-2015/pages/syllabus/>
- K.-J. Bathe, *2.092 Finite Element Analysis of Solids and Fluids I*, MIT OpenCourseWare, Fall 2009, course description. <https://ocw.mit.edu/courses/2-092-finite-element-analysis-of-solids-and-fluids-i-fall-2009/>
- M. Buehler and J. Grossman, *3.021J Introduction to Modeling and Simulation*, MIT OpenCourseWare, Spring 2012, course description. <https://ocw.mit.edu/courses/3-021j-introduction-to-modeling-and-simulation-spring-2012/>
- G. Ceder and N. Marzari, *3.320 Atomistic Computer Modeling of Materials*, MIT OpenCourseWare, Spring 2005, course description and Labs page (empirical potentials, density functional theory, molecular dynamics, Monte Carlo). <https://ocw.mit.edu/courses/3-320-atomistic-computer-modeling-of-materials-sma-5107-spring-2005/pages/labs/>
- W. Green and J. W. Swan, *10.34 Numerical Methods Applied to Chemical Engineering*, MIT OpenCourseWare, Fall 2015, course description. <https://ocw.mit.edu/courses/10-34-numerical-methods-applied-to-chemical-engineering-fall-2015/>
- J. Marshall, K. Emanuel and A. Adcroft, *12.950 Atmospheric and Oceanic Modeling*, MIT OpenCourseWare, Spring 2004, course description and calendar (finite differences, numerical dispersion, time stepping, shallow-water dynamics, barotropic and quasi-geostrophic models, eddy parameterization, primitive equations). <https://ocw.mit.edu/courses/12-950-atmospheric-and-oceanic-modeling-spring-2004/pages/calendar/>
- C. Burge, D. Gifford and E. Fraenkel, *7.91J Foundations of Computational and Systems Biology*, MIT OpenCourseWare, Spring 2014, course description. <https://ocw.mit.edu/courses/7-91j-foundations-of-computational-and-systems-biology-spring-2014/>
- *6.021J Quantitative Physiology: Cells and Tissues*, MIT OpenCourseWare, Fall 2004, course description (membrane transport and membrane potentials). <https://ocw.mit.edu/courses/6-021j-quantitative-physiology-cells-and-tissues-fall-2004/>
- A. Edelman, *18.337J Parallel Computing*, MIT OpenCourseWare, Fall 2011, and C. Leiserson and J. Shun, *6.172 Performance Engineering of Software Systems*, MIT OpenCourseWare, Fall 2018, course descriptions. <https://ocw.mit.edu/courses/18-337j-parallel-computing-fall-2011/>, <https://ocw.mit.edu/courses/6-172-performance-engineering-of-software-systems-fall-2018/>
- M. Zingale, *AST 390: Computational Astrophysics*, Stony Brook University, course notes, Spring 2027 edition, table of contents (applications to stellar structure, few-body problems, reaction networks, X-ray bursts; partial differential equations including advection, Burgers' equation, multigrid, diffusion and the Euler equations; measuring convergence). <https://zingale.github.io/computational_astrophysics/intro.html>
- J. B. Schneider, *Understanding the Finite-Difference Time-Domain Method*, Washington State University, 2010 web edition, Chapter 3 (the Yee algorithm, one-dimensional update equations, grid termination, total-field/scattered-field boundary) and Chapter 5 (sources, running discrete Fourier transform, transmission through a planar interface). <https://eecs.wsu.edu/~schneidj/ufdtd/>
- B. Barney and D. Frederick, *Introduction to Parallel Computing Tutorial*, Lawrence Livermore National Laboratory, version of 16 June 2026, sections "Designing Parallel Programs" and "Parallel Examples" (simple heat equation, one-dimensional wave equation). <https://hpc.llnl.gov/documentation/tutorials/introduction-parallel-computing-tutorial>
- J. W. Slater, NASA Glenn Research Center, NPARC Alliance CFD Verification and Validation tutorial, pages last updated 10 February 2021, *Validation Assessment* (validation process and building-block approach) and *Examining Spatial (Grid) Convergence*. <https://www.grc.nasa.gov/WWW/wind/valid/tutorial/valassess.html>, <https://www.grc.nasa.gov/WWW/wind/valid/tutorial/spatconv.html>
- The Carpentries, *Software Carpentry Lessons* and *HPC Carpentry Lessons*, lesson lists. <https://software-carpentry.org/lessons/>, <https://www.hpc-carpentry.org/lessons/>
