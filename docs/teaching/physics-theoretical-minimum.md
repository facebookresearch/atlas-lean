# Physics: The Theoretical Minimum

This guide maps Leonard Susskind's *The Theoretical Minimum* onto the graph: the four books of the publisher's series, chapter by chapter with their interludes and appendices, and the Stanford Continuing Studies lecture courses of the same name, core, archived and supplemental. Each entry gives a locator, a short description in our own words, and where its mathematics lives.

Dispositions:

- **upstream**: a module of Physlib, PhyslibAlpha or QuantumInfo, at the Physlib commit pinned by this repository where it exists there (otherwise at a later commit, linked explicitly), with the declarations that carry the result;
- **atlas**: a graph page linked to a Lean declaration, or a module of this repository;
- **planned**: a graph page with no Lean declaration yet;
- **new**: a planned page added together with this guide;
- **follow-up**: a precise statement that should become a page, with the folder it belongs in;
- **context**: expository or observational material with no formal target.

A single chapter is never taken to cover a whole book: each locator is mapped on its own, and a disposition records only what the cited page or module states.

## Sources and how they were checked

The series roster is the publisher's series page, [The Theoretical Minimum](https://www.hachettebookgroup.com/series/the-theoretical-minimum/) at Hachette Book Group, which lists four books. Chapter structure was checked against library contents scans and a publisher sample; the summaries below paraphrase the chapters and do not reproduce the tables of contents.

- Leonard Susskind and George Hrabovsky, *The Theoretical Minimum: What You Need to Know to Start Doing Physics*, Basic Books, 2013, ISBN 978-0-465-02811-5: 11 lectures, 3 interludes, 1 appendix (library contents scans); checked against [1](https://www.hachettebookgroup.com/series/the-theoretical-minimum/), [2](https://toc.library.ethz.ch/objects/pdf03/e01_978-0-465-02811-5_01.pdf), [3](https://www.gbv.de/dms/bowker/toc/9780465028115.pdf).
- Leonard Susskind and Art Friedman, *Quantum Mechanics: The Theoretical Minimum*, Basic Books, 2014, ISBN 978-0-465-03667-7: 10 numbered lectures and 1 appendix, after a preface, prologue and introduction (library contents scans); checked against [1](https://www.basicbooks.com/titles/leonard-susskind/quantum-mechanics/9780465062904/), [2](https://toc.library.ethz.ch/objects/pdf03/e01_978-0-465-03667-7_01.pdf), [3](https://www.gbv.de/dms/bowker/toc/9780465036677.pdf).
- Leonard Susskind and Art Friedman, *Special Relativity and Classical Field Theory: The Theoretical Minimum*, Basic Books, 2017, ISBN 978-0-465-09334-2: 11 lectures, 1 interlude, appendices A and B (contents scan of the UK edition, ISBN 978-0-241-29332-4); checked against [1](https://www.hachettebookgroup.com/series/the-theoretical-minimum/), [2](https://toc.library.ethz.ch/objects/pdf03/z01_978-0-241-29332-4_01.pdf).
- Leonard Susskind and André Cabannes, *General Relativity: The Theoretical Minimum*, Basic Books, 2023, ISBN 978-1-5416-0177-2: 10 lectures (contents page of the UK edition publisher sample, ISBN 978-0-241-56258-1); checked against [1](https://www.hachettebookgroup.com/series/the-theoretical-minimum/), [2](https://cdn.penguin.co.uk/dam-assets/books/9780241562581/9780241562581-sample.pdf).

The lecture courses are listed on the [course catalogue](https://theoreticalminimum.com/courses), with [core](https://theoreticalminimum.com/courses/core), [supplemental](https://theoreticalminimum.com/courses/supplemental) and [archived](https://theoreticalminimum.com/courses/archive) offerings. Each course page lists its lectures; three offerings (Quantum Mechanics, Winter 2008; Quantum Entanglement, Fall 2006; Relativity, Spring 2007) publish no lecture titles and are mapped at course level only.

## Books

### The Theoretical Minimum: What You Need to Know to Start Doing Physics

Leonard Susskind and George Hrabovsky, Basic Books, 2013, ISBN 978-0-465-02811-5.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | State spaces and deterministic laws; reversibility as conservation of information; continuous state spaces. | new [Reversible deterministic laws on a finite state space](../../blueprint/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/reversible-laws-on-finite-state-spaces.md) |
| Interlude 1 | Mathematical toolkit: coordinate spaces, trigonometry and vectors. | context: background mathematics supplied by Mathlib; no physics statement |
| Lecture 2 | Kinematics of a particle: trajectories, velocity and acceleration as derivatives. | upstream [Physlib.SpaceAndTime.Time.Derivatives](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Time/Derivatives.lean) (`deriv`)<br>context: expository calculus of motion |
| Interlude 2 | Integral calculus refresher. | context: background mathematics supplied by Mathlib |
| Lecture 3 | Newton's laws of motion and simple dynamical examples. | upstream [Physlib.ClassicalMechanics.Force](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Force.lean) (`Force`)<br>upstream [Physlib.ClassicalMechanics.PointParticle.NewtonianSystem.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/Basic.lean)<br>planned [Particles, work and oscillations](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/README.md) |
| Interlude 3 | Partial derivatives and stationary points of functions of several variables. | context: background mathematics supplied by Mathlib |
| Lecture 4 | Systems of several particles, their phase space, and momentum conservation. | upstream [Physlib.ClassicalMechanics.PointParticle.NewtonianSystem.CenterOfMass](https://github.com/leanprover-community/physlib/blob/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/CenterOfMass.lean) (`centerOfMass`, `hasDerivAt_centerOfMass_of_netExternalForce_eq_zero`)<br>upstream [Physlib.ClassicalMechanics.PhaseSpace.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/PhaseSpace/Basic.lean) (`PhaseSpace`) |
| Lecture 5 | Potential energy and conservation of energy for one and many particles. | upstream [Physlib.ClassicalMechanics.HarmonicOscillator.Solution.Energy](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HarmonicOscillator/Solution/Energy.lean)<br>planned [Work of a conservative force](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/work-of-a-conservative-force/README.md) |
| Lecture 6 | The principle of least action, Lagrangians, Euler–Lagrange equations and generalized coordinates. | upstream [Physlib.ClassicalMechanics.EulerLagrange](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/EulerLagrange.lean) (`eulerLagrangeOp`, `canonicalMomentum`)<br>upstream [Physlib.ClassicalMechanics.Lagrangian.CriticalPoint](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Lagrangian/CriticalPoint.lean) (`isCriticalPoint_iff_eulerLagrange`)<br>upstream [Physlib.ClassicalMechanics.Lagrangian.FirstVariation](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Lagrangian/FirstVariation.lean)<br>planned [Constrained two-link pendulum](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/constrained-two-link-pendulum/README.md) |
| Lecture 7 | Symmetries of the Lagrangian, cyclic coordinates and the conserved quantities they imply. | upstream [Physlib.ClassicalMechanics.Lagrangian.TotalDerivativeEquivalence](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Lagrangian/TotalDerivativeEquivalence.lean) (`totalTimeDerivative_eulerLagrange_equivalenvce`)<br>upstream [PhyslibAlpha.ClassicalMechanics.MomentMap.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/MomentMap/Basic.lean); Noether theorem for Hamiltonian flows of affine symplectic actions<br>follow-up: Noether's theorem for a Lagrangian invariant under a one-parameter group of coordinate transformations (under `Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/`); the Lagrangian form the book proves; upstream has the Hamiltonian moment-map form only |
| Lecture 8 | Time-translation invariance, energy conservation, the Hamiltonian and Hamilton's equations. | upstream [Physlib.ClassicalMechanics.HamiltonianMechanics.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HamiltonianMechanics/Basic.lean) (`HamiltonianSystem`)<br>upstream [Physlib.ClassicalMechanics.HamiltonianMechanics.HamiltonsEquations](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HamiltonianMechanics/HamiltonsEquations.lean) (`hamiltonEqOp_eq_zero_iff_hamiltons_equations`)<br>upstream [Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Hamiltonian](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Hamiltonian.lean) |
| Lecture 9 | Phase-space flow and its incompressibility (Gibbs–Liouville). | new [Liouville's theorem for Hamiltonian flows](../../blueprint/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md) |
| Lecture 10 | Poisson brackets, the angular-momentum algebra, rotational symmetry and precession. | upstream [Physlib.ClassicalMechanics.HamiltonianMechanics.PoissonBracket](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean) (`poissonBracket`, `poissonBracket_antisymm`)<br>upstream [PhyslibAlpha.ClassicalMechanics.CentralForce.AngularMomentum](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/CentralForce/AngularMomentum.lean) (`poissonBracket_angularMomentumSq_angularMomentumZ`)<br>atlas [Standard Poisson bracket on $\mathbb{R}^{2n}$](../../blueprint/roadmap/Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/liouville-arnold-theorem/poisson-bracket.md)<br>follow-up: Poisson-bracket algebra {L_x, L_y} = L_z of angular momentum and precession of L under H = ω·L (under `Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/`); upstream has only the brackets of L^2 and L_z |
| Lecture 11 | Electric and magnetic forces on a charge: vector potential, Lagrangian and gauge invariance. | new [Lagrangian and Hamiltonian of a charged particle in an electromagnetic field](../../blueprint/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/charged-particle-in-an-electromagnetic-field.md)<br>upstream [Physlib.Electromagnetism.Kinematics.GaugeTransformation](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Kinematics/GaugeTransformation.lean) (`ofGradient`) |
| Appendix 1 | Central forces and Kepler orbits. | upstream [PhyslibAlpha.ClassicalMechanics.CentralForce.ConservedQuantities](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/CentralForce/ConservedQuantities.lean)<br>upstream [PhyslibAlpha.ClassicalMechanics.OrbitalMechanics.BinaryStar](https://github.com/leanprover-community/physlib/blob/044fec03c76fa14d51aa542517618eeb2151d4e4/PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/BinaryStar.lean)<br>upstream [Physlib.ClassicalMechanics.OrbitalMechanics.VisViva](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/OrbitalMechanics/VisViva.lean)<br>planned [Two-body orbits: vis-viva, impulses and the eccentricity vector](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/README.md) |

### Quantum Mechanics: The Theoretical Minimum

Leonard Susskind and Art Friedman, Basic Books, 2014, ISBN 978-0-465-03667-7.

| Locator | Content | Where |
|---|---|---|
| Prologue and introduction | Motivation and the strangeness of quantum logic. | context: expository |
| Lecture 1 | Spin as the simplest quantum system; preparation and measurement; state vectors. | upstream [Physlib.QuantumMechanics.HilbertSpaces.Qubit.Basic](https://github.com/leanprover-community/physlib/blob/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/QuantumMechanics/HilbertSpaces/Qubit/Basic.lean) (`Qubit`)<br>upstream [Physlib.QuantumMechanics.FiniteTarget](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/FiniteTarget.lean) (`FiniteTarget`)<br>atlas [Born weights are nonnegative](../../blueprint/roadmap/Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/born-prob-nonneg.md) |
| Lecture 2 | Spin states along arbitrary directions and the counting of their parameters. | upstream [PhyslibAlpha.QuantumMechanics.AngularMomentum.SpinHalf](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/QuantumMechanics/AngularMomentum/SpinHalf.lean)<br>follow-up: Every pure spin-1/2 state is the +1 eigenvector of σ·n for a unique unit vector n (Bloch-sphere bijection) (under `Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/`); no Atlas or upstream statement of the bijection found |
| Lecture 3 | Principles: Hermitian observables, real eigenvalues, orthogonal eigenvectors, Pauli matrices, expectation values. | atlas [Simultaneous diagonalization](../../blueprint/roadmap/Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/simultaneous-orthonormal-eigenbasis.md)<br>atlas [Expectation value of an observable](../../blueprint/roadmap/Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/expectation-value.md)<br>upstream [Physlib.Relativity.PauliMatrices.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/PauliMatrices/Basic.lean) |
| Lecture 4 | Unitary time evolution, the Hamiltonian and the Schrödinger equation; commutators versus Poisson brackets; spin in a field. | upstream [Physlib.QuantumMechanics.FiniteTarget](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/FiniteTarget.lean) (`unitaryTimeEvolution`)<br>atlas [Time evolution by a Hermitian Hamiltonian is unitary](../../blueprint/roadmap/Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)<br>atlas [Larmor frequency from the Zeeman splitting](../../blueprint/roadmap/Chemistry/quantum-chemistry-and-spectroscopy/nuclear-magnetic-resonance/zeeman-transition-freq.md)<br>follow-up: Precession of the spin expectation vector of a spin-1/2 in a uniform field (quantum Larmor theorem) (under `Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/`) |
| Lecture 5 | Commutators and the uncertainty principle from the Cauchy–Schwarz and triangle inequalities. | upstream [Physlib.QuantumMechanics.Operators.Uncertainty](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/Uncertainty.lean) (`state_uncertainty_of_centered_commutator`) |
| Lecture 6 | Combining systems: tensor products, product and entangled states, singlet and triplet. | planned [Bell basis and maximally entangled states](../../blueprint/roadmap/QuantumInformation/quantum-foundations/bell-basis-and-maximally-entangled-states.md)<br>planned [Schmidt decomposition](../../blueprint/roadmap/QuantumInformation/quantum-foundations/schmidt-decomposition.md)<br>upstream [PhyslibAlpha.QuantumMechanics.AngularMomentum.ClebschGordanCircuit](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/QuantumMechanics/AngularMomentum/ClebschGordanCircuit.lean)<br>upstream [QuantumInfo.States.Entanglement](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/QuantumInfo/States/Entanglement.lean) |
| Lecture 7 | Density matrices, entanglement criteria, locality and measurement. | planned [Density matrices, pure states and reduced states](../../blueprint/roadmap/QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)<br>planned [No-signalling for local operations](../../blueprint/roadmap/QuantumInformation/quantum-foundations/no-signalling-for-local-operations.md)<br>new [Page's average entanglement entropy](../../blueprint/roadmap/QuantumInformation/quantum-states-distances-and-entropy/page-average-entanglement-entropy.md); extension used in the black-hole lectures |
| Lecture 8 | Particles on a line: wave functions, position and momentum operators, Fourier transform. | upstream [Physlib.QuantumMechanics.HilbertSpaces.OneDimension.PositionStates](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/HilbertSpaces/OneDimension/PositionStates.lean)<br>upstream [Physlib.QuantumMechanics.Operators.OneDimension.Momentum](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/OneDimension/Momentum.lean)<br>upstream [Physlib.SpaceAndTime.WaveVectorSpace.Fourier](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/WaveVectorSpace/Fourier.lean) |
| Lecture 9 | Particle dynamics: free particle, Schrödinger equation, wave packets and the classical limit. | upstream [Physlib.QuantumMechanics.FreeParticle.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/FreeParticle/Basic.lean) (`FreeParticle`)<br>follow-up: Ehrenfest's theorem d<x>/dt = <p>/m, d<p>/dt = -<V'(x)> for Schwartz-class states (under `Physics/quantum-mechanics/`); not found upstream or in the graph |
| Lecture 10 | The harmonic oscillator: ladder operators, spectrum and eigenfunctions. | upstream [Physlib.QuantumMechanics.HarmonicOscillator.LadderOperators](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/HarmonicOscillator/LadderOperators.lean) (`lowering_commutation_raising`)<br>upstream [Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.Completeness](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/HarmonicOscillator/OneDimension/Completeness.lean)<br>planned [Harmonic oscillator eigenstates](../../blueprint/roadmap/Physics/quantum-mechanics/harmonic-oscillator-eigenstates/README.md) |
| Appendix | Reference material for the spin and operator computations. | context: reference tables |

### Special Relativity and Classical Field Theory: The Theoretical Minimum

Leonard Susskind and Art Friedman, Basic Books, 2017, ISBN 978-0-465-09334-2.

| Locator | Content | Where |
|---|---|---|
| Introduction | Plan of the book and the role of fields. | context: expository |
| Lecture 1 | Inertial frames, simultaneity and the Lorentz transformation; invariant interval. | upstream [Physlib.Relativity.LorentzGroup.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/LorentzGroup/Basic.lean) (`LorentzGroup`)<br>upstream [Physlib.Relativity.LorentzGroup.Boosts.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/LorentzGroup/Boosts/Basic.lean) (`boost`, `γ_tanh`)<br>upstream [Physlib.SpaceAndTime.SpaceTime.Boosts](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/SpaceTime/Boosts.lean) |
| Lecture 2 | Velocity addition, proper time and four-vectors. | upstream [Physlib.Relativity.Special.ProperTime](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/Special/ProperTime.lean) (`properTime`)<br>upstream [Physlib.Relativity.Special.TwinParadox.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/Special/TwinParadox/Basic.lean) (`ageGap_nonneg`)<br>follow-up: Relativistic velocity addition as additivity of rapidity under composition of collinear boosts (under `Physics/classical-mechanics/special-relativity/`); upstream has boosts parametrized by rapidity but no composition law |
| Lecture 3 | Relativistic laws of motion from the proper-time action; momentum, energy and mass. | new [Action of a free relativistic particle](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/action-of-a-free-relativistic-particle.md) |
| Lecture 4 | Classical field theory: field actions, Lagrangian densities and field equations. | upstream [Physlib.ClassicalFieldTheory.Local.Variation](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalFieldTheory/Local/Variation.lean) (`AdmissibleVariation`)<br>upstream [PhyslibAlpha.ClassicalFieldTheory.Local.EulerLagrangeEquation](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalFieldTheory/Local/EulerLagrangeEquation.lean)<br>upstream [PhyslibAlpha.ClassicalFieldTheory.KleinGordon.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalFieldTheory/KleinGordon/Basic.lean) |
| Lecture 5 | Particles coupled to fields and the resulting forces. | follow-up: Equations of motion of a relativistic point particle coupled to a scalar field (action -∫(m + gφ) dτ) (under `Physics/classical-mechanics/special-relativity/`) |
| Interlude | Systems of units: natural and Planck units. | upstream [Physlib.Units.UnitSystem](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Units/UnitSystem.lean) (`UnitSystem`)<br>context: units bookkeeping |
| Lecture 6 | The relativistic Lorentz force law from a Lagrangian; tensor notation and the field tensor. | upstream [Physlib.Electromagnetism.Kinematics.FieldStrength](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Kinematics/FieldStrength.lean)<br>new [Lagrangian and Hamiltonian of a charged particle in an electromagnetic field](../../blueprint/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/charged-particle-in-an-electromagnetic-field.md); nonrelativistic form<br>follow-up: Covariant Lorentz force m du^μ/dτ = e F^μ_ν u^ν from the action -m∫dτ + e∫A (under `Physics/classical-mechanics/special-relativity/`) |
| Lecture 7 | Fundamental principles: action, locality, Lorentz and gauge invariance; current conservation. | upstream [Physlib.Electromagnetism.Kinematics.GaugeTransformation](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Kinematics/GaugeTransformation.lean) (`ofGradient`)<br>follow-up: Gauge invariance of the coupling ∫J^μ A_μ for compactly supported variations holds if and only if ∂_μ J^μ = 0 (under `Physics/quantum-field-theory/`) |
| Lecture 8 | Maxwell's equations from the field tensor. | upstream [Physlib.Electromagnetism.ThreeDimension.MaxwellEquations](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/ThreeDimension/MaxwellEquations.lean) (`gaussLawElectric`, `faradayLaw`)<br>upstream [Physlib.Electromagnetism.Kinematics.Boosts](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Kinematics/Boosts.lean) |
| Lecture 9 | Physical consequences of Maxwell's equations: waves and charge conservation. | upstream [Physlib.Electromagnetism.Vacuum.IsPlaneWave](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Vacuum/IsPlaneWave.lean) (`IsPlaneWave`)<br>upstream [PhyslibAlpha.Electromagnetism.BoxChargeConservation](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/Electromagnetism/BoxChargeConservation.lean) |
| Lecture 10 | Maxwell's equations as Euler–Lagrange equations of the field Lagrangian. | upstream [Physlib.Electromagnetism.Dynamics.Lagrangian](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Dynamics/Lagrangian.lean) (`lagrangian`)<br>upstream [Physlib.Electromagnetism.Dynamics.IsExtrema](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Dynamics/IsExtrema.lean) (`isExtrema_iff_gradLagrangian`) |
| Lecture 11 | Momentum and energy of fields; energy–momentum conservation. | upstream [Physlib.Electromagnetism.Dynamics.Hamiltonian](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Dynamics/Hamiltonian.lean) (`canonicalMomentum`)<br>follow-up: Poynting's theorem: ∂_t u + ∇·S = -J·E for smooth solutions of Maxwell's equations (under `Physics/quantum-field-theory/`); or an electromagnetism field when one exists |
| Appendix a | Magnetic monopoles and the Dirac string. | new [Dirac quantization of magnetic charge](../../blueprint/roadmap/Physics/quantum-field-theory/dirac-monopole-charge-quantization.md) |
| Appendix b | Review of gradient, divergence and curl. | upstream [Physlib.SpaceAndTime.Space.Derivatives.Curl](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Space/Derivatives/Curl.lean)<br>context: vector calculus background |

### General Relativity: The Theoretical Minimum

**Worked applications:** [Mercury’s anomalous perihelion advance and Einstein’s solar light bending](physics-mercury.md), [rotating Kerr black holes](physics-kerr.md), and [binary black-hole inspiral, merger and ringdown](physics-binary-black-holes.md). See also the distinct paper guides for [Oppenheimer’s neutron cores and gravitational collapse](physics-oppenheimer.md) and [Feynman’s QED and parton/QCD research](physics-feynman-qed-qcd.md).

**General relativity roadmap.** Begin with the [field equation, local conservation, proper time and tidal acceleration](../../blueprint/roadmap/Physics/physical-cosmology/general-relativity-foundations/README.md). Then compare [black-hole solutions](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/README.md), [linearized gravitational waves](../../blueprint/roadmap/Physics/physical-cosmology/plane-gravitational-waves-in-linearized-gravity.md) and [cosmological models](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/README.md). The four foundations are planned and explicitly need Lorentzian prerequisites; the links do not give proof credit.

Leonard Susskind and André Cabannes, Basic Books, 2023, ISBN 978-1-5416-0177-2.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | Equivalence principle, accelerated frames and light bending; tidal effects. | new [Rindler coordinates of a uniformly accelerated frame](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/rindler-coordinates-of-uniform-acceleration.md)<br>follow-up: Bending of a light ray in a uniformly accelerated frame (equivalence-principle deflection) (under `Physics/classical-mechanics/special-relativity/`) |
| Lecture 2 | Tensor algebra: covariant and contravariant components, the metric, index gymnastics. | upstream [Physlib.Relativity.MinkowskiMatrix](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/MinkowskiMatrix.lean)<br>context: tensor background supplied by Mathlib and the upstream tensor library |
| Lecture 3 | Christoffel symbols, covariant derivatives and the curvature test for flatness. | atlas [Riemann curvature endomorphism](../../blueprint/roadmap/Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/riemann-curvature.md); Riemannian signature<br>follow-up: Christoffel symbols and Ricci tensor of a static spherically symmetric Lorentzian metric ansatz (under `Physics/physical-cosmology/black-holes/`); prerequisite of the Schwarzschild page |
| Lecture 4 | Geodesics and the motion of free particles in curved spacetime. | atlas [Satisfies Jacobi Equation](../../blueprint/roadmap/Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/satisfies-jacobi-equation.md)<br>follow-up: Newtonian limit: slow geodesics of g = η - 2Φ(dt^2 + dx^2) satisfy d^2x/dt^2 = -∇Φ to first order (under `Physics/physical-cosmology/`) |
| Lecture 5 | The metric of a static gravitating mass (Schwarzschild). | new [Schwarzschild metric](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/schwarzschild-metric.md)<br>upstream [PhyslibAlpha.Relativity.General.Schwarzschild.IncompressibleSphere](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/Relativity/General/Schwarzschild/IncompressibleSphere.lean); interior fluid solution, not the vacuum exterior |
| Lecture 6 | Black holes: the horizon and orbits of light. | new [Photon sphere of a Schwarzschild black hole](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/photon-sphere-of-a-schwarzschild-black-hole.md) |
| Lecture 7 | Falling through the horizon: near-horizon geometry as a Rindler wedge. | new [Rindler limit near the Schwarzschild horizon](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/rindler-limit-near-the-schwarzschild-horizon.md)<br>follow-up: Finite proper time of radial infall from rest at r_0 to r = 2M and to r = 0 (under `Physics/physical-cosmology/black-holes/`) |
| Lecture 8 | Black-hole formation; Kruskal coordinates and compactified diagrams. | new [Kruskal–Szekeres coordinates](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/kruskal-szekeres-coordinates.md)<br>context: conformal (Penrose) diagrams left to the Penrose-frontier batch; not duplicated here |
| Lecture 9 | Einstein's field equations and the energy–momentum tensor. | upstream [Physlib.Cosmology.FLRW.MatterContent](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/MatterContent.lean) (`continuityEquation_of_friedmann`); conservation for FLRW matter<br>new [contracted Bianchi identity and local stress-energy conservation](../../blueprint/roadmap/Physics/physical-cosmology/general-relativity-foundations/contracted-bianchi-conservation.md) |
| Lecture 10 | Linearized gravity and gravitational waves. | new [Plane gravitational waves in linearized gravity](../../blueprint/roadmap/Physics/physical-cosmology/plane-gravitational-waves-in-linearized-gravity.md) |

## Lecture courses

### Core courses

#### [Classical Mechanics (Fall 2011)](https://theoreticalminimum.com/courses/classical-mechanics/2011/fall)

10 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | State diagrams, determinism, reversibility and conservation laws on finite systems. | see the classical mechanics book, Lecture 1 |
| Lecture 2 | Newton's second law, phase space, momentum and energy. | see the classical mechanics book, Lectures 2-5 |
| Lecture 3 | Least action and the Euler–Lagrange equations; angular momentum. | see the classical mechanics book, Lecture 6 |
| Lecture 4 | Continuous symmetries of the Lagrangian and conserved quantities; generalized and canonical momenta. | see the classical mechanics book, Lecture 7 |
| Lecture 5 | Energy conservation from time-translation symmetry; the Hamiltonian. | see the classical mechanics book, Lecture 8 |
| Lecture 6 | Worked examples; Hamilton's equations; the oscillator revisited. | see the classical mechanics book, Lecture 8 |
| Lecture 7 | Incompressibility of phase-space flow; Poisson brackets introduced. | see the classical mechanics book, Lecture 9 |
| Lecture 8 | Poisson brackets and symmetries; angular-momentum brackets. | see the classical mechanics book, Lecture 10 |
| Lecture 9 | Static electric and magnetic fields, their Lagrangian, the Lorentz force and gauge invariance. | see the classical mechanics book, Lecture 11 |
| Lecture 10 | Review applied to a charge in static electric and magnetic fields. | see the classical mechanics book, Lecture 11 |

#### [Quantum Mechanics (Winter 2012)](https://theoreticalminimum.com/courses/quantum-mechanics/2012/winter)

10 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | Why quantum mechanics defies classical intuition. | see the quantum mechanics book, Prologue and Introduction |
| Lecture 2 | The logic of spin preparation and measurement. | see the quantum mechanics book, Lecture 1 |
| Lecture 3 | Vector spaces, bases and linear operators. | see the quantum mechanics book, Lectures 2-3 |
| Lecture 4 | Principles of quantum mechanics and time evolution. | see the quantum mechanics book, Lecture 4 |
| Lecture 5 | Uncertainty, unitarity and the Schrödinger equation. | see the quantum mechanics book, Lectures 4-5 |
| Lecture 6 | Spin in a magnetic field; entanglement. | see the quantum mechanics book, Lecture 6 |
| Lecture 7 | Entanglement and wave functions; correlations. | see the quantum mechanics book, Lectures 6-7 |
| Lecture 8 | Density matrices and locality; particles on a line. | see the quantum mechanics book, Lectures 7-8 |
| Lecture 9 | Singlet and triplet states; Fourier analysis of wave functions. | see the quantum mechanics book, Lecture 8 |
| Lecture 10 | Uncertainty from the triangle inequality; wave packets and classical motion. | see the quantum mechanics book, Lecture 9 |

#### [Special Relativity and Electrodynamics (Spring 2012)](https://theoreticalminimum.com/courses/special-relativity-and-electrodynamics/2012/spring)

10 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | Galilean relativity, simultaneity and the Lorentz transformation. | see the special relativity book, Lecture 1 |
| Lecture 2 | Velocity addition, invariant intervals, proper time and light cones. | see the special relativity book, Lecture 2 |
| Lecture 3 | Causality, four-velocity, relativistic dynamics and E = mc^2. | see the special relativity book, Lecture 3 |
| Lecture 4 | Classical scalar field theory. | see the special relativity book, Lecture 4 |
| Lecture 5 | Particles and fields acting on each other through cross terms in the action. | see the special relativity book, Lecture 5 |
| Lecture 6 | Index notation and the relativistic Lorentz force. | see the special relativity book, Lecture 6 |
| Lecture 7 | Fundamental principles of physical laws applied to the Lorentz force. | see the special relativity book, Lecture 7 |
| Lecture 8 | Gauge invariance and Maxwell's equations. | see the special relativity book, Lecture 8 |
| Lecture 9 | Plane waves and the Lagrangian of electrodynamics. | see the special relativity book, Lectures 9-10 |
| Lecture 10 | Mechanical, canonical and field momentum; mechanics and field theory compared. | see the special relativity book, Lecture 11 |

#### [General Relativity (Fall 2012)](https://theoreticalminimum.com/courses/general-relativity/2012/fall)

10 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | Equivalence principle and tensors. | see the general relativity book, Lecture 1 |
| Lecture 2 | Tensor mathematics. | see the general relativity book, Lecture 2 |
| Lecture 3 | Diagnosing flatness and curvature. | see the general relativity book, Lecture 3 |
| Lecture 4 | Geodesics and gravity. | see the general relativity book, Lecture 4 |
| Lecture 5 | The metric of a gravitating mass; light cones. | see the general relativity book, Lecture 5 |
| Lecture 6 | Black holes and orbiting light. | see the general relativity book, Lecture 6 |
| Lecture 7 | Falling into a black hole; near-horizon flatness. | see the general relativity book, Lecture 7 |
| Lecture 8 | Kruskal coordinates and black-hole formation. | see the general relativity book, Lecture 8 |
| Lecture 9 | Einstein field equations and the stress-energy tensor. | see the general relativity book, Lecture 9 |
| Lecture 10 | Linearized gravity and gravitational waves. | see the general relativity book, Lecture 10 |

#### [Cosmology (Winter 2013)](https://theoreticalminimum.com/courses/cosmology/2013/winter)

10 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | Expansion of a Newtonian homogeneous universe. | new [Newtonian derivation of the Friedmann equation](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/newtonian-derivation-of-the-friedmann-equation.md) |
| Lecture 2 | Matter- and radiation-dominated expansion laws. | upstream [Physlib.Cosmology.FLRW.Solutions](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/Solutions.lean) (`radiationScaleFactor`, `einsteinDeSitterScaleFactor`)<br>upstream [Physlib.Cosmology.FLRW.SpecificCases.RadiationDominated](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/SpecificCases/RadiationDominated.lean) |
| Lecture 3 | Flat, spherical and hyperbolic homogeneous spaces and their metrics. | upstream [Physlib.Cosmology.FLRW.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/Basic.lean) (`FLRW`)<br>upstream [Physlib.Cosmology.FLRW.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/Basic.lean) (`curvature`) |
| Lecture 4 | Equations of state and the thermodynamics of the cosmic fluid. | upstream [Physlib.Cosmology.FLRW.MatterContent](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/MatterContent.lean) (`ContinuityEquation`)<br>upstream [Physlib.Cosmology.FLRW.EnergyConditions](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/EnergyConditions.lean) |
| Lecture 5 | Vacuum energy, the cosmological constant and density parameters. | upstream [Physlib.Cosmology.FLRW.DeSitter](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/DeSitter.lean) (`deSitterScaleFactor`)<br>upstream [Physlib.Cosmology.FLRW.DensityParameters](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/DensityParameters.lean) (`densityParameter_add_curvature`)<br>new [Growth of the curvature density parameter](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/growth-of-the-curvature-density-parameter.md) |
| Lecture 6 | Dark matter and the budget of energy densities. | upstream [Physlib.Cosmology.FLRW.DensityParameters](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/DensityParameters.lean) (`densityParameter_add_lambda_add_curvature`)<br>context: observational determination of the budget |
| Lecture 7 | Thermal history: temperature against scale factor, decoupling. | follow-up: Temperature of free-streaming blackbody radiation scales as 1/a in an FLRW background (under `Physics/physical-cosmology/expanding-universe/`)<br>context: decoupling history is observational |
| Lecture 8 | Baryogenesis and the matter–antimatter asymmetry. | context: qualitative conditions; no precise theorem targeted |
| Lecture 9 | Inflation. | new [Slow-roll scalar field cosmology](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/slow-roll-scalar-field-cosmology.md)<br>new [E-folds of quadratic slow-roll inflation](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/e-folds-of-quadratic-slow-roll-inflation.md)<br>new [Growth of the curvature density parameter](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/growth-of-the-curvature-density-parameter.md) |
| Lecture 10 | Inhomogeneities from quantum fluctuations; damped-oscillator model of a mode. | new [Freezing of superhorizon modes in de Sitter space](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/freezing-of-superhorizon-modes-in-de-sitter.md) |

#### [Statistical Mechanics (Spring 2013)](https://theoreticalminimum.com/courses/statistical-mechanics/2013/spring)

10 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | Probability, entropy and conservation of information. | new [Reversible deterministic laws on a finite state space](../../blueprint/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/reversible-laws-on-finite-state-spaces.md)<br>atlas [Shannon entropy of a distribution](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/shannon-entropy.md) |
| Lecture 2 | Temperature as the energy cost of entropy. | upstream [Physlib.StatisticalMechanics.MicroCanonicalEnsemble.ThermoQuantities](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/StatisticalMechanics/MicroCanonicalEnsemble/ThermoQuantities.lean) (`entropyS`)<br>upstream [Physlib.Thermodynamics.Temperature.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Thermodynamics/Temperature/Basic.lean) (`Temperature`)<br>atlas [Temperature from the inverse temperature](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/temperature.md) |
| Lecture 3 | Maximizing entropy under constraints. | atlas [The Boltzmann distribution maximizes entropy at fixed mean energy](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/shannon-entropy-le-shannon-entropy-boltz.md) |
| Lecture 4 | The Boltzmann distribution and its thermodynamic identities. | upstream [Physlib.StatisticalMechanics.CanonicalEnsemble.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/StatisticalMechanics/CanonicalEnsemble/Basic.lean) (`CanonicalEnsemble`)<br>atlas [Heat capacity as energy variance over kT²](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/heat-capacity-eq-energy-variance-div.md)<br>atlas [Free energy A = −kT log Z](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/helmholtz-free-energy-eq-neg-mul-tempera.md) |
| Lecture 5 | Free energy, ideal-gas pressure and energy fluctuations. | upstream [Physlib.StatisticalMechanics.MicroCanonicalEnsemble.IdealGas](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/StatisticalMechanics/MicroCanonicalEnsemble/IdealGas.lean) (`ideal_gas_law`)<br>atlas [Energy variance of the Boltzmann distribution](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/energy-variance.md) |
| Lecture 6 | Weakly interacting gases; heat, work and the first law. | follow-up: Second virial coefficient B_2(T) = -(1/2)∫(e^{-βu(r)} - 1) d^3r of a dilute classical gas with a pair potential (under `Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/`)<br>planned [First law of thermodynamics for the ideal gas](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/first-law-of-thermodynamics-for-the-ideal-gas/README.md) |
| Lecture 7 | Speed of sound in an ideal gas; an oscillator in a heat bath and the equipartition puzzle. | upstream [PhyslibAlpha.QuantumMechanics.Blackbody.RayleighJeans](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean)<br>follow-up: Mean energy of a classical and of a quantum harmonic oscillator in the canonical ensemble (k_B T versus ħω/(e^{βħω}-1)) (under `Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/`); deferred: overlaps standard textbook examples covered by other batches |
| Lecture 8 | Recurrence and the improbability of entropy decrease; a spin in a field. | upstream [Physlib.StatisticalMechanics.CanonicalEnsemble.TwoState](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/StatisticalMechanics/CanonicalEnsemble/TwoState.lean) (`twoState_partitionFunction_apply_eq_cosh`)<br>context: fluctuation estimate 2^{-N} is expository |
| Lecture 9 | The one-dimensional Ising model and mean-field theory. | new [Transfer-matrix solution of the Ising chain](../../blueprint/roadmap/StatisticalMechanics/exact-solutions/transfer-matrix-solution-of-the-ising-chain.md)<br>new [Curie–Weiss mean-field magnet](../../blueprint/roadmap/StatisticalMechanics/spin-models/curie-weiss-mean-field-magnet.md)<br>atlas [High-temperature expansion](../../blueprint/roadmap/StatisticalMechanics/exact-solutions/kramers-wannier-duality/ising-z-high-temp-expansion.md); zero-field cycle-graph case as a corollary<br>upstream [PhyslibAlpha.CondensedMatter.IsingModel.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/CondensedMatter/IsingModel/Basic.lean) (`IsingModel`); energy and ground states only; no partition function |
| Lecture 10 | Phase transitions of magnets and the liquid–gas transition. | new [Lattice gas and Ising model correspondence](../../blueprint/roadmap/StatisticalMechanics/spin-models/lattice-gas-ising-correspondence.md)<br>new [Curie–Weiss mean-field magnet](../../blueprint/roadmap/StatisticalMechanics/spin-models/curie-weiss-mean-field-magnet.md) |

### Archived core offerings

#### [Classical Mechanics (Fall 2007)](https://theoreticalminimum.com/courses/classical-mechanics/2007/fall)

9 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | Archived offering; topic matches the cited book lecture. | see the classical mechanics book, Lecture 1 |
| Lecture 2 | Archived offering; topic matches the cited book lecture. | see the classical mechanics book, Lecture 6 |
| Lecture 3 | Archived offering; topic matches the cited book lecture. | see the classical mechanics book, Lectures 6-7 |
| Lecture 4 | Archived offering; topic matches the cited book lecture. | see the classical mechanics book, Lecture 7 |
| Lecture 5 | Archived offering; topic matches the cited book lecture. | see the classical mechanics book, Lecture 8 |
| Lecture 6 | Archived offering; topic matches the cited book lecture. | see the classical mechanics book, Lecture 8 |
| Lecture 7 | Archived offering; topic matches the cited book lecture. | see the classical mechanics book, Lecture 9 |
| Lecture 8 | Archived offering; topic matches the cited book lecture. | see the classical mechanics book, Lecture 11 |
| Lecture 9 | Archived offering; topic matches the cited book lecture. | see the classical mechanics book, Lecture 10 |

#### [Quantum Mechanics (Winter 2008)](https://theoreticalminimum.com/courses/quantum-mechanics/2008/winter)

10 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Course | Archived 10-lecture offering; lecture titles are not listed on the course page, only the course description (light quanta, uncertainty, Schrödinger equation). | see the quantum mechanics book<br>context: no lecture-level topics verifiable; mapped at course level only |

#### [Special Relativity and Electrodynamics (Spring 2008)](https://theoreticalminimum.com/courses/special-relativity-and-electrodynamics/2008/spring)

8 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | Inertial frames. | see the special relativity book, Lecture 1 |
| Lecture 2 | Least action. | see the classical mechanics book, Lecture 6 |
| Lecture 3 | Invariance of physical laws. | see the special relativity book, Lecture 7 |
| Lecture 4 | Lagrangian mechanics. | see the special relativity book, Lecture 3 |
| Lecture 5 | Conservation of charge and momentum. | see the special relativity book, Lecture 9 |
| Lecture 6 | A relativistic wave equation and its conservation laws. | upstream [PhyslibAlpha.ClassicalFieldTheory.KleinGordon.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalFieldTheory/KleinGordon/Basic.lean) |
| Lecture 7 | Gauge transformations. | see the special relativity book, Lecture 7 |
| Lecture 8 | Gauge theory. | upstream [Physlib.ClassicalFieldTheory.GaugeTheory.LocalGaugeData.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalFieldTheory/GaugeTheory/LocalGaugeData/Basic.lean) |

#### [General Relativity (Fall 2008)](https://theoreticalminimum.com/courses/general-relativity/2008/fall)

12 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | Newtonian gravity and equivalence. | see the general relativity book, Lecture 1 |
| Lecture 2 | Tidal forces and curvature. | atlas [Satisfies Jacobi Equation](../../blueprint/roadmap/Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/satisfies-jacobi-equation.md)<br>new [Geodesic deviation as tidal acceleration](../../blueprint/roadmap/Physics/physical-cosmology/general-relativity-foundations/geodesic-deviation-tidal-acceleration.md) |
| Lecture 3 | Tensors and the metric. | see the general relativity book, Lecture 2 |
| Lecture 4 | Tensor mechanics. | see the general relativity book, Lecture 2 |
| Lecture 5 | Covariant differentiation and geodesics. | see the general relativity book, Lectures 3-4 |
| Lecture 6 | Flat spacetime of special relativity. | see the special relativity book, Lecture 1 |
| Lecture 7 | The Riemann curvature tensor. | see the general relativity book, Lecture 3 |
| Lecture 8 | Equations of motion in curved space. | see the general relativity book, Lecture 4 |
| Lecture 9 | Newtonian approximation of gravitation. | see the general relativity book, Lecture 4 |
| Lecture 10 | Energy-momentum tensor and Einstein's equations. | see the general relativity book, Lecture 9 |
| Lecture 11 | Accelerated coordinates. | new [Rindler coordinates of a uniformly accelerated frame](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/rindler-coordinates-of-uniform-acceleration.md) |
| Lecture 12 | World lines and the Schwarzschild solution. | new [Schwarzschild metric](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/schwarzschild-metric.md) |

#### [Cosmology (Winter 2009)](https://theoreticalminimum.com/courses/cosmology/2009/winter)

8 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | Geometry of the expanding universe. | upstream [Physlib.Cosmology.FLRW.Distances](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/Distances.lean) (`comovingDistance`, `redshift`) |
| Lecture 2 | Newtonian and Friedmann–Robertson–Walker cosmology. | new [Newtonian derivation of the Friedmann equation](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/newtonian-derivation-of-the-friedmann-equation.md) |
| Lecture 3 | Large-scale structure. | context: observational |
| Lecture 4 | Cosmic microwave background radiation. | upstream [Physlib.QuantumMechanics.Blackbody.PlancksLaw](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Blackbody/PlancksLaw.lean) (`spectralRadiance`) |
| Lecture 5 | Spatial curvature of the universe. | upstream [Physlib.Cosmology.FLRW.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/Basic.lean) (`FLRW`) |
| Lecture 6 | The surface of last scattering. | context: observational; temperature scaling listed as a follow-up under the 2013 course |
| Lecture 7 | Cosmological inflation. | new [Slow-roll scalar field cosmology](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/slow-roll-scalar-field-cosmology.md) |
| Lecture 8 | The total density parameter. | new [Growth of the curvature density parameter](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/growth-of-the-curvature-density-parameter.md) |

#### [Statistical Mechanics (Spring 2009)](https://theoreticalminimum.com/courses/statistical-mechanics/2009/spring)

10 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | Information, energy, entropy and temperature. | see Statistical Mechanics (Spring 2013), lecture 1 |
| Lecture 2 | Mathematics of statistical mechanics. | see Statistical Mechanics (Spring 2013), lecture 3 |
| Lecture 3 | Boltzmann distribution and fluctuations. | see Statistical Mechanics (Spring 2013), lecture 4 |
| Lecture 4 | Helmholtz free energy and the partition function. | upstream [Physlib.StatisticalMechanics.CanonicalEnsemble.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/StatisticalMechanics/CanonicalEnsemble/Basic.lean) (`CanonicalEnsemble`) |
| Lecture 5 | Diatomic molecules and black-hole thermodynamics. | new [Bekenstein–Hawking entropy and the first law of black-hole mechanics](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/bekenstein-hawking-entropy-and-the-first-law.md) |
| Lecture 6 | The second law. | new [Liouville's theorem for Hamiltonian flows](../../blueprint/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md) |
| Lecture 7 | Harmonic oscillators and quantum states. | see Statistical Mechanics (Spring 2013), lecture 7 |
| Lecture 8 | Magnets. | see Statistical Mechanics (Spring 2013), lecture 9 |
| Lecture 9 | Phase transitions and the chemical potential. | upstream [PhyslibAlpha.CondensedMatter.QuasiLocal.Gibbs](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/CondensedMatter/QuasiLocal/Gibbs.lean) (`gibbsWeight`); grand-canonical Gibbs weights<br>new [Lattice gas and Ising model correspondence](../../blueprint/roadmap/StatisticalMechanics/spin-models/lattice-gas-ising-correspondence.md) |
| Lecture 10 | Thermal radiation and inflation. | upstream [Physlib.QuantumMechanics.Blackbody.PlancksLaw](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Blackbody/PlancksLaw.lean) (`spectralRadiance`)<br>new [Slow-roll scalar field cosmology](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/slow-roll-scalar-field-cosmology.md) |

### Supplemental courses

#### [Advanced Quantum Mechanics (Fall 2013)](https://theoreticalminimum.com/courses/advanced-quantum-mechanics/2013/fall)

10 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | Review and the role of symmetry. | see the quantum mechanics book |
| Lecture 2 | Symmetry groups and degeneracy. | upstream [PhyslibAlpha.QuantumMechanics.Hydrogen.Degeneracy](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/QuantumMechanics/Hydrogen/Degeneracy.lean)<br>upstream [PhyslibAlpha.QuantumMechanics.Hydrogen.PauliSpectrum](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/QuantumMechanics/Hydrogen/PauliSpectrum.lean) |
| Lecture 3 | Atomic orbits and oscillators. | upstream [Physlib.QuantumMechanics.Hydrogen.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Hydrogen/Basic.lean)<br>upstream [Physlib.QuantumMechanics.HarmonicOscillator.Eigenstates](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/HarmonicOscillator/Eigenstates.lean) |
| Lecture 4 | Spin. | upstream [PhyslibAlpha.QuantumMechanics.AngularMomentum.SpinHalf](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/QuantumMechanics/AngularMomentum/SpinHalf.lean)<br>upstream [PhyslibAlpha.QuantumMechanics.AngularMomentum.Addition](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/QuantumMechanics/AngularMomentum/Addition.lean) |
| Lecture 5 | Fermions: sign under rotation by 2π and under exchange. | follow-up: A spin-1/2 state changes sign under rotation by 2π: exp(-iπσ_n) = -1 for every unit n (under `Physics/quantum-field-theory/`) |
| Lecture 6 | Quantum field theory. | upstream [Physlib.QFT.PerturbationTheory.FieldSpecification.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QFT/PerturbationTheory/FieldSpecification/Basic.lean) |
| Lecture 7 | Quantum field theory continued. | context: expository continuation |
| Lecture 8 | Second quantization. | follow-up: Bosonic Fock space: canonical commutation relations and number-operator spectrum of a finite family of modes (under `Physics/quantum-field-theory/`) |
| Lecture 9 | The quantum-field Hamiltonian. | context: free-field Hamiltonian as a sum of oscillators; covered by the oscillator pages |
| Lecture 10 | Fermions and the Dirac equation. | upstream [Physlib.Relativity.Fermions.Dirac.GammaMatrices](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/Fermions/Dirac/GammaMatrices.lean) (`gammaMatrix`)<br>upstream [Physlib.Relativity.CliffordAlgebra](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/CliffordAlgebra.lean) |

#### [Higgs Boson (Summer 2012)](https://theoreticalminimum.com/courses/higgs-boson/2012/summer)

1 lecture listed.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | Single public lecture explaining the Higgs field after the 2012 discovery. | upstream [Physlib.Particles.StandardModel.HiggsBoson.Potential](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Particles/StandardModel/HiggsBoson/Potential.lean)<br>context: expository lecture |

#### [Quantum Entanglement (Fall 2006)](https://theoreticalminimum.com/courses/quantum-entanglement/2006/fall)

9 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Course | Nine untitled lectures on entanglement, Bell inequalities, quantum computing and the many-worlds view (course description only). | planned [Classical and entangled values of the CHSH game](../../blueprint/roadmap/QuantumInformation/quantum-foundations/the-chsh-game/classical-and-entangled-values-of-the-chsh-game.md)<br>planned [Quantum teleportation](../../blueprint/roadmap/QuantumInformation/quantum-foundations/quantum-teleportation.md)<br>context: lecture-level topics not verifiable from the course page |

#### [Relativity (Spring 2007)](https://theoreticalminimum.com/courses/relativity/2007/spring)

8 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Course | Eight untitled lectures, mostly special relativity with an introduction to general relativity (course description only). | see the special relativity book<br>see the general relativity book<br>context: lecture-level topics not verifiable from the course page |

#### [Particle Physics 1: Basic Concepts (Fall 2009)](https://theoreticalminimum.com/courses/particle-physics-1-basic-concepts/2009/fall)

10 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | Light, particles and quanta. | context: expository |
| Lecture 2 | Quantum field theory. | context: expository |
| Lecture 3 | Quantum fields and their particles. | upstream [Physlib.QFT.PerturbationTheory.FieldSpecification.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QFT/PerturbationTheory/FieldSpecification/Basic.lean) |
| Lecture 4 | More quantum field theory. | context: expository |
| Lecture 5 | Energy conservation, waves and fermions. | context: expository |
| Lecture 6 | The Dirac equation and Higgs particles. | upstream [Physlib.Relativity.Fermions.Dirac.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/Fermions/Dirac/Basic.lean) |
| Lecture 7 | Angular momentum. | upstream [PhyslibAlpha.QuantumMechanics.AngularMomentum.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/QuantumMechanics/AngularMomentum/Basic.lean) |
| Lecture 8 | Spin. | upstream [PhyslibAlpha.QuantumMechanics.AngularMomentum.SpinHalf](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/QuantumMechanics/AngularMomentum/SpinHalf.lean) |
| Lecture 9 | Equations of motion of particles and fields. | see the special relativity book, Lecture 5 |
| Lecture 10 | Field Lagrangians and path integrals. | context: path integrals are informal here |

#### [Particle Physics 2: Standard Model (Winter 2010)](https://theoreticalminimum.com/courses/particle-physics-2-standard-model/2010/winter)

10 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | Particles, fields and forces. | context: overview |
| Lecture 2 | Quantum chromodynamics. | upstream [Physlib.Particles.StandardModel.GaugeGroup.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Particles/StandardModel/GaugeGroup/Basic.lean) |
| Lecture 3 | Group theory, part 1. | upstream [PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.SU](https://github.com/leanprover-community/physlib/blob/044fec03c76fa14d51aa542517618eeb2151d4e4/PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/SU.lean) |
| Lecture 4 | Group theory, part 2. | upstream [PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.SU.GellMann](https://github.com/leanprover-community/physlib/blob/044fec03c76fa14d51aa542517618eeb2151d4e4/PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/SU/GellMann.lean) |
| Lecture 5 | Gauge fields and symmetry. | upstream [PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.GaugeBoson.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/GaugeBoson/Basic.lean) |
| Lecture 6 | The weak interaction. | upstream [Physlib.Particles.FlavorPhysics.CKMMatrix.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Particles/FlavorPhysics/CKMMatrix/Basic.lean) |
| Lecture 7 | Spontaneous symmetry breaking and Goldstone bosons. | follow-up: Goldstone modes of V(φ) = λ(\|φ\|^2 - v^2)^2 on C^n: the Hessian at a minimum has a (2n-1)-dimensional kernel (under `Physics/quantum-field-theory/`) |
| Lecture 8 | The Higgs field. | upstream [Physlib.Particles.StandardModel.HiggsBoson.Potential](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Particles/StandardModel/HiggsBoson/Potential.lean) |
| Lecture 9 | The Higgs field and fermion masses. | context: Yukawa couplings; no targeted statement |
| Lecture 10 | Renormalization and running couplings. | follow-up: One-loop running 1/α(μ) = 1/α(μ_0) - (b/2π) ln(μ/μ_0) as the solution of the one-loop beta function (under `Physics/quantum-field-theory/`) |

#### [Particle Physics 3: Supersymmetry and Grand Unification (Spring 2010)](https://theoreticalminimum.com/courses/particle-physics-3-supersymmetry-and-grand-unification/2010/spring)

10 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | Renormalization and dimensional analysis. | context: expository |
| Lecture 2 | Fermions and bosons. | context: expository |
| Lecture 3 | Propagators and mass renormalization. | context: perturbative heuristics |
| Lecture 4 | Symmetry and Grassmann numbers. | context: Grassmann algebra background |
| Lecture 5 | A first supersymmetric model. | follow-up: Supersymmetric quantum mechanics: H = {Q, Q†} is nonnegative and a zero-energy state is annihilated by Q and Q† (under `Physics/quantum-field-theory/`) |
| Lecture 6 | Supersymmetry building blocks. | upstream [Physlib.Particles.SuperSymmetry.SU5.Potential](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Particles/SuperSymmetry/SU5/Potential.lean) |
| Lecture 7 | Supersymmetric Lagrangians. | context: field-theory construction; no targeted statement |
| Lecture 8 | Supersymmetry in 3+1 dimensions. | context: expository |
| Lecture 9 | Supersymmetry breaking; grand unification. | upstream [Physlib.Particles.BeyondTheStandardModel.GeorgiGlashow.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Particles/BeyondTheStandardModel/GeorgiGlashow/Basic.lean) |
| Lecture 10 | SU(5) representations and proton decay. | upstream [Physlib.Particles.BeyondTheStandardModel.GeorgiGlashow.Basic](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Particles/BeyondTheStandardModel/GeorgiGlashow/Basic.lean) |

#### [String Theory (Fall 2010)](https://theoreticalminimum.com/courses/string-theory/2010/fall)

11 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | Historical origins of string theory. | context: history |
| Lecture 2 | Mathematics of string motion. | context: classical string; follow-up below |
| Lecture 3 | Energy spectrum of strings. | follow-up: Light-cone mass formula and level matching of the closed bosonic string (under `Physics/quantum-field-theory/`); input of the T-duality page |
| Lecture 4 | Closed strings and level matching. | new [T-duality of the compactified closed string spectrum](../../blueprint/roadmap/Physics/quantum-field-theory/t-duality-of-the-compactified-closed-string.md); uses level matching |
| Lecture 5 | Bosonic strings. | context: expository |
| Lecture 6 | Strings with spin. | context: expository |
| Lecture 7 | Fermionic strings and path integrals. | context: expository |
| Lecture 8 | Conformal maps and string scattering. | context: expository |
| Lecture 9 | Strings in compact dimensions. | new [T-duality of the compactified closed string spectrum](../../blueprint/roadmap/Physics/quantum-field-theory/t-duality-of-the-compactified-closed-string.md) |
| Lecture 10 | T-duality, D-branes and field theories on branes. | new [T-duality of the compactified closed string spectrum](../../blueprint/roadmap/Physics/quantum-field-theory/t-duality-of-the-compactified-closed-string.md) |
| Lecture 11 | Wrap-up. | context: summary |

#### [Cosmology and Black Holes (Winter 2011)](https://theoreticalminimum.com/courses/cosmology-and-black-holes/2011/winter)

8 lectures listed.

| Locator | Content | Where |
|---|---|---|
| Lecture 1 | Special relativity and string theory. | context: overview |
| Lecture 2 | Black holes. | new [Schwarzschild metric](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/schwarzschild-metric.md) |
| Lecture 3 | Black-hole horizons. | new [Regularity of the Euclidean Schwarzschild metric fixes its period](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/euclidean-schwarzschild-periodicity.md)<br>new [Rindler limit near the Schwarzschild horizon](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/rindler-limit-near-the-schwarzschild-horizon.md) |
| Lecture 4 | Black holes and light. | new [Photon sphere of a Schwarzschild black hole](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/photon-sphere-of-a-schwarzschild-black-hole.md) |
| Lecture 5 | Black-hole entropy. | new [Bekenstein–Hawking entropy and the first law of black-hole mechanics](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/bekenstein-hawking-entropy-and-the-first-law.md) |
| Lecture 6 | Black-hole entropy continued; radiation and evaporation. | new [Evaporation lifetime of a Schwarzschild black hole](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/evaporation-lifetime-of-a-black-hole.md)<br>new [Page's average entanglement entropy](../../blueprint/roadmap/QuantumInformation/quantum-states-distances-and-entropy/page-average-entanglement-entropy.md) |
| Lecture 7 | Horizons. | context: complementarity and horizon thermodynamics as research context |
| Lecture 8 | More on black holes and horizons. | context: holography as research context; no precise statement targeted |

## Pages added with this guide

- [Lagrangian and Hamiltonian of a charged particle in an electromagnetic field](../../blueprint/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/charged-particle-in-an-electromagnetic-field.md)
- [Liouville's theorem for Hamiltonian flows](../../blueprint/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md)
- [Reversible deterministic laws on a finite state space](../../blueprint/roadmap/Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/reversible-laws-on-finite-state-spaces.md)
- [Action of a free relativistic particle](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/action-of-a-free-relativistic-particle.md)
- [Rindler coordinates of a uniformly accelerated frame](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/rindler-coordinates-of-uniform-acceleration.md)
- [Bekenstein–Hawking entropy and the first law of black-hole mechanics](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/bekenstein-hawking-entropy-and-the-first-law.md)
- [Regularity of the Euclidean Schwarzschild metric fixes its period](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/euclidean-schwarzschild-periodicity.md)
- [Evaporation lifetime of a Schwarzschild black hole](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/evaporation-lifetime-of-a-black-hole.md)
- [Kruskal–Szekeres coordinates](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/kruskal-szekeres-coordinates.md)
- [Photon sphere of a Schwarzschild black hole](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/photon-sphere-of-a-schwarzschild-black-hole.md)
- [Rindler limit near the Schwarzschild horizon](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/rindler-limit-near-the-schwarzschild-horizon.md)
- [Schwarzschild metric](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/schwarzschild-metric.md)
- [E-folds of quadratic slow-roll inflation](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/e-folds-of-quadratic-slow-roll-inflation.md)
- [Freezing of superhorizon modes in de Sitter space](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/freezing-of-superhorizon-modes-in-de-sitter.md)
- [Growth of the curvature density parameter](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/growth-of-the-curvature-density-parameter.md)
- [Newtonian derivation of the Friedmann equation](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/newtonian-derivation-of-the-friedmann-equation.md)
- [Slow-roll scalar field cosmology](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/slow-roll-scalar-field-cosmology.md)
- [Contracted Bianchi identity and local stress-energy conservation](../../blueprint/roadmap/Physics/physical-cosmology/general-relativity-foundations/contracted-bianchi-conservation.md)
- [Einstein field equation with matter and cosmological constant](../../blueprint/roadmap/Physics/physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)
- [Geodesic deviation as tidal acceleration](../../blueprint/roadmap/Physics/physical-cosmology/general-relativity-foundations/geodesic-deviation-tidal-acceleration.md)
- [Proper time and freely falling test particles](../../blueprint/roadmap/Physics/physical-cosmology/general-relativity-foundations/geodesic-motion-proper-time.md)
- [Plane gravitational waves in linearized gravity](../../blueprint/roadmap/Physics/physical-cosmology/plane-gravitational-waves-in-linearized-gravity.md)
- [Dirac quantization of magnetic charge](../../blueprint/roadmap/Physics/quantum-field-theory/dirac-monopole-charge-quantization.md)
- [T-duality of the compactified closed string spectrum](../../blueprint/roadmap/Physics/quantum-field-theory/t-duality-of-the-compactified-closed-string.md)
- [Page's average entanglement entropy](../../blueprint/roadmap/QuantumInformation/quantum-states-distances-and-entropy/page-average-entanglement-entropy.md)
- [Transfer-matrix solution of the Ising chain](../../blueprint/roadmap/StatisticalMechanics/exact-solutions/transfer-matrix-solution-of-the-ising-chain.md)
- [Curie–Weiss mean-field magnet](../../blueprint/roadmap/StatisticalMechanics/spin-models/curie-weiss-mean-field-magnet.md)
- [Lattice gas and Ising model correspondence](../../blueprint/roadmap/StatisticalMechanics/spin-models/lattice-gas-ising-correspondence.md)

## Follow-up targets

- Noether's theorem for a Lagrangian invariant under a one-parameter group of coordinate transformations (folder `Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/`; from the classical mechanics book, Lecture 7).
- Poisson-bracket algebra {L_x, L_y} = L_z of angular momentum and precession of L under H = ω·L (folder `Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/`; from the classical mechanics book, Lecture 10).
- Bending of a light ray in a uniformly accelerated frame (equivalence-principle deflection) (folder `Physics/classical-mechanics/special-relativity/`; from the general relativity book, Lecture 1).
- Covariant Lorentz force m du^μ/dτ = e F^μ_ν u^ν from the action -m∫dτ + e∫A (folder `Physics/classical-mechanics/special-relativity/`; from the special relativity book, Lecture 6).
- Equations of motion of a relativistic point particle coupled to a scalar field (action -∫(m + gφ) dτ) (folder `Physics/classical-mechanics/special-relativity/`; from the special relativity book, Lecture 5).
- Relativistic velocity addition as additivity of rapidity under composition of collinear boosts (folder `Physics/classical-mechanics/special-relativity/`; from the special relativity book, Lecture 2).
- Newtonian limit: slow geodesics of g = η - 2Φ(dt^2 + dx^2) satisfy d^2x/dt^2 = -∇Φ to first order (folder `Physics/physical-cosmology/`; from the general relativity book, Lecture 4).
- Christoffel symbols and Ricci tensor of a static spherically symmetric Lorentzian metric ansatz (folder `Physics/physical-cosmology/black-holes/`; from the general relativity book, Lecture 3).
- Finite proper time of radial infall from rest at r_0 to r = 2M and to r = 0 (folder `Physics/physical-cosmology/black-holes/`; from the general relativity book, Lecture 7).
- Temperature of free-streaming blackbody radiation scales as 1/a in an FLRW background (folder `Physics/physical-cosmology/expanding-universe/`; from Cosmology (Winter 2013), lecture 7).
- A spin-1/2 state changes sign under rotation by 2π: exp(-iπσ_n) = -1 for every unit n (folder `Physics/quantum-field-theory/`; from Advanced Quantum Mechanics (Fall 2013), lecture 5).
- Bosonic Fock space: canonical commutation relations and number-operator spectrum of a finite family of modes (folder `Physics/quantum-field-theory/`; from Advanced Quantum Mechanics (Fall 2013), lecture 8).
- Gauge invariance of the coupling ∫J^μ A_μ for compactly supported variations holds if and only if ∂_μ J^μ = 0 (folder `Physics/quantum-field-theory/`; from the special relativity book, Lecture 7).
- Goldstone modes of V(φ) = λ(|φ|^2 - v^2)^2 on C^n: the Hessian at a minimum has a (2n-1)-dimensional kernel (folder `Physics/quantum-field-theory/`; from Particle Physics 2: Standard Model (Winter 2010), lecture 7).
- Light-cone mass formula and level matching of the closed bosonic string (folder `Physics/quantum-field-theory/`; from String Theory (Fall 2010), lecture 3).
- One-loop running 1/α(μ) = 1/α(μ_0) - (b/2π) ln(μ/μ_0) as the solution of the one-loop beta function (folder `Physics/quantum-field-theory/`; from Particle Physics 2: Standard Model (Winter 2010), lecture 10).
- Poynting's theorem: ∂_t u + ∇·S = -J·E for smooth solutions of Maxwell's equations (folder `Physics/quantum-field-theory/`; from the special relativity book, Lecture 11).
- Supersymmetric quantum mechanics: H = {Q, Q†} is nonnegative and a zero-energy state is annihilated by Q and Q† (folder `Physics/quantum-field-theory/`; from Particle Physics 3: Supersymmetry and Grand Unification (Spring 2010), lecture 5).
- Ehrenfest's theorem d<x>/dt = <p>/m, d<p>/dt = -<V'(x)> for Schwartz-class states (folder `Physics/quantum-mechanics/`; from the quantum mechanics book, Lecture 9).
- Every pure spin-1/2 state is the +1 eigenvector of σ·n for a unique unit vector n (Bloch-sphere bijection) (folder `Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/`; from the quantum mechanics book, Lecture 2).
- Precession of the spin expectation vector of a spin-1/2 in a uniform field (quantum Larmor theorem) (folder `Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/`; from the quantum mechanics book, Lecture 4).
- Mean energy of a classical and of a quantum harmonic oscillator in the canonical ensemble (k_B T versus ħω/(e^{βħω}-1)) (folder `Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/`; from Statistical Mechanics (Spring 2013), lecture 7).
- Second virial coefficient B_2(T) = -(1/2)∫(e^{-βu(r)} - 1) d^3r of a dilute classical gas with a pair potential (folder `Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/`; from Statistical Mechanics (Spring 2013), lecture 6).

## Limits

- Lecture-level topics of the three untitled offerings could not be checked, so they carry course-level dispositions only.
- The new fields `Physics/physical-cosmology/` and `Physics/quantum-field-theory/` are placed by their taxonomy entries; the general relativity pages rest on the four planned foundation pages, which still need Lorentzian prerequisites.
- Penrose-style conformal diagrams and other frontier material from the general relativity lectures are left to the pages that treat them; the black-hole pages here state the Schwarzschild geometry, its Euclidean regularity and its semiclassical thermodynamics as consequences of stated assumptions.
