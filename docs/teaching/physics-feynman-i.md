# Feynman Lectures on Physics, Volume I: crosswalk to the graph

This page maps every section of Volume I of *The Feynman Lectures on Physics* ([official online edition](https://www.feynmanlectures.caltech.edu/I_toc.html)) to mathematics stated in Lean, to planned roadmap pages, or to a named remaining target. Topics are paraphrased; locators follow the book's chapter-section numbering.

**Dispositions.** *Covered*: stated in Lean at the pinned commits, as definitions or proved results. *Planned*: a roadmap page states it precisely but no Lean declaration does yet (wanted statements count as planned). *Partial*: some of the section is covered and the remaining target is named. *New*: a planned page added for this volume. *Context*: narrative, history, philosophy or biology with no precise statement in scope.

**Evidence labels.** *Lean: proved theorem* and *Lean: definition* name the kind of the linked declaration; *Lean module* and *Mathlib module* point to a source file containing definitions and proved results; *upstream HEAD only* marks Physlib files newer than the pin, which do not count as coverage; *planned page* has no Lean link.

Physlib links point to commit `7d983883c51c` (upstream HEAD `044fec03c76f` where marked); Mathlib links to `fc4f59e577fe`.

| Disposition | Sections |
|---|---|
| covered | 113 |
| planned | 0 |
| partial | 68 |
| new | 71 |
| context | 38 |

290 sections in 52 chapters; 34 new planned pages (1 still to expand).

## Chapter 1

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_01.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 1-1 | Orientation: how the course approaches physics and the role of approximation in learning laws | context | context | None | Pedagogical preface; no formal content. |
| 1-2 | Atomic hypothesis: matter as atoms in perpetual motion; pressure and heat as molecular motion, qualitatively | science | partial | [wall-pressure-mul-volume.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/kinetic-theory-of-gases/wall-pressure-mul-volume.md) (Lean: proved theorem); [KineticTheory.lean](../../PhyslibExt/Chemistry/KineticTheory.lean) (Lean module); [PairPotentials.lean](../../PhyslibExt/CondensedMatter/Bonding/PairPotentials.lean) (Lean module) | Qualitative picture; the quantitative content (gas pressure, pair forces) is covered elsewhere; no precise statement for the atomic hypothesis itself. |
| 1-3 | Atomic processes: evaporation, dissolution and dynamic equilibrium described molecularly | science | partial | [boltzmann-prob.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/boltzmann-prob.md) (Lean: definition); [clausius-clapeyron-differential.md](../../blueprint/roadmap/EarthScience/not-yet-classified/integrated-clausius-clapeyron/clausius-clapeyron-differential.md) (Lean: proved theorem) | Molecular description of phase equilibrium is qualitative here; quantitative evaporation is treated in 40-3 and 42-1. |
| 1-4 | Chemical reactions and molecules as atomic rearrangements (descriptive chemistry) | context | context | [Balance.lean](../../PhyslibExt/Chemistry/Stoichiometry/Balance.lean) (Lean module) | Descriptive; belongs to Chemistry, which has stoichiometry pages. |

## Chapter 2

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_02.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 2-1 | What it means to understand nature: laws as rules of a game inferred from observation | philosophy | context | None | Philosophy of science; no formal content. |
| 2-2 | Survey of physics before 1920: mechanics, gravitation, electromagnetism and fields | history | context | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/Basic.lean) (Lean module); [MaxwellEquations.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/ThreeDimension/MaxwellEquations.lean) (Lean module) | Historical survey; the technical content is developed in later chapters. |
| 2-3 | Rise of quantum physics: uncertainty, discreteness and probability, qualitatively | history | context | [Uncertainty.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/Uncertainty.lean) (Lean module) | Historical and qualitative; quantitative content in chapters 37-38. |
| 2-4 | Inventory of nuclei and elementary particles as known around 1961 | context | context | None | Descriptive and dated particle catalog; out of scope for precise leaves. |

## Chapter 3

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_03.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 3-1 | Physics as the base of the other sciences (overview) | context | context | None | Survey. |
| 3-2 | Relation to chemistry: quantum chemistry and statistical mechanics, qualitatively | context | context | [boltzmann-prob.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/boltzmann-prob.md) (Lean: definition) | Survey; quantitative content belongs to Chemistry. |
| 3-3 | Relation to biology: molecular machinery of cells, qualitatively | context | context | None | Survey of biology; deliberately no leaves (outside physics scope). |
| 3-4 | Relation to astronomy: stellar energy and spectra, qualitatively | context | context | None | Survey. |
| 3-5 | Relation to geology: Earth processes, qualitatively | context | context | None | Survey; Earth Science subject covers the quantitative models. |
| 3-6 | Relation to psychology and neural science (survey) | context | context | None | Survey; outside physics. |
| 3-7 | Origins and evolution of the universe and of complexity (speculative remarks) | philosophy | context | None | Philosophical and cosmological remarks. |

## Chapter 4

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_04.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 4-1 | Energy as a conserved abstract quantity accounted in many forms | science | partial | [Energy.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HarmonicOscillator/Solution/Energy.lean) (Lean module); [oscillator-energy-const.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/energy-of-damped-and-undamped-oscillators/oscillator-energy-const.md) (Lean: proved theorem); [first-law.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/fundamental-relation-of-thermodynamics/first-law.md) (Lean: proved theorem) | Conservation is covered for specific systems; the general bookkeeping principle is context. |
| 4-2 | Gravitational potential energy mgh and the weight-lifting machine argument (virtual work) | science | covered | [virtual-work.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/constrained-two-link-pendulum/virtual-work.md) (Lean: definition); [conservative-force-work-eq-potential-dec.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/work-of-a-conservative-force/conservative-force-work-eq-potential-dec.md) (Lean: proved theorem); [ConservativeForceWork.lean](../../PhyslibExt/EarthScience/ConservativeForceWork.lean) (Lean module) | Covered via virtual work and work of a conservative force. |
| 4-3 | Kinetic energy mv^2/2 from energy conservation in free fall | science | covered | [has-deriv-at-kinetic-energy.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/kinetic-energy-and-power-of-a-force/has-deriv-at-kinetic-energy.md) (Lean: proved theorem); [const-force-work.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/kinetic-energy-and-power-of-a-force/const-force-work.md) (Lean: proved theorem) |  |
| 4-4 | Other forms of energy (elastic, thermal, chemical, nuclear, mass energy) catalogued | science | partial | [oscillator-energy-const.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/energy-of-damped-and-undamped-oscillators/oscillator-energy-const.md) (Lean: proved theorem); [relativistic-energy-and-momentum.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/relativistic-energy-and-momentum.md) (planned article in this PR) | Catalog; mass energy is a new leaf; others are context. |

## Chapter 5

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_05.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 5-1 | Operational meaning of motion, time and distance | philosophy | context | None | Measurement philosophy. |
| 5-2 | Time defined through periodic processes and clocks | science | partial | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Time/Basic.lean) (Lean module); [TimeUnit.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Time/TimeUnit.lean) (Lean module); [CaesiumClock.lean](https://github.com/leanprover-community/physlib/blob/044fec03c76fa14d51aa542517618eeb2151d4e4/PhyslibAlpha/SpaceAndTime/Time/CaesiumClock.lean) (Lean module, upstream HEAD only (after the Atlas pin)) | Time and time units are defined at the pin; a caesium-clock module exists only at upstream HEAD; the operational definition by periodic processes is context. |
| 5-3 | Very short time intervals and their measurement scales | science | partial | [TimeUnit.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Time/TimeUnit.lean) (Lean module) | Scale survey; units covered, measurement techniques are context. |
| 5-4 | Long times measured by radioactive decay (exponential law, half-life) | science | covered | [decay-half-life-unique.md](../../blueprint/roadmap/EarthScience/geochronology-and-stratigraphy/radioactive-decay-and-half-life/decay-half-life-unique.md) (Lean: proved theorem); [RadioactiveDecay.lean](../../PhyslibExt/EarthScience/RadioactiveDecay.lean) (Lean module) |  |
| 5-5 | Units and standards of time (second, atomic standard) | science | covered | [TimeUnit.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Time/TimeUnit.lean) (Lean module); [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Units/Basic.lean) (Lean module) |  |
| 5-6 | Large distances: triangulation, parallax and astronomical scales | science | partial | [LengthUnit.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Space/LengthUnit.lean) (Lean module) | Triangulation geometry is elementary; follow-up: a parallax-distance page in quantities-and-measurement. |
| 5-7 | Short distances: scattering and diffraction as rulers; standards of length | science | partial | [LengthUnit.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Space/LengthUnit.lean) (Lean module); [ReciprocalLattice.lean](../../PhyslibExt/CondensedMatter/Crystallography/ReciprocalLattice.lean) (Lean module) | Units covered; scattering metrology is context. |

## Chapter 6

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_06.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 6-1 | Probability as limiting relative frequency of independent trials | mathematics | covered | [binomial-distribution/](../../blueprint/roadmap/Probability/distributions/discrete/binomial-distribution/README.md) (topic folder with Lean-linked pages); [central-limit-theorems/](../../blueprint/roadmap/Probability/central-limit-theorems/README.md) (topic folder with Lean-linked pages) | Probability subject covers the mathematics. |
| 6-2 | Fluctuations: binomial counts and their sqrt(N) spread | mathematics | covered | [binomial-distribution/](../../blueprint/roadmap/Probability/distributions/discrete/binomial-distribution/README.md) (topic folder with Lean-linked pages) |  |
| 6-3 | Random walk: mean squared distance grows linearly with the number of steps | mathematics | covered | [random-walk-variance.md](../../blueprint/roadmap/Probability/random-walks/variance-of-a-random-walk/random-walk-variance.md) (Lean: proved theorem) |  |
| 6-4 | Probability densities and the Gaussian limit | mathematics | covered | [central-limit-theorems/](../../blueprint/roadmap/Probability/central-limit-theorems/README.md) (topic folder with Lean-linked pages); [Real.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Gaussian/Real.lean) (Mathlib module) |  |
| 6-5 | Uncertainty principle as a statement about spreads of position and momentum | science | covered | [Uncertainty.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/Uncertainty.lean) (Lean module); [Gaussians.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/HilbertSpaces/OneDimension/Gaussians.lean) (Lean module) | Robertson inequality is formalised upstream. |

## Chapter 7

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_07.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 7-1 | Historical account of planetary motion from Ptolemy to Copernicus and Brahe | history | context | None | History. |
| 7-2 | Kepler's three laws of planetary motion | science | covered | [KeplerClock.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/Hohmann/Dynamics/KeplerClock.lean) (Lean module); [VisViva.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/OrbitalMechanics/VisViva.lean) (Lean module); [kepler-third-law.md](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/kepler-s-third-law-for-circular-orbits/kepler-third-law.md) (Lean: proved theorem); [eccentricity-vector.md](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/eccentricity-vector.md) (Lean: definition) |  |
| 7-3 | Development of dynamics from Galileo to Newton (inertia, falling bodies) | history | context | None | History. |
| 7-4 | Newton's inverse-square law of gravitation and the motion of the Moon | science | covered | [inverse-square-field.md](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/lipschitz-bounds-for-the-inverse-square-field/inverse-square-field.md) (Lean: definition); [has-gradient-at-point-mass-potential.md](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/has-gradient-at-point-mass-potential.md) (Lean: proved theorem); [NewtonianGravity.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/NewtonianGravity.lean) (Lean module) |  |
| 7-5 | Universal gravitation: tides, binary stars, galaxies (qualitative applications) | science | partial | [NewtonianGravity.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/NewtonianGravity.lean) (Lean module); [has-gradient-at-point-mass-potential.md](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/has-gradient-at-point-mass-potential.md) (Lean: proved theorem) | Tidal forces not stated precisely; follow-up: a tidal acceleration page (gradient of the point-mass field). |
| 7-6 | Cavendish torsion-balance measurement of G | science | partial | [Constants.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Units/Constants.lean) (Lean module) | Measurement principle not stated; follow-up: torsion-pendulum determination of G as a page in quantities-and-measurement. |
| 7-7 | What gravity is: discussion of mechanisms and the status of laws | philosophy | context | None | Philosophical. |
| 7-8 | Gravity and relativity: equivalence principle and light bending, qualitatively | science | partial | [relativistic-energy-and-momentum.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/relativistic-energy-and-momentum.md) (planned article in this PR) | Qualitative; general relativity is out of Vol. I's quantitative scope. |

## Chapter 8

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_08.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 8-1 | Describing motion by position as a function of time | science | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/PointParticle/Basic.lean) (Lean module); [Derivatives.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Time/Derivatives.lean) (Lean module) |  |
| 8-2 | Average speed and the limiting process | mathematics | covered | [Basic.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean) (Mathlib module) |  |
| 8-3 | Speed as the derivative of position | mathematics | covered | [Basic.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean) (Mathlib module); [Derivatives.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Time/Derivatives.lean) (Lean module) |  |
| 8-4 | Distance as the integral of speed | mathematics | covered | [FundThmCalculus.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean) (Mathlib module) |  |
| 8-5 | Acceleration as the second derivative; uniform acceleration | mathematics | covered | [Basic.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean) (Mathlib module); [const-force-work.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/kinetic-energy-and-power-of-a-force/const-force-work.md) (Lean: proved theorem) |  |

## Chapter 9

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_09.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 9-1 | Newton's second law: force as rate of change of momentum | science | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/Basic.lean) (Lean module); [Force.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Force.lean) (Lean module) |  |
| 9-2 | Velocity as a vector; speed versus velocity | science | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Space/Basic.lean) (Lean module) |  |
| 9-3 | Resolving position, velocity, acceleration and force into Cartesian components | mathematics | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Space/Basic.lean) (Lean module); [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/Basic.lean) (Lean module) |  |
| 9-4 | What a force is: the second law as a program needing force laws | science | partial | [Force.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Force.lean) (Lean module) | Partly philosophical; force laws covered case by case. |
| 9-5 | Meaning of the dynamical equations: determinism from initial conditions | science | partial | [PicardLindelof.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/PicardLindelof.lean) (Mathlib module); [InitialData.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HarmonicOscillator/Solution/InitialData.lean) (Lean module) | Uniqueness covered mathematically; interpretive remarks are context. |
| 9-6 | Numerical solution of the equations of motion by half steps | mathematics | new | [leapfrog-scheme-for-the-harmonic-oscillator.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/numerical-integration-of-newtons-equations/leapfrog-scheme-for-the-harmonic-oscillator.md) (planned article in this PR) | The leaf is the numerical dispersion (phase advance) result; the conserved quadratic and stability of the same scheme belong to a separately planned Störmer–Verlet page. |
| 9-7 | Step-by-step integration of planetary orbits | mathematics | new | [leapfrog-scheme-for-the-harmonic-oscillator.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/numerical-integration-of-newtons-equations/leapfrog-scheme-for-the-harmonic-oscillator.md) (planned article in this PR) | Leaf covers the linear oscillator; follow-up: global error bounds for the Kepler problem. |

## Chapter 10

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_10.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 10-1 | Newton's third law and the internal forces of a system | science | partial | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/Basic.lean) (Lean module); [CenterOfMass.lean](https://github.com/leanprover-community/physlib/blob/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/CenterOfMass.lean) (Lean module, upstream HEAD only (after the Atlas pin)) | At the pin: definitions only; upstream Physlib HEAD (after the Atlas pin) adds momentum-conservation and centre-of-mass motion theorems for particle systems; at the pin only the system momentum and internal-force definitions exist. |
| 10-2 | Conservation of total momentum for an isolated system | science | partial | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/Basic.lean) (Lean module); [CenterOfMass.lean](https://github.com/leanprover-community/physlib/blob/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/CenterOfMass.lean) (Lean module, upstream HEAD only (after the Atlas pin)); [impact-energy-loss.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/impacts-restitution-and-the-bouncing-ball/impact-energy-loss.md) (Lean: proved theorem) | Two-body impacts conserve momentum on the graph; upstream Physlib HEAD (after the Atlas pin) adds momentum-conservation and centre-of-mass motion theorems for particle systems; at the pin only the system momentum and internal-force definitions exist. |
| 10-3 | Momentum conservation in collisions; elastic and inelastic examples | science | covered | [impact-velocity.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/impacts-restitution-and-the-bouncing-ball/impact-velocity.md) (Lean: definition); [impact-energy-loss.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/impacts-restitution-and-the-bouncing-ball/impact-energy-loss.md) (Lean: proved theorem) |  |
| 10-4 | Momentum and energy in elastic collisions; centre-of-mass frame | science | covered | [impact-energy-loss.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/impacts-restitution-and-the-bouncing-ball/impact-energy-loss.md) (Lean: proved theorem); [impact-velocity.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/impacts-restitution-and-the-bouncing-ball/impact-velocity.md) (Lean: definition) |  |
| 10-5 | Relativistic momentum p = gamma m v | science | new | [relativistic-energy-and-momentum.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/relativistic-energy-and-momentum.md) (planned article in this PR) |  |

## Chapter 11

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_11.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 11-1 | Symmetry in physics: invariance of laws under operations | philosophy | context | None | Conceptual introduction. |
| 11-2 | Translation invariance of physical laws | science | covered | [Translations.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Space/Translations.lean) (Lean module); [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/GalileanGroup/Basic.lean) (Lean module) |  |
| 11-3 | Rotation invariance and the transformation of coordinates | science | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Space/EuclideanGroup/Basic.lean) (Lean module) |  |
| 11-4 | Vectors as quantities transforming like displacements | mathematics | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Space/Basic.lean) (Lean module); [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Space/EuclideanGroup/Basic.lean) (Lean module) |  |
| 11-5 | Vector algebra: addition and scalar multiplication | mathematics | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Space/Basic.lean) (Lean module) |  |
| 11-6 | Second law written as a vector equation, valid in any rotated frame | science | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/Basic.lean) (Lean module) |  |
| 11-7 | Scalar product and its rotational invariance | mathematics | covered | [Basic.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Basic.lean) (Mathlib module) |  |

## Chapter 12

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_12.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 12-1 | What a force is: force laws versus definitions | science | partial | [Force.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Force.lean) (Lean module) | Conceptual; no precise residual. |
| 12-2 | Friction: dry friction laws and their limitations | science | partial | [friction-cone.md](../../blueprint/roadmap/Physics/not-yet-classified/part-02/contact-and-lubrication/friction-cone.md) (Lean: definition) | Friction cone covered; follow-up: Coulomb static versus kinetic friction model as a page. |
| 12-3 | Molecular forces: repulsive core and attractive tail | science | covered | [PairPotentials.lean](../../PhyslibExt/CondensedMatter/Bonding/PairPotentials.lean) (Lean module) |  |
| 12-4 | Fundamental forces and fields: gravity, electricity, the electric field | science | covered | [has-gradient-at-point-mass-potential.md](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/has-gradient-at-point-mass-potential.md) (Lean: proved theorem); [ElectricField.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Kinematics/ElectricField.lean) (Lean module); [ThreeDimension.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/PointParticle/ThreeDimension.lean) (Lean module) |  |
| 12-5 | Pseudo forces in accelerated and rotating frames | science | covered | [rotating-acceleration-decomposition.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/rotating-acceleration-decomposition.md) (Lean: proved theorem); [RotatingFrames.lean](../../PhyslibExt/EarthScience/RotatingFrames.lean) (Lean module) |  |
| 12-6 | Nuclear forces (descriptive) | science | partial | None | Descriptive and dated; no leaf. |

## Chapter 13

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_13.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 13-1 | Energy conservation for a falling body | science | covered | [conservative-force-work-eq-potential-dec.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/work-of-a-conservative-force/conservative-force-work-eq-potential-dec.md) (Lean: proved theorem); [const-force-work.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/kinetic-energy-and-power-of-a-force/const-force-work.md) (Lean: proved theorem) |  |
| 13-2 | Work done by gravity is path independent | science | covered | [conservative-force-work-eq-potential-dec.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/work-of-a-conservative-force/conservative-force-work-eq-potential-dec.md) (Lean: proved theorem); [inverse-square-work.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/kinetic-energy-and-power-of-a-force/inverse-square-work.md) (Lean: proved theorem) |  |
| 13-3 | Summation of energy for several bodies and the gravitational potential | science | covered | [has-gradient-at-point-mass-potential.md](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/has-gradient-at-point-mass-potential.md) (Lean: proved theorem); [GravityPotential.lean](../../PhyslibExt/EarthScience/GravityPotential.lean) (Lean module) |  |
| 13-4 | Gravitational field of large objects: sheets and spherical shells | science | new | [shell-theorem.md](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md) (planned article in this PR) | Infinite plane sheet field is a follow-up. |

## Chapter 14

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_14.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 14-1 | Work as the line integral of force | science | covered | [const-force-work.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/kinetic-energy-and-power-of-a-force/const-force-work.md) (Lean: proved theorem); [conservative-force-work-eq-potential-dec.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/work-of-a-conservative-force/conservative-force-work-eq-potential-dec.md) (Lean: proved theorem) |  |
| 14-2 | Constrained motion: forces of constraint do no work | science | covered | [virtual-work-rod-reaction-eq-zero.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/constrained-two-link-pendulum/virtual-work-rod-reaction-eq-zero.md) (Lean: proved theorem); [virtual-work.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/constrained-two-link-pendulum/virtual-work.md) (Lean: definition) |  |
| 14-3 | Conservative forces and potential energy | science | covered | [conservative-force-work-eq-potential-dec.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/work-of-a-conservative-force/conservative-force-work-eq-potential-dec.md) (Lean: proved theorem); [ConservativeForceWork.lean](../../PhyslibExt/EarthScience/ConservativeForceWork.lean) (Lean module) |  |
| 14-4 | Nonconservative forces and dissipation | science | partial | [damped-oscillator-energy-antitone.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/energy-of-damped-and-undamped-oscillators/damped-oscillator-energy-antitone.md) (Lean: proved theorem) | Dissipation covered in oscillators; general statement is context. |
| 14-5 | Potentials and fields: force as minus the gradient | science | covered | [has-gradient-at-point-mass-potential.md](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/has-gradient-at-point-mass-potential.md) (Lean: proved theorem); [GravityPotential.lean](../../PhyslibExt/EarthScience/GravityPotential.lean) (Lean module) |  |

## Chapter 15

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_15.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 15-1 | Principle of relativity: laws identical in all inertial frames | science | partial | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/GalileanGroup/Basic.lean) (Lean module); [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/LorentzGroup/Basic.lean) (Lean module) | Group structure covered; the principle itself is context. |
| 15-2 | Lorentz transformation of coordinates | science | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/LorentzGroup/Boosts/Basic.lean) (Lean module); [Boosts.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/SpaceTime/Boosts.lean) (Lean module) | Boost matrices and the Lorentz factor (with its rapidity form) are defined at the pin; the coordinate consequences are new leaves (15-4 to 15-6, 16-3). |
| 15-3 | Michelson-Morley experiment and its null result | history | context | [time-dilation-length-contraction-and-simultaneity.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/time-dilation-length-contraction-and-simultaneity.md) (planned article in this PR) | Historical experiment; arm-length analysis could be a follow-up exercise page. |
| 15-4 | Transformation of time: moving clocks run slow | science | new | [time-dilation-length-contraction-and-simultaneity.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/time-dilation-length-contraction-and-simultaneity.md) (planned article in this PR); [ProperTime.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/Special/ProperTime.lean) (Lean module) | Proper time exists upstream; the leaf adds the frame comparison. |
| 15-5 | Lorentz contraction of moving rods | science | new | [time-dilation-length-contraction-and-simultaneity.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/time-dilation-length-contraction-and-simultaneity.md) (planned article in this PR) |  |
| 15-6 | Relativity of simultaneity | science | new | [time-dilation-length-contraction-and-simultaneity.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/time-dilation-length-contraction-and-simultaneity.md) (planned article in this PR) |  |
| 15-7 | Four-vectors and the invariant interval | science | covered | [MinkowskiProduct.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/Tensors/RealTensor/Vector/MinkowskiProduct.lean) (Lean module); [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/Tensors/RealTensor/Velocity/Basic.lean) (Lean module) |  |
| 15-8 | Relativistic dynamics: momentum and force at high speed | science | new | [relativistic-energy-and-momentum.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/relativistic-energy-and-momentum.md) (planned article in this PR) |  |
| 15-9 | Rest energy E = mc^2 and mass change accompanying energy change | science | new | [relativistic-energy-and-momentum.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/relativistic-energy-and-momentum.md) (planned article in this PR); [rest-mass-in-a-perfectly-inelastic-collision.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/rest-mass-in-a-perfectly-inelastic-collision.md) (planned article in this PR) |  |

## Chapter 16

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_16.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 16-1 | Relativity and the philosophers: meaning of relativity of motion | philosophy | context | None | Philosophy. |
| 16-2 | Twin paradox: proper time along different worldlines | science | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/Special/TwinParadox/Basic.lean) (Lean module); [ProperTime.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/Special/ProperTime.lean) (Lean module) |  |
| 16-3 | Composition law for velocities under a boost, collinear and transverse | science | new | [relativistic-velocity-addition.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/relativistic-velocity-addition.md) (planned article in this PR) |  |
| 16-4 | Relativistic mass and the sticking collision | science | new | [rest-mass-in-a-perfectly-inelastic-collision.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/rest-mass-in-a-perfectly-inelastic-collision.md) (planned article in this PR); [relativistic-energy-and-momentum.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/relativistic-energy-and-momentum.md) (planned article in this PR) |  |
| 16-5 | Relativistic energy and its low-speed expansion | science | new | [relativistic-energy-and-momentum.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/relativistic-energy-and-momentum.md) (planned article in this PR) |  |

## Chapter 17

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_17.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 17-1 | Geometry of space-time and Lorentz transformations as rotations | science | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/LorentzGroup/Basic.lean) (Lean module); [MinkowskiProduct.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/Tensors/RealTensor/Vector/MinkowskiProduct.lean) (Lean module) |  |
| 17-2 | Space-time intervals: timelike, lightlike, spacelike | science | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/Causality/Basic.lean) (Lean module); [TimeLike.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/Causality/TimeLike.lean) (Lean module) |  |
| 17-3 | Past, present and future: the light cone | science | covered | [LightCone.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/Relativity/Causality/LightCone.lean) (Lean module); [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/Causality/Basic.lean) (Lean module) |  |
| 17-4 | Four-vectors: energy-momentum as a four-vector | science | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/Tensors/RealTensor/Velocity/Basic.lean) (Lean module); [relativistic-energy-and-momentum.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/relativistic-energy-and-momentum.md) (planned article in this PR) |  |
| 17-5 | Four-vector algebra and the Minkowski product | mathematics | covered | [MinkowskiProduct.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/Tensors/RealTensor/Vector/MinkowskiProduct.lean) (Lean module) |  |

## Chapter 18

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_18.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 18-1 | Centre of mass and its motion under external forces | science | partial | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/RigidBody/Basic.lean) (Lean module); [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/Basic.lean) (Lean module); [CenterOfMass.lean](https://github.com/leanprover-community/physlib/blob/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/CenterOfMass.lean) (Lean module, upstream HEAD only (after the Atlas pin)) | Centre of mass of a mass distribution is defined at the pin; upstream Physlib HEAD (after the Atlas pin) adds momentum-conservation and centre-of-mass motion theorems for particle systems; at the pin only the system momentum and internal-force definitions exist. |
| 18-2 | Rotation of a rigid body about a fixed axis | science | covered | [fixed-axis-motion.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/fixed-axis-motion.md) (Lean: definition); [Motion.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/RigidBody/Motion.lean) (Lean module) |  |
| 18-3 | Angular momentum of a particle and torque | science | covered | [com-angular-momentum.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/com-angular-momentum.md) (Lean: definition); [AngularMomentum.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/CentralForce/AngularMomentum.lean) (Lean module); [moment-about.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/statics-of-force-systems/moment-about.md) (Lean: definition) |  |
| 18-4 | Angular momentum is constant when the external torque vanishes | science | covered | [ConservedQuantities.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/CentralForce/ConservedQuantities.lean) (Lean module); [AngularMomentum.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/RigidBody/AngularMomentum.lean) (Lean module) |  |

## Chapter 19

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_19.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 19-1 | Properties of the centre of mass: total momentum and external force | science | partial | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/RigidBody/Basic.lean) (Lean module); [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/Basic.lean) (Lean module); [CenterOfMass.lean](https://github.com/leanprover-community/physlib/blob/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/CenterOfMass.lean) (Lean module, upstream HEAD only (after the Atlas pin)) | upstream Physlib HEAD (after the Atlas pin) adds momentum-conservation and centre-of-mass motion theorems for particle systems; at the pin only the system momentum and internal-force definitions exist. |
| 19-2 | Locating the centre of mass by symmetry and integration | mathematics | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/RigidBody/Basic.lean) (Lean module) |  |
| 19-3 | Moments of inertia: parallel and perpendicular axes | science | new | [inertia-tensor-about-mul-vec-eq-add-orbi.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/inertia-tensor-about-mul-vec-eq-add-orbi.md) (Lean: proved theorem); [perpendicular-axis-theorem.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/moments-of-inertia-and-rolling/perpendicular-axis-theorem.md) (planned article in this PR) | Parallel axis already covered; perpendicular axis is new. |
| 19-4 | Rotational kinetic energy and rolling | science | new | [KineticEnergy.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/RigidBody/KineticEnergy.lean) (Lean module); [rolling-without-slipping-down-an-incline.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/moments-of-inertia-and-rolling/rolling-without-slipping-down-an-incline.md) (planned article in this PR) |  |

## Chapter 20

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_20.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 20-1 | Torque as a vector in three dimensions | science | covered | [moment-about.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/statics-of-force-systems/moment-about.md) (Lean: definition); [CrossProduct.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/CrossProduct.lean) (Mathlib module) |  |
| 20-2 | Rotation equations written with cross products | science | covered | [CrossProduct.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/CrossProduct.lean) (Mathlib module); [CrossProduct.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Space/CrossProduct.lean) (Lean module); [com-angular-momentum.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/com-angular-momentum.md) (Lean: definition) |  |
| 20-3 | The gyroscope and precession | science | covered | [axisymmetric-precession-rate.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/axisymmetric-precession-rate.md) (Lean: definition) |  |
| 20-4 | Angular momentum of a solid body and the inertia tensor | science | covered | [AngularMomentum.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/RigidBody/AngularMomentum.lean) (Lean module); [inertia-tensor-about-mul-vec-eq-add-orbi.md](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/inertia-tensor-about-mul-vec-eq-add-orbi.md) (Lean: proved theorem) |  |

## Chapter 21

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_21.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 21-1 | Linear differential equations with constant coefficients | mathematics | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HarmonicOscillator/Solution/Basic.lean) (Lean module); [Gronwall.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/Gronwall.lean) (Mathlib module) |  |
| 21-2 | Harmonic oscillator x'' = -omega^2 x | science | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HarmonicOscillator/Basic.lean) (Lean module); [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HarmonicOscillator/Solution/Basic.lean) (Lean module) |  |
| 21-3 | Harmonic motion as projection of uniform circular motion | science | covered | [Trajectory.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HarmonicOscillator/Geometric/Trajectory.lean) (Lean module); [AmplitudePhase.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HarmonicOscillator/Solution/AmplitudePhase.lean) (Lean module) |  |
| 21-4 | Initial conditions fix amplitude and phase | science | covered | [InitialData.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HarmonicOscillator/Solution/InitialData.lean) (Lean module); [Uniqueness.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HarmonicOscillator/Solution/Uniqueness.lean) (Lean module) |  |
| 21-5 | Forced oscillations without damping | science | covered | [forced-response.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/forced-response.md) (Lean: definition); [resonant-response.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/resonant-response.md) (Lean: definition) |  |

## Chapter 22

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_22.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 22-1 | Addition and multiplication of integers from counting | mathematics | covered | [Basic.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Complex/Basic.lean) (Mathlib module) | Foundational arithmetic, available in Mathlib. |
| 22-2 | Inverse operations: subtraction, division, roots, logarithms | mathematics | covered | [Basic.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean) (Mathlib module); [Real.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean) (Mathlib module) |  |
| 22-3 | Abstraction and generalisation to rationals, reals and powers | mathematics | covered | [Real.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean) (Mathlib module) |  |
| 22-4 | Rational approximation of irrationals and successive refinement | mathematics | covered | [Irrational.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Real/Irrational.lean) (Mathlib module); [Basic.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/ContinuedFractions/Basic.lean) (Mathlib module) |  |
| 22-5 | Extending the number system by i with i^2 = -1 | mathematics | covered | [Basic.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Complex/Basic.lean) (Mathlib module) |  |
| 22-6 | Imaginary exponents and Euler's formula | mathematics | covered | [Exp.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Exp.lean) (Mathlib module) |  |

## Chapter 23

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_23.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 23-1 | Complex representation of harmonic motion | science | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HarmonicOscillator/Solution/Basic.lean) (Lean module); [phasor-element-laws.md](../../blueprint/roadmap/Physics/not-yet-classified/part-06/phasor-element-laws/phasor-element-laws.md) (Lean: proved theorem) |  |
| 23-2 | Forced oscillator with damping: response and absorbed power | science | new | [damped-oscillator-amplitude.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/damped-oscillator-amplitude.md) (Lean: proved theorem); [half-power-width-of-a-driven-oscillator.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/half-power-width-of-a-driven-oscillator.md) (planned article in this PR) |  |
| 23-3 | Electrical resonance in an LCR circuit | science | partial | [phasor-element-laws.md](../../blueprint/roadmap/Physics/not-yet-classified/part-06/phasor-element-laws/phasor-element-laws.md) (Lean: proved theorem); [PhasorElementLaws.lean](../../PhyslibExt/Circuits/PhasorElementLaws.lean) (Lean module) | Phasor element laws covered; follow-up: series LCR resonance and its Q as a page in the circuits area. |
| 23-4 | Resonance in nature: width, Q and line shapes | science | new | [half-power-width-of-a-driven-oscillator.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/half-power-width-of-a-driven-oscillator.md) (planned article in this PR) |  |

## Chapter 24

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_24.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 24-1 | Energy of an oscillator and its dissipation | science | new | [oscillator-energy-const.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/energy-of-damped-and-undamped-oscillators/oscillator-energy-const.md) (Lean: proved theorem); [damped-oscillator-energy-antitone.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/energy-of-damped-and-undamped-oscillators/damped-oscillator-energy-antitone.md) (Lean: proved theorem); [half-power-width-of-a-driven-oscillator.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/half-power-width-of-a-driven-oscillator.md) (planned article in this PR) |  |
| 24-2 | Damped oscillations: underdamped, critical, overdamped | science | covered | [Solution.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/DampedHarmonicOscillator/Solution.lean) (Lean module); [DampedOscillator.lean](../../PhyslibExt/EarthScience/DampedOscillator.lean) (Lean module) |  |
| 24-3 | Electrical transients in RC and LCR circuits | science | partial | [phasor-element-laws.md](../../blueprint/roadmap/Physics/not-yet-classified/part-06/phasor-element-laws/phasor-element-laws.md) (Lean: proved theorem) | Follow-up: transient solution of the series LCR circuit as a page (same mathematics as the damped oscillator). |

## Chapter 25

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_25.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 25-1 | Linear operators and linear differential equations | mathematics | covered | [Solution.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/DampedHarmonicOscillator/Solution.lean) (Lean module); [Gronwall.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/Gronwall.lean) (Mathlib module) |  |
| 25-2 | Sums of solutions of a linear equation are solutions | mathematics | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HarmonicOscillator/Solution/Basic.lean) (Lean module); [forced-response.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/forced-response.md) (Lean: definition) |  |
| 25-3 | Oscillations of linear systems and normal modes | science | covered | [two-mass-modal-basis.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/two-mass-modal-basis.md) (Lean: proved theorem); [LinearTriatomic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Vibrations/LinearTriatomic.lean) (Lean module) |  |
| 25-4 | Analogies between mechanical and electrical systems | science | partial | [phasor-element-laws.md](../../blueprint/roadmap/Physics/not-yet-classified/part-06/phasor-element-laws/phasor-element-laws.md) (Lean: proved theorem); [forced-response.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/forced-response.md) (Lean: definition) | Analogy table is context; covered pieces on both sides. |
| 25-5 | Combining impedances in series and in parallel | science | covered | [phasor-element-laws.md](../../blueprint/roadmap/Physics/not-yet-classified/part-06/phasor-element-laws/phasor-element-laws.md) (Lean: proved theorem); [TheveninNortonPort.lean](../../PhyslibExt/Circuits/TheveninNortonPort.lean) (Lean module) |  |

## Chapter 26

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_26.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 26-1 | Nature of light and the scope of geometrical optics | science | partial | [Wavelength.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Optics/Wavelength.lean) (Lean module); [Frequency.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Optics/Frequency.lean) (Lean module) | Survey. |
| 26-2 | Laws of reflection and refraction | science | covered | [snell-from-stationary.md](../../blueprint/roadmap/EarthScience/solid-earth-geophysics/seismic-travel-times-and-snell-s-law/snell-from-stationary.md) (Lean: proved theorem); [SeismicRays.lean](../../PhyslibExt/EarthScience/SeismicRays.lean) (Lean module) | Snell's law covered through the travel-time page. |
| 26-3 | Light paths make the travel time stationary (least-time principle) | science | covered | [snell-from-stationary.md](../../blueprint/roadmap/EarthScience/solid-earth-geophysics/seismic-travel-times-and-snell-s-law/snell-from-stationary.md) (Lean: proved theorem) |  |
| 26-4 | Applications of Fermat's principle: mirrors and focusing | science | new | [paraxial-refraction-at-a-spherical-surface.md](../../blueprint/roadmap/Physics/waves-and-acoustics/geometrical-optics/paraxial-refraction-at-a-spherical-surface.md) (planned article in this PR) | Parabolic-mirror focusing is a follow-up. |
| 26-5 | Precise statement: stationary rather than least time | science | partial | [snell-from-stationary.md](../../blueprint/roadmap/EarthScience/solid-earth-geophysics/seismic-travel-times-and-snell-s-law/snell-from-stationary.md) (Lean: proved theorem) | Covered for a planar interface; follow-up: stationarity for general media (eikonal). |
| 26-6 | Why Fermat's principle works: interference of neighbouring paths | science | partial | [intensity-of-n-equally-spaced-coherent-sources.md](../../blueprint/roadmap/Physics/waves-and-acoustics/interference-and-diffraction/intensity-of-n-equally-spaced-coherent-sources.md) (planned article in this PR) | Qualitative link to wave optics; precise stationary-phase statement is a follow-up. |

## Chapter 27

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_27.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 27-1 | Geometrical optics as the short-wavelength limit (overview) | context | context | [paraxial-refraction-at-a-spherical-surface.md](../../blueprint/roadmap/Physics/waves-and-acoustics/geometrical-optics/paraxial-refraction-at-a-spherical-surface.md) (planned article in this PR) | Overview. |
| 27-2 | Focal length of a single spherical refracting surface | science | new | [paraxial-refraction-at-a-spherical-surface.md](../../blueprint/roadmap/Physics/waves-and-acoustics/geometrical-optics/paraxial-refraction-at-a-spherical-surface.md) (planned article in this PR) |  |
| 27-3 | Focal length of a thin lens (lensmaker's formula) | science | new | [thin-lens-equation.md](../../blueprint/roadmap/Physics/waves-and-acoustics/geometrical-optics/thin-lens-equation.md) (planned article in this PR) |  |
| 27-4 | Transverse magnification of an image | science | new | [paraxial-refraction-at-a-spherical-surface.md](../../blueprint/roadmap/Physics/waves-and-acoustics/geometrical-optics/paraxial-refraction-at-a-spherical-surface.md) (planned article in this PR); [thin-lens-equation.md](../../blueprint/roadmap/Physics/waves-and-acoustics/geometrical-optics/thin-lens-equation.md) (planned article in this PR) |  |
| 27-5 | Compound lenses and combined powers | science | new | [thin-lens-equation.md](../../blueprint/roadmap/Physics/waves-and-acoustics/geometrical-optics/thin-lens-equation.md) (planned article in this PR) |  |
| 27-6 | Aberrations of real lenses | science | partial | [paraxial-refraction-at-a-spherical-surface.md](../../blueprint/roadmap/Physics/waves-and-acoustics/geometrical-optics/paraxial-refraction-at-a-spherical-surface.md) (planned article in this PR) | Leaf isolates the paraxial limit; follow-up: third-order spherical aberration of a single surface. |
| 27-7 | Resolving power limited by diffraction | science | new | [fraunhofer-diffraction-by-a-single-slit.md](../../blueprint/roadmap/Physics/waves-and-acoustics/interference-and-diffraction/fraunhofer-diffraction-by-a-single-slit.md) (planned article in this PR); [grating-equation-and-chromatic-resolving-power.md](../../blueprint/roadmap/Physics/waves-and-acoustics/interference-and-diffraction/grating-equation-and-chromatic-resolving-power.md) (planned article in this PR) | Circular-aperture factor 1.22 is a follow-up (Airy pattern). |

## Chapter 28

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_28.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 28-1 | Maxwell's equations as the laws of electromagnetism | science | covered | [MaxwellEquations.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/ThreeDimension/MaxwellEquations.lean) (Lean module); [maxwell-equations-in-a-homogeneous-linear-medium.md](../../blueprint/roadmap/Physics/waves-and-acoustics/rectangular-waveguides/maxwell-equations-in-a-homogeneous-linear-medium.md) (planned page (no Lean)) |  |
| 28-2 | Radiation field of an accelerated charge | science | new | [larmor-power-and-radiation-damping.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/larmor-power-and-radiation-damping.md) (planned article in this PR, still to expand) | Leaf marked not_ready: needs retarded potentials. |
| 28-3 | The oscillating dipole radiator and its angular pattern | science | partial | [short-dipole-intensity.md](../../blueprint/roadmap/Physics/not-yet-classified/part-08/short-dipole-metrics/short-dipole-intensity.md) (Lean: definition); [larmor-power-and-radiation-damping.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/larmor-power-and-radiation-damping.md) (planned article in this PR, still to expand) | Antenna intensity page exists; derivation from retarded fields is part of the Larmor expansion. |
| 28-4 | Interference of radiation from two sources | science | new | [intensity-of-n-equally-spaced-coherent-sources.md](../../blueprint/roadmap/Physics/waves-and-acoustics/interference-and-diffraction/intensity-of-n-equally-spaced-coherent-sources.md) (planned article in this PR) |  |

## Chapter 29

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_29.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 29-1 | Electromagnetic waves in vacuum | science | covered | [IsPlaneWave.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Vacuum/IsPlaneWave.lean) (Lean module); [HarmonicWave.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Vacuum/HarmonicWave.lean) (Lean module); [te10-source-free-vacuum-maxwell.md](../../blueprint/roadmap/Physics/not-yet-classified/part-09/vacuum-te10-mode/te10-source-free-vacuum-maxwell.md) (Lean: proved theorem) |  |
| 29-2 | Energy flux of radiation, falling as 1/r^2 | science | partial | [larmor-power-and-radiation-damping.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/larmor-power-and-radiation-damping.md) (planned article in this PR, still to expand) | Poynting flux is a named expansion step of the Larmor leaf. |
| 29-3 | Sinusoidal waves, wavenumber and wavelength | science | covered | [wavelength-wavenumber.md](../../blueprint/roadmap/Physics/waves-and-acoustics/frequency-wavenumber-and-wavelength/wavelength-wavenumber.md) (Lean: proved theorem); [HarmonicWave.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/WaveEquation/HarmonicWave.lean) (Lean module) |  |
| 29-4 | Two dipole radiators and their interference pattern | science | new | [intensity-of-n-equally-spaced-coherent-sources.md](../../blueprint/roadmap/Physics/waves-and-acoustics/interference-and-diffraction/intensity-of-n-equally-spaced-coherent-sources.md) (planned article in this PR) |  |
| 29-5 | Mathematics of interference: phasor addition | mathematics | new | [intensity-of-n-equally-spaced-coherent-sources.md](../../blueprint/roadmap/Physics/waves-and-acoustics/interference-and-diffraction/intensity-of-n-equally-spaced-coherent-sources.md) (planned article in this PR) |  |

## Chapter 30

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_30.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 30-1 | Resultant amplitude of n equal oscillators with uniform phase steps | science | new | [intensity-of-n-equally-spaced-coherent-sources.md](../../blueprint/roadmap/Physics/waves-and-acoustics/interference-and-diffraction/intensity-of-n-equally-spaced-coherent-sources.md) (planned article in this PR) |  |
| 30-2 | Many-slit grating: directions of the principal maxima | science | new | [grating-equation-and-chromatic-resolving-power.md](../../blueprint/roadmap/Physics/waves-and-acoustics/interference-and-diffraction/grating-equation-and-chromatic-resolving-power.md) (planned article in this PR) |  |
| 30-3 | Spectral resolution of a grating via the Rayleigh criterion | science | new | [grating-equation-and-chromatic-resolving-power.md](../../blueprint/roadmap/Physics/waves-and-acoustics/interference-and-diffraction/grating-equation-and-chromatic-resolving-power.md) (planned article in this PR) |  |
| 30-4 | The parabolic antenna as an in-phase reflector | science | partial | [paraxial-refraction-at-a-spherical-surface.md](../../blueprint/roadmap/Physics/waves-and-acoustics/geometrical-optics/paraxial-refraction-at-a-spherical-surface.md) (planned article in this PR) | Follow-up: equal-path property of the paraboloid as a page in geometrical optics. |
| 30-5 | Colored thin films and diffraction by crystals | science | partial | [ReciprocalLattice.lean](../../PhyslibExt/CondensedMatter/Crystallography/ReciprocalLattice.lean) (Lean module); [StructureFactor.lean](../../PhyslibExt/CondensedMatter/Crystallography/StructureFactor.lean) (Lean module) | Crystal geometry covered; follow-ups: thin-film interference condition; Bragg's law from the reciprocal lattice. |
| 30-6 | Diffraction by opaque screens and apertures | science | new | [fraunhofer-diffraction-by-a-single-slit.md](../../blueprint/roadmap/Physics/waves-and-acoustics/interference-and-diffraction/fraunhofer-diffraction-by-a-single-slit.md) (planned article in this PR) | Fresnel (near-field) diffraction is a follow-up. |
| 30-7 | Field radiated by a plane sheet of oscillating charges | science | new | [refractive-index-of-a-dilute-medium.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/refractive-index-of-a-dilute-medium.md) (planned article in this PR) | Used in the dilute-medium index model; a standalone sheet-field page is a follow-up. |

## Chapter 31

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_31.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 31-1 | Refractive index as a phase delay from the medium's radiation | science | new | [refractive-index-of-a-dilute-medium.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/refractive-index-of-a-dilute-medium.md) (planned article in this PR) |  |
| 31-2 | The field due to the driven material | science | new | [refractive-index-of-a-dilute-medium.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/refractive-index-of-a-dilute-medium.md) (planned article in this PR) |  |
| 31-3 | Dispersion near resonances | science | new | [refractive-index-of-a-dilute-medium.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/refractive-index-of-a-dilute-medium.md) (planned article in this PR) |  |
| 31-4 | Absorption and the imaginary part of the index | science | new | [refractive-index-of-a-dilute-medium.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/refractive-index-of-a-dilute-medium.md) (planned article in this PR) |  |
| 31-5 | Energy carried by an electric wave | science | partial | [larmor-power-and-radiation-damping.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/larmor-power-and-radiation-damping.md) (planned article in this PR, still to expand); [scattering-cross-section-of-a-bound-charge.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/scattering-cross-section-of-a-bound-charge.md) (planned article in this PR) | Intensity eps0 c E0^2/2 used in the scattering leaf; Poynting theorem is a Larmor expansion step. |
| 31-6 | Diffraction of light by a screen as superposed sources | science | partial | [fraunhofer-diffraction-by-a-single-slit.md](../../blueprint/roadmap/Physics/waves-and-acoustics/interference-and-diffraction/fraunhofer-diffraction-by-a-single-slit.md) (planned article in this PR) | Kirchhoff diffraction integral is a follow-up. |

## Chapter 32

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_32.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 32-1 | Radiation resistance of an antenna | science | partial | [short-dipole-intensity.md](../../blueprint/roadmap/Physics/not-yet-classified/part-08/short-dipole-metrics/short-dipole-intensity.md) (Lean: definition); [larmor-power-and-radiation-damping.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/larmor-power-and-radiation-damping.md) (planned article in this PR, still to expand) | Follow-up: radiation resistance 2 pi Z0 (l/lambda)^2/3 of a short dipole. |
| 32-2 | Rate of radiation of energy (Larmor formula) | science | new | [larmor-power-and-radiation-damping.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/larmor-power-and-radiation-damping.md) (planned article in this PR, still to expand) |  |
| 32-3 | Radiation damping of an oscillating charge | science | new | [larmor-power-and-radiation-damping.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/larmor-power-and-radiation-damping.md) (planned article in this PR, still to expand) |  |
| 32-4 | Independent sources: intensities of incoherent sources add | science | new | [intensity-of-n-equally-spaced-coherent-sources.md](../../blueprint/roadmap/Physics/waves-and-acoustics/interference-and-diffraction/intensity-of-n-equally-spaced-coherent-sources.md) (planned article in this PR) |  |
| 32-5 | Scattering of light and the blue sky | science | new | [scattering-cross-section-of-a-bound-charge.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/scattering-cross-section-of-a-bound-charge.md) (planned article in this PR) |  |

## Chapter 33

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_33.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 33-1 | Polarization as the direction of the electric vector | science | covered | [HarmonicWave.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Vacuum/HarmonicWave.lean) (Lean module) | Polarization ellipse and Stokes parameters exist upstream. |
| 33-2 | Scattered light is partially polarised, fully at right angles | science | partial | [scattering-cross-section-of-a-bound-charge.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/scattering-cross-section-of-a-bound-charge.md) (planned article in this PR); [brewster-angle-and-fresnel-reflection.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/brewster-angle-and-fresnel-reflection.md) (planned article in this PR) | Dipole radiation pattern is the reason; a page on the polarization of 90-degree scattering is a follow-up. |
| 33-3 | Birefringence and wave plates | science | partial | [HarmonicWave.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Vacuum/HarmonicWave.lean) (Lean module) | Follow-up: phase retardation of a uniaxial plate and quarter-wave conversion. |
| 33-4 | Polarizers and Malus's law | science | partial | [HarmonicWave.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Vacuum/HarmonicWave.lean) (Lean module) | Follow-up: Malus's law cos^2 for an ideal linear polarizer. |
| 33-5 | Optical activity (rotation of the plane of polarization) | science | partial | None | Follow-up: circular birefringence model; descriptive here. |
| 33-6 | Intensity of reflected light and Brewster's angle | science | new | [brewster-angle-and-fresnel-reflection.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/brewster-angle-and-fresnel-reflection.md) (planned article in this PR) |  |
| 33-7 | Anomalous refraction in crystals | science | partial | None | Follow-up: extraordinary ray in a uniaxial crystal; descriptive here. |

## Chapter 34

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_34.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 34-1 | Radiation from moving sources: retarded position | science | partial | [larmor-power-and-radiation-damping.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/larmor-power-and-radiation-damping.md) (planned article in this PR, still to expand) | Liénard-Wiechert fields are the missing prerequisite named in the Larmor leaf. |
| 34-2 | Finding the apparent motion of a moving source | science | partial | [relativistic-doppler-shift-and-aberration.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/relativistic-doppler-shift-and-aberration.md) (planned article in this PR) | Geometric construction is context; Doppler and aberration are new leaves. |
| 34-3 | Synchrotron radiation and relativistic beaming | science | partial | [relativistic-doppler-shift-and-aberration.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/relativistic-doppler-shift-and-aberration.md) (planned article in this PR) | Follow-up: beaming cone of half-angle about 1/gamma; needs relativistic radiation fields. |
| 34-4 | Cosmic synchrotron radiation (astrophysical application) | context | context | None | Descriptive astrophysics. |
| 34-5 | Bremsstrahlung (qualitative) | science | partial | [larmor-power-and-radiation-damping.md](../../blueprint/roadmap/Physics/waves-and-acoustics/radiation-scattering-and-refraction/larmor-power-and-radiation-damping.md) (planned article in this PR, still to expand) | Qualitative. |
| 34-6 | The relativistic Doppler effect | science | new | [relativistic-doppler-shift-and-aberration.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/relativistic-doppler-shift-and-aberration.md) (planned article in this PR) |  |
| 34-7 | Frequency and wave vector as a four-vector | science | new | [relativistic-doppler-shift-and-aberration.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/relativistic-doppler-shift-and-aberration.md) (planned article in this PR) |  |
| 34-8 | Aberration of light | science | new | [relativistic-doppler-shift-and-aberration.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/relativistic-doppler-shift-and-aberration.md) (planned article in this PR) |  |
| 34-9 | Momentum of light | science | new | [relativistic-energy-and-momentum.md](../../blueprint/roadmap/Physics/classical-mechanics/special-relativity/relativistic-energy-and-momentum.md) (planned article in this PR) |  |

## Chapter 35

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_35.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 35-1 | Anatomy of the human eye (biological description) | context | context | None | Biology; no leaf. |
| 35-2 | Dependence of perceived color on intensity (psychophysics) | context | context | None | Psychophysical observation; no precise statement. |
| 35-3 | Measuring color sensation by matching with three primaries | science | new | [trichromatic-linear-model-of-color-matching.md](../../blueprint/roadmap/Physics/quantities-and-measurement/colorimetry/trichromatic-linear-model-of-color-matching.md) (planned article in this PR) |  |
| 35-4 | Two-coordinate chart of color mixtures (chromaticity) | science | new | [trichromatic-linear-model-of-color-matching.md](../../blueprint/roadmap/Physics/quantities-and-measurement/colorimetry/trichromatic-linear-model-of-color-matching.md) (planned article in this PR) |  |
| 35-5 | Mechanism of color vision (receptor hypotheses) | context | context | [trichromatic-linear-model-of-color-matching.md](../../blueprint/roadmap/Physics/quantities-and-measurement/colorimetry/trichromatic-linear-model-of-color-matching.md) (planned article in this PR) | Biological mechanism; the linear model is the precise part. |
| 35-6 | Physiochemistry of visual pigments | context | context | None | Biochemistry; no leaf. |

## Chapter 36

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_36.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 36-1 | The sensation of color revisited (perception) | context | context | None | Perception; no leaf. |
| 36-2 | Physiology of the eye | context | context | None | Biology. |
| 36-3 | Rod cells | context | context | None | Biology. |
| 36-4 | The compound eye of insects: diffraction limit of ommatidia | science | partial | [fraunhofer-diffraction-by-a-single-slit.md](../../blueprint/roadmap/Physics/waves-and-acoustics/interference-and-diffraction/fraunhofer-diffraction-by-a-single-slit.md) (planned article in this PR) | Follow-up: optimal facet size balancing diffraction against sampling. |
| 36-5 | Other eyes in the animal kingdom | context | context | None | Biology. |
| 36-6 | Neural processing of visual signals | context | context | None | Neuroscience; no leaf. |

## Chapter 37

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_37.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 37-1 | Atomic mechanics: why classical intuition fails at small scales | context | context | None | Overview. |
| 37-2 | Experiment with bullets: classical probabilities add | science | partial | [born-prob-nonneg.md](../../blueprint/roadmap/Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/born-prob-nonneg.md) (Lean: proved theorem) | Classical baseline; context. |
| 37-3 | Experiment with waves: intensities interfere | science | partial | [intensity-of-n-equally-spaced-coherent-sources.md](../../blueprint/roadmap/Physics/waves-and-acoustics/interference-and-diffraction/intensity-of-n-equally-spaced-coherent-sources.md) (planned article in this PR) | Two-source intensity covered by the N-source leaf with N = 2. |
| 37-4 | Experiment with electrons: detection is discrete, statistics interfere | science | partial | [born-prob-nonneg.md](../../blueprint/roadmap/Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/born-prob-nonneg.md) (Lean: proved theorem); [quantum-foundations/](../../blueprint/roadmap/QuantumInformation/quantum-foundations/README.md) (topic folder with Lean-linked pages) | Follow-up: two-path amplitude interference page. |
| 37-5 | Interference of electron waves: probability as squared sum of amplitudes | science | partial | [born-prob-nonneg.md](../../blueprint/roadmap/Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/born-prob-nonneg.md) (Lean: proved theorem); [FiniteTarget.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/FiniteTarget.lean) (Lean module) | Born rule covered; the two-slit amplitude example is a follow-up. |
| 37-6 | Watching the electrons destroys interference | science | partial | [quantum-foundations/](../../blueprint/roadmap/QuantumInformation/quantum-foundations/README.md) (topic folder with Lean-linked pages) | Which-path decoherence is a follow-up. |
| 37-7 | First principles: amplitudes add for indistinguishable alternatives | science | covered | [born-prob-nonneg.md](../../blueprint/roadmap/Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/born-prob-nonneg.md) (Lean: proved theorem); [FiniteTarget.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/FiniteTarget.lean) (Lean module) |  |
| 37-8 | Heisenberg spread relation applied to the two-slit setup | science | covered | [Uncertainty.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/Uncertainty.lean) (Lean module) |  |

## Chapter 38

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_38.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 38-1 | Probability amplitudes as waves; de Broglie relations | science | covered | [PlaneWaves.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/HilbertSpaces/OneDimension/PlaneWaves.lean) (Lean module); [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/FreeParticle/Basic.lean) (Lean module) |  |
| 38-2 | Measurement of position and momentum and their spreads | science | covered | [Uncertainty.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/Uncertainty.lean) (Lean module); [Gaussians.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/HilbertSpaces/OneDimension/Gaussians.lean) (Lean module) |  |
| 38-3 | Crystal diffraction of particles | science | partial | [ReciprocalLattice.lean](../../PhyslibExt/CondensedMatter/Crystallography/ReciprocalLattice.lean) (Lean module) | Bragg condition is a follow-up shared with 30-5. |
| 38-4 | Size of an atom from the uncertainty principle | science | new | [uncertainty-estimate-of-the-hydrogen-ground-state.md](../../blueprint/roadmap/Physics/quantum-mechanics/uncertainty-estimate-of-the-hydrogen-ground-state.md) (planned article in this PR); [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Hydrogen/Basic.lean) (Lean module) | The spectrum of the nonrelativistic fixed-nucleus Coulomb Hamiltonian exists upstream; the leaf is the estimate, compared only with that model (reduced-mass, fine-structure and QED corrections excluded). |
| 38-5 | Discrete energy levels | science | covered | [Rydberg.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Hydrogen/Rydberg.lean) (Lean module); [RadialQuantization.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/QuantumMechanics/Hydrogen/RadialQuantization.lean) (Lean module); [particle-in-a-box-and-one-dimensional-models/](../../blueprint/roadmap/Physics/quantum-mechanics/particle-in-a-box-and-one-dimensional-models/README.md) (topic folder with Lean-linked pages) |  |
| 38-6 | Philosophical implications of quantum mechanics | philosophy | context | [OntologicalModel.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/QuantumMechanics/Foundations/OntologicalModel.lean) (Lean module) | Philosophy; ontological-model results upstream are related but not a mapping. |

## Chapter 39

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_39.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 39-1 | Properties of matter from atomic motion (overview) | context | context | None | Overview. |
| 39-2 | Pressure of a gas from molecular impacts | science | covered | [wall-pressure-mul-volume.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/kinetic-theory-of-gases/wall-pressure-mul-volume.md) (Lean: proved theorem); [KineticTheory.lean](../../PhyslibExt/Chemistry/KineticTheory.lean) (Lean module) |  |
| 39-3 | Compressibility of radiation: pressure of a photon gas p = u/3 | science | partial | [PlancksLaw.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Blackbody/PlancksLaw.lean) (Lean module) | Follow-up: radiation pressure p = u/3 and adiabat p V^(4/3) as pages. |
| 39-4 | Temperature and mean kinetic energy | science | new | [equipartition-for-a-quadratic-degree-of-freedom.md](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/equipartition-for-a-quadratic-degree-of-freedom.md) (planned article in this PR); [mb-speed.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/kinetic-theory-of-gases/mb-speed.md) (Lean: definition) |  |
| 39-5 | pV = NkT from kinetic theory | science | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Thermodynamics/IdealGas/Basic.lean) (Lean module); [IdealGas.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/StatisticalMechanics/MicroCanonicalEnsemble/IdealGas.lean) (Lean module); [wall-pressure-mul-volume.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/kinetic-theory-of-gases/wall-pressure-mul-volume.md) (Lean: proved theorem) |  |

## Chapter 40

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_40.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 40-1 | Exponential atmosphere | science | covered | [isothermal-atmospheric-pressure.md](../../blueprint/roadmap/EarthScience/atmosphere-and-climate/isothermal-atmosphere-and-scale-height/isothermal-atmospheric-pressure.md) (Lean: proved theorem); [IsothermalAtmosphericPressure.lean](../../PhyslibExt/EarthScience/IsothermalAtmosphericPressure.lean) (Lean module) |  |
| 40-2 | Boltzmann law for the distribution in a potential | science | covered | [boltzmann-prob.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/boltzmann-prob.md) (Lean: definition); [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/StatisticalMechanics/CanonicalEnsemble/Basic.lean) (Lean module) |  |
| 40-3 | Evaporation of a liquid: rate proportional to a Boltzmann factor | science | partial | [clausius-clapeyron-differential.md](../../blueprint/roadmap/EarthScience/not-yet-classified/integrated-clausius-clapeyron/clausius-clapeyron-differential.md) (Lean: proved theorem); [arrhenius-pos.md](../../blueprint/roadmap/Chemistry/chemical-kinetics/arrhenius-law/arrhenius-pos.md) (Lean: proved theorem) | Clausius-Clapeyron covered; follow-up: kinetic evaporation-rate model. |
| 40-4 | Distribution of molecular speeds (Maxwell) | science | covered | [mb-speed.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/kinetic-theory-of-gases/mb-speed.md) (Lean: definition); [KineticTheory.lean](../../PhyslibExt/Chemistry/KineticTheory.lean) (Lean module) |  |
| 40-5 | Specific heats of gases and the ratio gamma | science | partial | [adiabatic-invariant-p-v.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/first-law-of-thermodynamics-for-the-ideal-gas/adiabatic-invariant-p-v.md) (Lean: proved theorem); [equipartition-for-a-quadratic-degree-of-freedom.md](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/equipartition-for-a-quadratic-degree-of-freedom.md) (planned article in this PR) | Equipartition gives the classical values; follow-up: c_v for rigid diatomic gas as a corollary page. |
| 40-6 | Failure of classical physics: frozen degrees of freedom | science | covered | [RayleighJeans.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean) (Lean module); [PlancksLaw.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Blackbody/PlancksLaw.lean) (Lean module) | Quantized oscillator mean energy is upstream. |

## Chapter 41

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_41.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 41-1 | Each quadratic energy term averages kT/2 | science | new | [equipartition-for-a-quadratic-degree-of-freedom.md](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/equipartition-for-a-quadratic-degree-of-freedom.md) (planned article in this PR) |  |
| 41-2 | Thermal equilibrium of radiation and the Rayleigh-Jeans law | science | covered | [RayleighJeans.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean) (Lean module) |  |
| 41-3 | Equipartition and the quantum oscillator; Planck's law | science | covered | [RayleighJeans.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean) (Lean module); [PlancksLaw.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Blackbody/PlancksLaw.lean) (Lean module) |  |
| 41-4 | Random walk of a Brownian particle and the Einstein relation | science | new | [einstein-relation-for-brownian-motion.md](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/einstein-relation-for-brownian-motion.md) (planned article in this PR); [physical-iff-langevin.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/random-response-of-a-first-order-mechanical-syst/physical-iff-langevin.md) (Lean: proved theorem); [random-walk-variance.md](../../blueprint/roadmap/Probability/random-walks/variance-of-a-random-walk/random-walk-variance.md) (Lean: proved theorem) |  |

## Chapter 42

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_42.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 42-1 | Evaporation rate from a kinetic model | science | partial | [clausius-clapeyron-differential.md](../../blueprint/roadmap/EarthScience/not-yet-classified/integrated-clausius-clapeyron/clausius-clapeyron-differential.md) (Lean: proved theorem) | Follow-up: evaporation flux as a Boltzmann-factor model page. |
| 42-2 | Electron emission from hot metals as a Boltzmann-factor process | science | partial | [arrhenius-pos.md](../../blueprint/roadmap/Chemistry/chemical-kinetics/arrhenius-law/arrhenius-pos.md) (Lean: proved theorem) | Follow-up: Richardson emission law model. |
| 42-3 | Thermal ionization (Saha-type law of mass action) | science | partial | [boltzmann-prob.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/boltzmann-prob.md) (Lean: definition) | Follow-up: thermal ionization equilibrium page. |
| 42-4 | Chemical kinetics and activation energies | science | covered | [arrhenius-pos.md](../../blueprint/roadmap/Chemistry/chemical-kinetics/arrhenius-law/arrhenius-pos.md) (Lean: proved theorem); [ArrheniusLaw.lean](../../PhyslibExt/EarthScience/ArrheniusLaw.lean) (Lean module); [chemical-kinetics/](../../blueprint/roadmap/Chemistry/chemical-kinetics/README.md) (topic folder with Lean-linked pages) |  |
| 42-5 | Einstein's laws of radiation (A and B coefficients) | science | new | [einstein-coefficients-and-detailed-balance.md](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/einstein-coefficients-and-detailed-balance.md) (planned article in this PR) |  |

## Chapter 43

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_43.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 43-1 | Collisions between molecules and the collision rate | science | new | [mean-free-path-of-hard-sphere-molecules.md](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/mean-free-path-of-hard-sphere-molecules.md) (planned article in this PR) |  |
| 43-2 | Average distance travelled between molecular collisions | science | new | [mean-free-path-of-hard-sphere-molecules.md](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/mean-free-path-of-hard-sphere-molecules.md) (planned article in this PR) |  |
| 43-3 | Drift speed under an applied force | science | new | [drift-velocity-mobility-and-conductivity.md](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/drift-velocity-mobility-and-conductivity.md) (planned article in this PR) |  |
| 43-4 | Current carried by drifting ions and Ohm's law | science | new | [drift-velocity-mobility-and-conductivity.md](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/drift-velocity-mobility-and-conductivity.md) (planned article in this PR) |  |
| 43-5 | Diffusion of a tagged species and Fick's law | science | new | [kinetic-estimates-of-diffusivity-and-thermal-conductivity.md](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/kinetic-estimates-of-diffusivity-and-thermal-conductivity.md) (planned article in this PR); [einstein-relation-for-brownian-motion.md](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/einstein-relation-for-brownian-motion.md) (planned article in this PR); [fourier-uniform-convergent.md](../../blueprint/roadmap/StatisticalMechanics/not-yet-classified/fick-diffusion/fourier-uniform-convergent.md) (Lean: proved theorem) |  |
| 43-6 | Thermal conductivity of a gas | science | new | [kinetic-estimates-of-diffusivity-and-thermal-conductivity.md](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/kinetic-estimates-of-diffusivity-and-thermal-conductivity.md) (planned article in this PR) |  |

## Chapter 44

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_44.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 44-1 | Heat engines and the first law | science | covered | [first-law.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/fundamental-relation-of-thermodynamics/first-law.md) (Lean: proved theorem); [FirstLaw.lean](../../PhyslibExt/Chemistry/Thermodynamics/FirstLaw.lean) (Lean module); [GasCycles.lean](../../PhyslibExt/Thermodynamics/GasCycles.lean) (Lean module) |  |
| 44-2 | The second law (Kelvin and Clausius forms) | science | covered | [engine-efficiency-le-carnot-efficiency.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/entropy-heat-engines-and-the-third-law/engine-efficiency-le-carnot-efficiency.md) (Lean: proved theorem) |  |
| 44-3 | Engines that can be run backward, and their maximal efficiency | science | covered | [carnot-heat-ratio.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/entropy-heat-engines-and-the-third-law/carnot-heat-ratio.md) (Lean: proved theorem); [GasCycles.lean](../../PhyslibExt/Thermodynamics/GasCycles.lean) (Lean module) |  |
| 44-4 | Efficiency of an ideal engine | science | covered | [carnot-efficiency.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/entropy-heat-engines-and-the-third-law/carnot-efficiency.md) (Lean: definition); [engine-efficiency-le-carnot-efficiency.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/entropy-heat-engines-and-the-third-law/engine-efficiency-le-carnot-efficiency.md) (Lean: proved theorem) |  |
| 44-5 | Thermodynamic temperature from reversible engines | science | covered | [carnot-heat-ratio.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/entropy-heat-engines-and-the-third-law/carnot-heat-ratio.md) (Lean: proved theorem); [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Thermodynamics/Temperature/Basic.lean) (Lean module) |  |
| 44-6 | Entropy as integrated reversible heat over temperature | science | covered | [ideal-gas-entropy-change.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/entropy-heat-engines-and-the-third-law/ideal-gas-entropy-change.md) (Lean: definition); [entropy-of-mixing.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/entropy-heat-engines-and-the-third-law/entropy-of-mixing.md) (Lean: definition); [Entropy.lean](../../PhyslibExt/Chemistry/Thermodynamics/Entropy.lean) (Lean module) |  |

## Chapter 45

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_45.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 45-1 | Internal energy and its partial derivatives | science | covered | [fundamental-relation.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/fundamental-relation-of-thermodynamics/fundamental-relation.md) (Lean: definition); [ThermoQuantities.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/StatisticalMechanics/MicroCanonicalEnsemble/ThermoQuantities.lean) (Lean module) |  |
| 45-2 | Applications: energy equation and Maxwell-type relations | science | partial | [fundamental-relation.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/fundamental-relation-of-thermodynamics/fundamental-relation.md) (Lean: definition) | Follow-up: identity (dU/dV)_T = T (dp/dT)_V - p as a page. |
| 45-3 | Clausius-Clapeyron equation | science | covered | [clausius-clapeyron-differential.md](../../blueprint/roadmap/EarthScience/not-yet-classified/integrated-clausius-clapeyron/clausius-clapeyron-differential.md) (Lean: proved theorem); [IntegratedClausiusClapeyron.lean](../../PhyslibExt/EarthScience/IntegratedClausiusClapeyron.lean) (Lean module) |  |

## Chapter 46

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_46.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 46-1 | How a ratchet and pawl works | science | new | [two-temperature-ratchet-and-pawl-model.md](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/two-temperature-ratchet-and-pawl-model.md) (planned article in this PR) |  |
| 46-2 | Running a ratchet between two temperatures to lift a load | science | new | [two-temperature-ratchet-and-pawl-model.md](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/two-temperature-ratchet-and-pawl-model.md) (planned article in this PR) |  |
| 46-3 | Reversibility of mechanical laws | science | partial | [HamiltonsEquations.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HamiltonianMechanics/HamiltonsEquations.lean) (Lean module) | Time-reversal symmetry of Hamiltonian flow is conceptual here. |
| 46-4 | Irreversibility and the second law | science | partial | [integral-fluctuation-theorem-for-total-trajectory-entropy-production-s.md](../../blueprint/roadmap/StatisticalMechanics/nonequilibrium-fluctuation-relations/entropy-production-fluctuation-theorems/integral-fluctuation-theorem-for-total-trajectory-entropy-production-s.md) (planned page (no Lean)); [two-temperature-ratchet-and-pawl-model.md](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/two-temperature-ratchet-and-pawl-model.md) (planned article in this PR) | Fluctuation theorems are related; conceptual discussion. |
| 46-5 | Order and entropy: S = k ln W | science | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/StatisticalMechanics/MicroCanonicalEnsemble/Basic.lean) (Lean module); [entropy-eq-mul-shannon-entropy.md](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/entropy-eq-mul-shannon-entropy.md) (Lean: proved theorem) |  |

## Chapter 47

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_47.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 47-1 | Waves as propagating disturbances | science | covered | [wave-travelling-solves.md](../../blueprint/roadmap/Physics/waves-and-acoustics/travelling-wave-solutions-of-the-wave-equation/wave-travelling-solves.md) (Lean: proved theorem) |  |
| 47-2 | Propagation of sound (physical picture) | science | partial | [speed-of-sound-in-an-ideal-gas.md](../../blueprint/roadmap/Physics/waves-and-acoustics/sound-in-gases/speed-of-sound-in-an-ideal-gas.md) (planned article in this PR) | Qualitative; quantitative content in 47-3 to 47-5. |
| 47-3 | Wave equation for sound in a gas | science | new | [speed-of-sound-in-an-ideal-gas.md](../../blueprint/roadmap/Physics/waves-and-acoustics/sound-in-gases/speed-of-sound-in-an-ideal-gas.md) (planned article in this PR) |  |
| 47-4 | Solutions of the wave equation: travelling waves | science | covered | [wave-travelling-solves.md](../../blueprint/roadmap/Physics/waves-and-acoustics/travelling-wave-solutions-of-the-wave-equation/wave-travelling-solves.md) (Lean: proved theorem); [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/WaveEquation/Basic.lean) (Lean module); [Scalar.lean](../../PhyslibExt/ClassicalMechanics/WaveEquation/Scalar.lean) (Lean module) |  |
| 47-5 | Speed of sound | science | new | [speed-of-sound-in-an-ideal-gas.md](../../blueprint/roadmap/Physics/waves-and-acoustics/sound-in-gases/speed-of-sound-in-an-ideal-gas.md) (planned article in this PR) |  |

## Chapter 48

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_48.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 48-1 | Superposing two harmonic waves of nearby frequency | science | new | [beats-of-two-harmonic-waves.md](../../blueprint/roadmap/Physics/waves-and-acoustics/superposition-beats-and-group-velocity/beats-of-two-harmonic-waves.md) (planned article in this PR) |  |
| 48-2 | Beats as amplitude modulation at the difference frequency | science | new | [beats-of-two-harmonic-waves.md](../../blueprint/roadmap/Physics/waves-and-acoustics/superposition-beats-and-group-velocity/beats-of-two-harmonic-waves.md) (planned article in this PR) |  |
| 48-3 | Modulation produces sum and difference frequencies | science | new | [beats-of-two-harmonic-waves.md](../../blueprint/roadmap/Physics/waves-and-acoustics/superposition-beats-and-group-velocity/beats-of-two-harmonic-waves.md) (planned article in this PR) |  |
| 48-4 | Localized wave trains and group velocity | science | new | [group-velocity-of-a-wave-packet.md](../../blueprint/roadmap/Physics/waves-and-acoustics/superposition-beats-and-group-velocity/group-velocity-of-a-wave-packet.md) (planned article in this PR) |  |
| 48-5 | Probability amplitudes for particles as dispersive waves | science | new | [group-velocity-of-a-wave-packet.md](../../blueprint/roadmap/Physics/waves-and-acoustics/superposition-beats-and-group-velocity/group-velocity-of-a-wave-packet.md) (planned article in this PR) |  |
| 48-6 | Plane waves exp(i(omega t - k.r)) in three dimensions | science | covered | [IsPlaneWave.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Vacuum/IsPlaneWave.lean) (Lean module); [HarmonicWave.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/WaveEquation/HarmonicWave.lean) (Lean module) |  |
| 48-7 | Oscillations of a coupled system at its characteristic frequencies | science | covered | [two-mass-modal-basis.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/two-mass-modal-basis.md) (Lean: proved theorem); [chain-normal-mode-angular-frequency.md](../../blueprint/roadmap/Physics/elasticity-and-structures/vibrations-of-a-monatomic-chain/chain-normal-mode-angular-frequency.md) (Lean: definition) |  |

## Chapter 49

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_49.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 49-1 | Reflection of waves at a fixed end | science | new | [normal-modes-of-a-string-with-fixed-ends.md](../../blueprint/roadmap/Physics/waves-and-acoustics/standing-waves-and-harmonics/normal-modes-of-a-string-with-fixed-ends.md) (planned article in this PR) |  |
| 49-2 | Confined waves and natural frequencies | science | new | [normal-modes-of-a-string-with-fixed-ends.md](../../blueprint/roadmap/Physics/waves-and-acoustics/standing-waves-and-harmonics/normal-modes-of-a-string-with-fixed-ends.md) (planned article in this PR) |  |
| 49-3 | Standing-wave patterns of membranes and plates | science | partial | [vibration-of-thin-plates/](../../blueprint/roadmap/Physics/elasticity-and-structures/vibration-of-thin-plates/README.md) (topic folder of planned pages) | Thin-plate vibrations exist; follow-up: rectangular membrane modes. |
| 49-4 | Two pendula joined by a spring: modes and energy exchange | science | covered | [two-mass-modal-basis.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/two-mass-modal-basis.md) (Lean: proved theorem); [CoupledSpringPotential.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/CoupledSpringPotential.lean) (Lean module) |  |
| 49-5 | Linear systems and their modes | science | covered | [two-mass-modal-basis.md](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/two-mass-modal-basis.md) (Lean: proved theorem); [LinearTriatomic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Vibrations/LinearTriatomic.lean) (Lean module) |  |

## Chapter 50

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_50.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 50-1 | Musical tones and periodic signals (overview) | context | context | [harmonics-and-combination-tones-of-a-quadratic-response.md](../../blueprint/roadmap/Physics/waves-and-acoustics/standing-waves-and-harmonics/harmonics-and-combination-tones-of-a-quadratic-response.md) (planned article in this PR) | Overview. |
| 50-2 | Fourier series of a periodic function | mathematics | covered | [AddCircle.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean) (Mathlib module); [normal-modes-of-a-string-with-fixed-ends.md](../../blueprint/roadmap/Physics/waves-and-acoustics/standing-waves-and-harmonics/normal-modes-of-a-string-with-fixed-ends.md) (planned article in this PR) |  |
| 50-3 | Quality and consonance of musical tones | context | context | None | Psychoacoustics; no precise statement. |
| 50-4 | Fourier coefficients by orthogonality | mathematics | covered | [AddCircle.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean) (Mathlib module) |  |
| 50-5 | The energy theorem (Parseval) | mathematics | covered | [AddCircle.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean) (Mathlib module) |  |
| 50-6 | Nonlinear responses generate harmonics | science | new | [harmonics-and-combination-tones-of-a-quadratic-response.md](../../blueprint/roadmap/Physics/waves-and-acoustics/standing-waves-and-harmonics/harmonics-and-combination-tones-of-a-quadratic-response.md) (planned article in this PR) |  |

## Chapter 51

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_51.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 51-1 | Bow waves and the Mach cone | science | new | [mach-cone-of-a-supersonic-source.md](../../blueprint/roadmap/Physics/waves-and-acoustics/sound-in-gases/mach-cone-of-a-supersonic-source.md) (planned article in this PR) |  |
| 51-2 | Steepening of strong pressure waves into discontinuities | science | partial | [is-normal-shock-jump.md](../../blueprint/roadmap/Physics/fluid-mechanics/perfect-gas-ports/is-normal-shock-jump.md) (Lean: definition); [weak-and-strong-oblique-shock-branches.md](../../blueprint/roadmap/Physics/fluid-mechanics/oblique-shock-waves/weak-and-strong-oblique-shock-branches.md) (planned page (no Lean)) | Normal and oblique shocks covered in fluid mechanics; steepening argument is context. |
| 51-3 | Waves in solids: longitudinal and transverse speeds | science | covered | [elastic-p-wave-speed-sq.md](../../blueprint/roadmap/EarthScience/solid-earth-geophysics/p-and-s-wave-speeds/elastic-p-wave-speed-sq.md) (Lean: proved theorem); [ElasticSeismicWaves.lean](../../PhyslibExt/EarthScience/ElasticSeismicWaves.lean) (Lean module) |  |
| 51-4 | Surface waves on water and their dispersion | science | covered | [dispersion-from-surface-conditions.md](../../blueprint/roadmap/EarthScience/geophysical-fluid-dynamics/dispersion-of-surface-gravity-waves/dispersion-from-surface-conditions.md) (Lean: proved theorem); [LinearWaves.lean](../../PhyslibExt/EarthScience/LinearWaves.lean) (Lean module) |  |

## Chapter 52

[Official chapter page](https://www.feynmanlectures.caltech.edu/I_52.html)

| Section | Topic | Kind | Disposition | Evidence | Remaining target |
|---|---|---|---|---|---|
| 52-1 | Operations that leave physical laws unchanged | science | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Space/EuclideanGroup/Basic.lean) (Lean module); [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/LorentzGroup/Basic.lean) (Lean module) |  |
| 52-2 | Symmetry in space and time: translations, rotations, uniform motion | science | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/GalileanGroup/Basic.lean) (Lean module); [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/LorentzGroup/Basic.lean) (Lean module) |  |
| 52-3 | Each continuous symmetry corresponds to a conserved quantity | science | covered | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/MomentMap/Basic.lean) (Lean module); [ConservedQuantities.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/CentralForce/ConservedQuantities.lean) (Lean module) |  |
| 52-4 | Behaviour of laws under spatial reflection | science | partial | [Parity.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/OneDimension/Parity.lean) (Lean module); [Proper.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/LorentzGroup/Proper.lean) (Lean module) | Parity operators upstream; follow-up: behaviour of the cross product under improper rotations. |
| 52-5 | Vectors that flip versus vectors that do not under reflection | science | partial | [CrossProduct.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/CrossProduct.lean) (Mathlib module); [CrossProduct.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Space/CrossProduct.lean) (Lean module) | Follow-up: (Ra) x (Rb) = det(R) R(a x b) for orthogonal R. |
| 52-6 | Which hand is right: conventions for handedness | philosophy | context | None | Conceptual. |
| 52-7 | Parity nonconservation in weak interactions | science | partial | [FermionicParity.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/Relativity/LorentzGroup/FermionicParity.lean) (Lean module) | Experimental fact; descriptive. |
| 52-8 | Antimatter and charge conjugation | science | partial | [Basic.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/Fermions/Dirac/Basic.lean) (Lean module) | Descriptive. |
| 52-9 | Approximate symmetries and their violations | philosophy | context | None | Conceptual. |
