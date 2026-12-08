# Undergraduate physics: a curriculum crosswalk

This page compares three official undergraduate physics degrees with what the Physics roadmap, the Atlas Lean libraries and upstream [Physlib](https://github.com/leanprover-community/physlib) already state. The three programs are a representative sample, not a universal syllabus; course content changes from year to year, and each row cites the course or practical it was matched to. It is a reading guide: it claims no library theorem and changes no count.

Nuclear and particle topics are limited to safe observables (counting statistics, lifetimes and detector response).

## Programs sampled

- **MIT, SB in Physics (Course 8)**: [catalog.mit.edu](http://catalog.mit.edu/degree-charts/physics-course-8/); [ocw.mit.edu](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/).
- **University of Oxford, BA and MPhys in Physics**: [www.physics.ox.ac.uk](https://www.physics.ox.ac.uk/undergraduates/ba-honours-physics/first-year); [www.physics.ox.ac.uk](https://www.physics.ox.ac.uk/undergraduates/ba-honours-physics/second-year); [www.physics.ox.ac.uk](https://www.physics.ox.ac.uk/undergraduates/ba-honours-physics/third-year); [www-teaching.physics.ox.ac.uk](https://www-teaching.physics.ox.ac.uk/practical_course/scripts/).
- **UC Berkeley, BA in Physics**: [physics.berkeley.edu](https://physics.berkeley.edu/node/824); [experimentationlab.berkeley.edu](http://experimentationlab.berkeley.edu/); [instrumentationlab.berkeley.edu](https://instrumentationlab.berkeley.edu/Lab10).

MIT subjects are cited by number (for example 8.13, Experimental Physics I), Oxford by year and practical-script code (for example SS16), and Berkeley by course number (for example Physics 111B).

## Reading the table

- **Covered upstream**: a Physlib declaration states the topic's central result. Physlib links use `7d983883c51c` unless they specify the later `044fec03c76f`.
- **Covered in Atlas**: an Atlas library declaration, or a roadmap page linked to one, states it.
- **Partly covered upstream**: related definitions or neighbouring results exist, not the central statement.
- **Planned page**: a roadmap page states the result or the closest coverage is a planned folder; planned pages are statements without proofs.
- **New planned pages**: planned pages added with this guide; each states its hypotheses and cites its sources, and none is proved.
- **Gap**: nothing checked states the result; the row says why and what a first formal statement would be.

## Crosswalk

### Classical mechanics

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Harmonic, damped and pendulum oscillators | MIT 8.03; Oxford first year (mechanics of particles; practicals GP04, GP06); Berkeley Physics 7A, 105 | [`ClassicalMechanics.HarmonicOscillator.energy_conservation_of_equationOfMotion`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HarmonicOscillator/Basic.lean#L554) (Physlib)<br>[`ClassicalMechanics.DampedHarmonicOscillator.isUnderdamped_or_isCriticallyDamped_or_isOverdamped`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/DampedHarmonicOscillator/Basic.lean#L314) (Physlib)<br>[`ClassicalMechanics.SimplePendulum.periodFormula_tendsto_smallAnglePeriod`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Pendulum/SimplePendulum/PeriodFormula.lean#L206) (Physlib)<br>[Particles, work and oscillations](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/README.md) (folder) | Covered upstream |
| Lagrangian and Hamiltonian mechanics | MIT 8.223, 8.09; Berkeley Physics 105 | [`ClassicalMechanics.euler_lagrange_varGradient`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/EulerLagrange.lean#L69) (Physlib)<br>[`ClassicalMechanics.poissonBracket_antisymm`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean#L107) (Physlib) | Covered upstream |
| Central forces and Kepler orbits | MIT 8.09 (restricted elective); Oxford first year (mechanics of particles); Berkeley Physics 105 | [`ClassicalMechanics.VisViva.periodTwoBody_sq`](https://github.com/leanprover-community/physlib/blob/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/ClassicalMechanics/OrbitalMechanics/VisViva.lean#L140) (Physlib, `044fec03c76f`)<br>[`EarthScience.kepler_third_law`](../../PhyslibExt/EarthScience/KeplerThirdLaw.lean#L57) (PhyslibExt, proved)<br>[Kepler's third law for circular orbits](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/kepler-s-third-law-for-circular-orbits/README.md) (folder) | Covered upstream |
| Rigid-body rotation and angular momentum | MIT 8.09 (restricted elective); Oxford first-year practical GP08 | [`RigidBody.angularMomentum_eq_inertiaTensor_mulVec`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/RigidBody/AngularMomentum.lean#L44) (Physlib) | Covered upstream |

### Electromagnetism

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Electrostatics, magnetostatics and Maxwell's equations | MIT 8.07 (restricted elective); Oxford first and second year (electric and magnetic fields; electromagnetism); Berkeley Physics 7B, 110A | [`Electromagnetism.ThreeDimension.gaussLawElectric`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/ThreeDimension/MaxwellEquations.lean#L66) (Physlib)<br>[`Electromagnetism.ThreeDimension.ampereLaw`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/ThreeDimension/MaxwellEquations.lean#L77) (Physlib) | Covered upstream |

For an upper-division application of those field equations to moving matter, follow [From particle orbits to collective plasma waves](physics-space-plasmas.md).

### Waves and optics

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Waves, plane waves and electromagnetic waves | MIT 8.03; Oxford first year (waves and elementary optics); Berkeley Physics 110A | [`ClassicalMechanics.planeWave`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/WaveEquation/Basic.lean#L77) (Physlib)<br>[`Electromagnetism.ElectromagneticPotential.harmonicWaveX`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Vacuum/HarmonicWave.lean#L78) (Physlib)<br>[`Wavelength.ofFrequency_mul`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Optics/Wavelength.lean#L96) (Physlib)<br>[Waves and acoustics](../../blueprint/roadmap/Physics/waves-and-acoustics/README.md) (folder) | Partly covered upstream |
| Interference and diffraction instruments (Michelson, gratings, Fraunhofer) | MIT 8.13 (Michelson interferometer); Oxford practicals OP11–OP14, OP22; Berkeley Physics 110A | [Fourier transform and uncertainty principles](../../blueprint/roadmap/Analysis/harmonic-analysis/fourier-transform/README.md) (folder)<br>**Gap:** No page or declaration states two-beam fringe counting, grating equation with resolving power, or the Fraunhofer single-slit pattern. *Next:* Formalizable: grating maxima and resolving power N·m from a finite sum of phasors; Fraunhofer pattern as a Fourier transform of the aperture. | **Gap** |

### Relativity

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Special relativity and relativistic kinematics | MIT 8.033 (focused) or 8.20 (flexible); Oxford first year (special relativity); MIT 8.13 (relativistic dynamics) | [`SpaceTime.properTime_pos_ofTimeLike`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/Special/ProperTime.lean#L36) (Physlib)<br>[`SpecialRelativity.InstantaneousTwinParadox.ageGap_nonneg`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/Special/TwinParadox/Basic.lean#L127) (Physlib)<br>[`Lorentz.Vector.boost_time_eq`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/LorentzGroup/Boosts/Apply.lean#L28) (Physlib)<br>[Compton scattering energy relation](../../blueprint/roadmap/Physics/quantities-and-measurement/radiation-counting-and-detector-response/compton-scattering-energy-relation.md) (new planned page) | Covered upstream |
| Cosmology and general relativity | Oxford third year (general relativity, option); Oxford practical AS37 (Hubble diagram for type Ia supernovae) | [`Cosmology.FLRW.FriedmannEquation.FirstOrderFriedmann`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/Basic.lean#L310) (Physlib)<br>[`GeneralRelativity.IncompressibleSphere`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/Relativity/General/Schwarzschild/IncompressibleSphere.lean#L107) (PhyslibAlpha) | Covered upstream |

### Quantum mechanics

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Quantum postulates and finite-dimensional systems | MIT 8.04, 8.05; Oxford second year (quantum physics); Berkeley Physics 137A | [Postulates of finite-dimensional quantum mechanics](../../blueprint/roadmap/Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/README.md) (folder)<br>[`QuantumMechanics.Qubit.finrank_eq_two`](https://github.com/leanprover-community/physlib/blob/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/QuantumMechanics/HilbertSpaces/Qubit/Basic.lean#L60) (Physlib, `044fec03c76f`) | Planned page |
| Quantum harmonic oscillator | MIT 8.04; Berkeley Physics 137A | [`QuantumMechanics.HarmonicOscillator.eigenEnergy_eq`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/HarmonicOscillator/Eigenstates.lean#L84) (Physlib)<br>[`QuantumMechanics.HarmonicOscillator.eigenstates_orthonormal_of_oneDim`](../../PhyslibExt/QuantumMechanics/HarmonicOscillator/EigenstatesOrthonormal.lean#L62) (PhyslibExt, proved) | Covered upstream |
| Particle in a box | MIT 8.04; Oxford second-year computing practical CO22 | [Particle-in-a-box energy levels](../../blueprint/roadmap/Physics/quantum-mechanics/particle-in-a-box-and-one-dimensional-models/box-energy.md) (linked to Lean)<br>[`QuantumMechanics.InfiniteSquareWell`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/InfiniteSquareWell/Basic.lean#L46) (Physlib)<br>[Finite-difference energies of a particle in a box](../../blueprint/roadmap/Physics/quantum-mechanics/particle-in-a-box-and-one-dimensional-models/finite-difference-box-energies.md) (new planned page) | Covered in Atlas |
| Tunnelling through a rectangular barrier | MIT 8.04; Berkeley Physics 137A | [`QuantumMechanics.RectangularBarrier.reflection_add_transmission_eq_one`](https://github.com/leanprover-community/physlib/blob/044fec03c76fa14d51aa542517618eeb2151d4e4/PhyslibAlpha/QuantumMechanics/RectangularBarrier/ProbabilityCurrent.lean#L197) (PhyslibAlpha, `044fec03c76f`) | Covered upstream |
| Angular momentum and spin | MIT 8.05; Berkeley Physics 137B | [`QuantumMechanics.angularMomentumDimThreeOperator`](https://github.com/leanprover-community/physlib/blob/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/QuantumMechanics/Operators/SpaceD/AngularMomentum/DimThree.lean#L76) (Physlib, `044fec03c76f`)<br>[`PhyslibAlpha.Sl2.toMatrix'_standard_one_Jz`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/QuantumMechanics/AngularMomentum/SpinHalf.lean#L78) (PhyslibAlpha) | Partly covered upstream |

### Atomic physics

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Hydrogen spectrum and the Rydberg formula | MIT 8.04, 8.05; 8.13 (optical emission spectra of hydrogenic atoms); Oxford third year (atomic and laser physics); practical OP32 | [`QuantumMechanics.HydrogenAtom.transitionFrequency_eq`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Hydrogen/Rydberg.lean#L274) (Physlib)<br>[`QuantumMechanics.HydrogenAtom.balmerFrequency_lt_lymanFrequency`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Hydrogen/Rydberg.lean#L363) (Physlib)<br>[Rydberg formula for inverse transition wavelengths](../../blueprint/roadmap/Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/wavelength-inv-eq-rydberg-wavenumber.md) (linked to Lean)<br>[Reduced-mass isotope shift of hydrogenic lines](../../blueprint/roadmap/Physics/quantities-and-measurement/spectral-and-diffraction-observables/reduced-mass-isotope-shift-of-hydrogenic-lines.md) (new planned page) | Covered upstream |
| Perturbation theory, fine structure, Zeeman effect and optical pumping | MIT 8.06; 8.13 (optical pumping of rubidium vapor); Oxford third year (atomic and laser physics); practicals OP33, OP34 | [`Chemistry.QuantitativeNMR.zeeman_transition_freq`](../../PhyslibExt/Chemistry/QuantitativeNMR.lean#L162) (PhyslibExt, proved)<br>**Gap:** No page states first-order perturbation theory, the fine-structure formula, the Landé g-factor or the Breit–Rabi formula; only nuclear Zeeman energies appear (Chemistry, NMR). *Next:* Formalizable once a finite-dimensional perturbation page exists: first-order energy shifts as diagonal matrix elements, then the Landé g-factor from angular-momentum algebra. | **Gap** |

### Statistical physics

For a first course, follow [Statistical mechanics: from microstates to one interacting bond](statistical-mechanics-undergraduate.md). It starts with counting configurations and ends with a four-state calculation before introducing the thermodynamic limit.

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Canonical and microcanonical ensembles, ideal gas | MIT 8.044, 8.08; Oxford second year (thermal physics); Berkeley Physics 112 | [`CanonicalEnsemble.partitionFunction`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/StatisticalMechanics/CanonicalEnsemble/Basic.lean#L615) (Physlib)<br>[`CanonicalEnsemble.helmholtzFreeEnergy`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/StatisticalMechanics/CanonicalEnsemble/Basic.lean#L686) (Physlib)<br>[`IdealGas.ideal_gas_law`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/StatisticalMechanics/MicroCanonicalEnsemble/IdealGas.lean#L196) (Physlib) | Covered upstream |
| Blackbody radiation | MIT 8.044; Oxford second year (thermal physics) | [`BlackBody.spectralRadiance`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Blackbody/PlancksLaw.lean#L100) (Physlib)<br>[`BlackBody.spectralRadianceWave_eq_spectralRadiance`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Blackbody/PlancksLaw.lean#L215) (Physlib)<br>*Wien's displacement law and the Stefan–Boltzmann law have no declaration or page.* | Covered upstream |

### Thermal physics

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Thermodynamics of ideal gases and cycles | MIT 8.044; Oxford second year (thermal physics); practicals GP32, GP46 | [`adiabatic_relation_log`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Thermodynamics/IdealGas/Basic.lean#L46) (Physlib)<br>[Engineering thermodynamics and heat transfer](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/README.md) (folder) | Covered upstream |

### Condensed matter

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Crystal lattices, reciprocal lattice and X-ray diffraction | Oxford third year (condensed matter physics, core); practical SS16; MIT 8.13 (X-ray physics) | [`Physlib.CondensedMatter.Crystal.bravais`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/CondensedMatter/Crystal/Bravais/Basic.lean#L58) (Physlib)<br>[Reciprocal lattice](../../blueprint/roadmap/Geometry/discrete-geometry/part-02/reciprocal-lattices-and-brillouin-zones/reciprocal.md) (linked to Lean)<br>[Interplanar spacing of a cubic lattice](../../blueprint/roadmap/Chemistry/analytical-chemistry/x-ray-diffraction/interplanar-spacing-of-a-cubic-lattice.md) (planned)<br>[Laue condition is equivalent to Bragg's law](../../blueprint/roadmap/Physics/quantities-and-measurement/spectral-and-diffraction-observables/laue-condition-and-bragg-law.md) (new planned page) | New planned pages |
| Electron bands and tight binding | Oxford third year (condensed matter physics, core) | [`CondensedMatter.TightBindingChain.energyEigenstate`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/CondensedMatter/TightBindingChain/Basic.lean#L422) (Physlib)<br>*Bloch's theorem in general, effective mass and semiconductor statistics have no page.* | Covered upstream |

### Condensed matter laboratory

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Resistivity, sheet resistance and the Hall effect | Oxford practical SS03 (Hall effect in semiconductors); Berkeley Physics 111B (Hall effect in semiconductor; van der Pauw) | [Hall coefficient of the Drude model](../../blueprint/roadmap/Physics/quantities-and-measurement/electrical-transport-measurements/hall-coefficient-of-the-drude-model.md) (new planned page)<br>[Unique sheet resistance from two van der Pauw resistances](../../blueprint/roadmap/Physics/quantities-and-measurement/electrical-transport-measurements/unique-sheet-resistance-from-van-der-pauw.md) (new planned page)<br>[Van der Pauw theorem](../../blueprint/roadmap/Physics/quantities-and-measurement/electrical-transport-measurements/van-der-pauw-theorem.md) (new planned page, still to expand) | New planned pages |
| Superconductivity (London equations, flux quantization) | MIT 8.13 (superconductivity); Oxford practicals SS08, SS09 | [Exponential screening of a magnetic field in the London model](../../blueprint/roadmap/Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/superconducting-order-parameter/london-field-penetration-into-a-half-space.md) (new planned page)<br>[Fluxoid quantization along a current-free loop](../../blueprint/roadmap/Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/superconducting-order-parameter/fluxoid-quantization-along-a-current-free-loop.md) (new planned page)<br>[Phase equations of the two-amplitude Josephson junction model](../../blueprint/roadmap/Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/superconducting-order-parameter/josephson-phase-equations-of-the-two-amplitude-model.md) (new planned page)<br>These pages state the phenomenological London and two-amplitude models; a microscopic derivation of the London equation is not stated. | New planned pages |

### Nuclear and particle physics

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Radioactive decay law and lifetimes | Oxford third year (nuclear and particle physics, core); practicals NP04, NP08; MIT 8.13 (speed and mean life of cosmic-ray muons); Oxford first-year computing practical CO67 | [`EarthScience.decay_halfLife_unique`](../../PhyslibExt/EarthScience/RadioactiveDecay.lean#L82) (PhyslibExt, proved)<br>[Moments of the exponential distribution](../../blueprint/roadmap/Probability/distributions/continuous/exponential-distribution/README.md) (folder)<br>[Maximum-likelihood mean life from decays observed in a finite window](../../blueprint/roadmap/Physics/quantities-and-measurement/radiation-counting-and-detector-response/mean-life-mle-from-a-finite-time-window.md) (new planned page) | Covered in Atlas |
| Standard Model structure | Oxford third year (nuclear and particle physics, core) | [`StandardModel.HiggsVec`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Particles/StandardModel/HiggsBoson/Basic.lean#L109) (Physlib) | Partly covered upstream |

### Measurement and inference

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Counting statistics and background subtraction | MIT 8.13 (Poisson statistics); Oxford practical GP01 (radioactivity and statistics) | [Point counts of a Poisson point process are Poisson](../../blueprint/roadmap/Probability/point-processes/poisson-point-processes/map-apply-eq-poisson-measure.md) (linked to Lean)<br>[Poisson log-likelihood of counts](../../blueprint/roadmap/Probability/statistical-estimation/likelihood-and-maximum-likelihood-estimators/poisson-log-lik.md) (linked to Lean)<br>[Optimal division of counting time between source and background](../../blueprint/roadmap/Physics/quantities-and-measurement/radiation-counting-and-detector-response/optimal-counting-time-split-source-background.md) (new planned page) | New planned pages |
| Propagation of measurement uncertainty | MIT 8.13 (error analysis throughout); Oxford practical DA01 (basic data analysis); Berkeley Physics 111B (statistical and systematic errors) | [First-order law of propagation of uncertainty, correlated inputs](../../blueprint/roadmap/Physics/quantities-and-measurement/propagation-of-measurement-uncertainty/measurement-function-linearized-variance.md) (linked to Lean)<br>[`Chemistry.Uncertainty.measurementFunction_linearizedVariance_firstOrder`](../../PhyslibExt/Chemistry/Uncertainty/Propagation.lean#L177) (PhyslibExt, proved) | Covered in Atlas |
| Units, dimensions and dimensionless groups | Cross-cutting in all three programs (no single course) | [`Dimensionful`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Units/Basic.lean#L402) (Physlib)<br>[Quantity calculus and dimensionless groups](../../blueprint/roadmap/Physics/quantities-and-measurement/quantity-calculus-and-dimensionless-groups/README.md) (folder) | Covered upstream |
| Least-squares fitting of data | MIT 8.13 (data fitting in every experiment); Oxford practical DA01; Berkeley Physics 77 (recommended) | [Generalized least squares](../../blueprint/roadmap/Probability/linear-models-multivariate/generalized-least-squares/README.md) (folder)<br>[Analytical calibration and inverse prediction](../../blueprint/roadmap/Chemistry/analytical-chemistry/analytical-calibration-and-inverse-prediction/README.md) (folder) | Planned page |

### Instrumentation

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Detector dead time | MIT 8.13 (Compton scattering: pulse-height analyser dead time); the paralyzable model's page cites the research literature, not a course source | [Non-paralyzable dead-time correction](../../blueprint/roadmap/Physics/quantities-and-measurement/radiation-counting-and-detector-response/non-paralyzable-dead-time-correction.md) (new planned page)<br>[Maximum recorded rate of a paralyzable counter](../../blueprint/roadmap/Physics/quantities-and-measurement/radiation-counting-and-detector-response/paralyzable-dead-time-maximum-rate.md) (new planned page) | New planned pages |
| Johnson and shot noise | MIT 8.13 (Johnson noise and shot noise); Berkeley Physics 111B (low light signals: introduction to noise) | [`PhyslibExt.Electronics.IdealPhotonCountingCurrent.variance_countCurrent_eq_sq_charge_mul_rate_div`](../../PhyslibExt/Electronics/IdealPhotonCountingCurrent.lean#L221) (PhyslibExt, proved)<br>[`PhyslibExt.Communications.TwoStageNoiseBudget.noiseFactor_twoStageOutput_of_uncorrelated`](../../PhyslibExt/Communications/TwoStageNoiseBudget.lean#L173) (PhyslibExt, proved)<br>[Campbell's formula](../../blueprint/roadmap/Probability/point-processes/poisson-point-processes/lintegral-lintegral.md) (linked to Lean)<br>[Johnson–Nyquist noise spectral density](../../blueprint/roadmap/Physics/quantities-and-measurement/noise-and-phase-sensitive-detection/johnson-nyquist-noise-spectral-density.md) (new planned page, still to expand)<br>[Total Johnson noise on a shunted resistor is k_BT/C](../../blueprint/roadmap/Physics/quantities-and-measurement/noise-and-phase-sensitive-detection/johnson-noise-of-a-shunted-resistor-kt-over-c.md) (new planned page)<br>[Schottky shot-noise formula](../../blueprint/roadmap/Physics/quantities-and-measurement/noise-and-phase-sensitive-detection/schottky-shot-noise-formula.md) (new planned page) | New planned pages |
| Phase-sensitive (lock-in) detection | Berkeley Physics 111B (low light signal measurements, appendix D) | [Output of a switching phase-sensitive detector](../../blueprint/roadmap/Physics/quantities-and-measurement/noise-and-phase-sensitive-detection/switching-phase-sensitive-detector-output.md) (new planned page) | New planned pages |

### Nuclear spectroscopy (safe observables)

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Compton scattering and detector energy calibration | MIT 8.13 (Compton scattering; X-ray physics) | [Compton scattering energy relation](../../blueprint/roadmap/Physics/quantities-and-measurement/radiation-counting-and-detector-response/compton-scattering-energy-relation.md) (new planned page)<br>[Compton edge energy](../../blueprint/roadmap/Physics/quantities-and-measurement/radiation-counting-and-detector-response/compton-edge-energy.md) (new planned page) | New planned pages |

### Electronics

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Linear circuits, diodes, transistors and feedback amplifiers | Berkeley Physics 111A (linear circuits, diodes, JFETs, op amps); Oxford practicals EL00–EL03, EL20, EL23, EL26 | [`PhyslibExt.Electronics.FiniteGainFeedback.output_eq_closedLoopGain_mul`](../../PhyslibExt/Electronics/FiniteGainFeedback.lean#L94) (PhyslibExt, proved)<br>[`PhyslibExt.Electronics.CanonicalDiodePort.diodeCurrent`](../../PhyslibExt/Electronics/CanonicalDiodePort.lean#L119) (PhyslibExt, proved)<br>[Frequency response of first-order low-pass and high-pass filters](../../blueprint/roadmap/InformationTheory/signal-processing/filters-and-frequency-response/frequency-response-of-first-order-low-pass-and-high-pass-filters.md) (planned) | Covered in Atlas |
| Analog-to-digital conversion, quantization and sampling | Berkeley Physics 111A (Lab 10, ADC and DAC); Oxford practical EL21 (digitization and sampling) | [`PhyslibExt.Instrumentation.ApertureJitterBudget.abs_quantize_sampled_sub_le`](../../PhyslibExt/Instrumentation/ApertureJitterBudget.lean#L232) (PhyslibExt, proved)<br>[`PhyslibExt.Instrumentation.DACLevelError.abs_dacLevel_add_one_sub_sub_le`](../../PhyslibExt/Instrumentation/DACLevelError.lean#L120) (PhyslibExt, proved)<br>[`PhyslibExt.BiomedicalInstrumentation.Aliasing.sin_alias_not_identified`](../../PhyslibExt/BiomedicalInstrumentation/Aliasing.lean#L75) (PhyslibExt, proved)<br>[The sampling map: aliasing and noninjectivity](../../blueprint/roadmap/Analysis/harmonic-analysis/fourier-transform/nyquist-shannon-sampling-theorem/sampling-map-aliasing-and-noninjectivity.md) (planned) | Covered in Atlas |

### Atomic spectroscopy (safe observables)

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Line shapes and spectral observables | MIT 8.13 (Doppler-free laser spectroscopy; pulsed NMR spin echoes); Oxford practicals OP30, SS14 | [Maxwell–Boltzmann speed distribution](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/kinetic-theory-of-gases/mb-speed.md) (linked to Lean)<br>[Doppler-broadened line profile](../../blueprint/roadmap/Physics/quantities-and-measurement/spectral-and-diffraction-observables/doppler-broadened-line-profile.md) (new planned page)<br>[Hahn spin echo refocuses static dephasing](../../blueprint/roadmap/Physics/quantities-and-measurement/spectral-and-diffraction-observables/hahn-spin-echo-refocusing.md) (new planned page) | New planned pages |

### Atomic and nuclear laboratory

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Mössbauer, Franck–Hertz, photoelectric and Rutherford experiments | MIT 8.13 (Mössbauer spectroscopy; Franck–Hertz; photoelectric effect; Rutherford scattering); Oxford practicals GP14, GP15 | Nothing found<br>**Gap:** Rutherford's cross section and the photoelectric relation are formalizable but have no page; Mössbauer recoil-free fractions and Franck–Hertz curves depend on empirical models. *Next:* Next candidates: Rutherford differential cross section from the Coulomb deflection angle; Einstein's photoelectric relation with a linear fit for h/e. | **Gap** |

### Astronomy

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| 21 cm radio astronomy and Galactic rotation | MIT 8.13 (21-cm radio astrophysics) | [Tangent-point method for a rotation curve](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/tangent-point-method-for-a-rotation-curve.md) (new planned page) | New planned pages |
| Stellar distances and masses (parallax, distance modulus, binary masses) | Oxford practicals AS33, AS35, AS37; MIT 12.410 (observational techniques of optical astronomy, communication-intensive option) | Nothing found<br>**Gap:** No page on main; prepared separately in this curriculum review as three statements (symmetric parallax, extinction-free distance modulus, projected circular double-lined binary mass) and not duplicated here. *Next:* Transit depth (R_p/R_*)² for AS33 remains open. | **Gap** |

### Continuum mechanics

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Fluid dynamics | Oxford third year (fluids, option) | [`FluidDynamics.navier_stokes_iff_convective_navier_stokes`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/FluidDynamics/CauchyFlow/NavierStokes.lean#L78) (Physlib)<br>[`EarthScience.bernoulli_along_streamline`](../../PhyslibExt/EarthScience/BernoulliStreamline.lean#L137) (PhyslibExt, proved)<br>[Fluid mechanics](../../blueprint/roadmap/Physics/fluid-mechanics/README.md) (folder) | Covered upstream |

### Quantum information

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Qubits and quantum information experiments | MIT 8.13 (quantum information processing); Oxford practicals OP37–OP39 | [`QuantumMechanics.Qubit.finrank_eq_two`](https://github.com/leanprover-community/physlib/blob/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/QuantumMechanics/HilbertSpaces/Qubit/Basic.lean#L60) (Physlib, `044fec03c76f`)<br>[`CPTPMap.quantumCapacity`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/QuantumInfo/Capacity/Capacity.lean#L133) (QuantumInfo) | Partly covered upstream |

### Numerical physics

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Numerical integration of equations of motion | Oxford computing practicals CO61, CO62, CO66; Berkeley Physics 77 (recommended) | [First-order convergence of the explicit Euler method](../../blueprint/roadmap/Analysis/numerical-analysis/euler-method/explicit-euler-first-order-convergence.md) (wanted statement)<br>[`MechanicalIntegrators.symplecticEuler_energy_not_preserved`](../../PhyslibExt/Numerical/MechanicalIntegrators.lean#L110) (PhyslibExt, proved)<br>[Störmer–Verlet integration of the harmonic oscillator](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/numerical-integration-of-oscillators/stormer-verlet-for-the-harmonic-oscillator.md) (new planned page) | New planned pages |
| Relaxation methods for Laplace's equation | Oxford computing practical CO25 | [Stationary iterative methods](../../blueprint/roadmap/Analysis/numerical-analysis/stationary-iterative-methods/README.md) (folder)<br>*The discrete maximum principle for the five-point Laplacian has no page.* | Planned page |
| Monte Carlo integration | Oxford computing practical CO65; MIT 8.13 (Poisson statistics Monte Carlo) | [Laws of large numbers and random series](../../blueprint/roadmap/Probability/laws-of-large-numbers/README.md) (folder) | Planned page |

### Biophysics laboratory

| Topic | Where it is taught | What exists | Status |
|---|---|---|---|
| Optical trapping and Brownian motion | MIT 8.13 (optical trapping); Oxford practical BP02; Berkeley Physics 111B (optical trap; Brownian motion in cells) | [`Mechanics.LinearRandomResponse.variance_brownian_diffQuot`](../../PhyslibExt/Mechanics/LinearRandomResponse.lean#L319) (PhyslibExt, proved)<br>**Gap:** No page states trap-stiffness calibration by equipartition or by the Lorentzian power spectrum of a trapped bead. *Next:* Formalizable: stationary variance k_BT/κ of the Ornstein–Uhlenbeck position process. | **Gap** |

## New planned pages

Each page states its hypotheses, conventions and degenerate cases, lists its prerequisites, and cites an official course source, except the paralyzable-counter page, which cites a published research article and a research preprint instead; most also cite an open primary source, and the compton-edge, shunted-resistor noise, Doppler-profile, switching-detector and finite-difference pages cite course material only. Pages marked *still to expand* need prerequisites that no page states yet; their expansion section names them.

- [Optimal division of counting time between source and background](../../blueprint/roadmap/Physics/quantities-and-measurement/radiation-counting-and-detector-response/optimal-counting-time-split-source-background.md) (theorem)
- [Non-paralyzable dead-time correction](../../blueprint/roadmap/Physics/quantities-and-measurement/radiation-counting-and-detector-response/non-paralyzable-dead-time-correction.md) (theorem)
- [Maximum recorded rate of a paralyzable counter](../../blueprint/roadmap/Physics/quantities-and-measurement/radiation-counting-and-detector-response/paralyzable-dead-time-maximum-rate.md) (theorem)
- [Maximum-likelihood mean life from decays observed in a finite window](../../blueprint/roadmap/Physics/quantities-and-measurement/radiation-counting-and-detector-response/mean-life-mle-from-a-finite-time-window.md) (theorem)
- [Compton scattering energy relation](../../blueprint/roadmap/Physics/quantities-and-measurement/radiation-counting-and-detector-response/compton-scattering-energy-relation.md) (theorem)
- [Compton edge energy](../../blueprint/roadmap/Physics/quantities-and-measurement/radiation-counting-and-detector-response/compton-edge-energy.md) (lemma)
- [Johnson–Nyquist noise spectral density](../../blueprint/roadmap/Physics/quantities-and-measurement/noise-and-phase-sensitive-detection/johnson-nyquist-noise-spectral-density.md) (theorem) *(still to expand)*
- [Total Johnson noise on a shunted resistor is k_BT/C](../../blueprint/roadmap/Physics/quantities-and-measurement/noise-and-phase-sensitive-detection/johnson-noise-of-a-shunted-resistor-kt-over-c.md) (theorem)
- [Schottky shot-noise formula](../../blueprint/roadmap/Physics/quantities-and-measurement/noise-and-phase-sensitive-detection/schottky-shot-noise-formula.md) (theorem)
- [Doppler-broadened line profile](../../blueprint/roadmap/Physics/quantities-and-measurement/spectral-and-diffraction-observables/doppler-broadened-line-profile.md) (theorem)
- [Reduced-mass isotope shift of hydrogenic lines](../../blueprint/roadmap/Physics/quantities-and-measurement/spectral-and-diffraction-observables/reduced-mass-isotope-shift-of-hydrogenic-lines.md) (theorem)
- [Hahn spin echo refocuses static dephasing](../../blueprint/roadmap/Physics/quantities-and-measurement/spectral-and-diffraction-observables/hahn-spin-echo-refocusing.md) (theorem)
- [Tangent-point method for a rotation curve](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/tangent-point-method-for-a-rotation-curve.md) (theorem)
- [Output of a switching phase-sensitive detector](../../blueprint/roadmap/Physics/quantities-and-measurement/noise-and-phase-sensitive-detection/switching-phase-sensitive-detector-output.md) (theorem)
- [Unique sheet resistance from two van der Pauw resistances](../../blueprint/roadmap/Physics/quantities-and-measurement/electrical-transport-measurements/unique-sheet-resistance-from-van-der-pauw.md) (theorem)
- [Van der Pauw theorem](../../blueprint/roadmap/Physics/quantities-and-measurement/electrical-transport-measurements/van-der-pauw-theorem.md) (theorem) *(still to expand)*
- [Hall coefficient of the Drude model](../../blueprint/roadmap/Physics/quantities-and-measurement/electrical-transport-measurements/hall-coefficient-of-the-drude-model.md) (theorem)
- [Laue condition is equivalent to Bragg's law](../../blueprint/roadmap/Physics/quantities-and-measurement/spectral-and-diffraction-observables/laue-condition-and-bragg-law.md) (theorem)
- [Störmer–Verlet integration of the harmonic oscillator](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/numerical-integration-of-oscillators/stormer-verlet-for-the-harmonic-oscillator.md) (theorem)
- [Finite-difference energies of a particle in a box](../../blueprint/roadmap/Physics/quantum-mechanics/particle-in-a-box-and-one-dimensional-models/finite-difference-box-energies.md) (theorem)

## Open gaps

- **Interference and diffraction instruments (Michelson, gratings, Fraunhofer)** (MIT 8.13 (Michelson interferometer); Oxford practicals OP11–OP14, OP22; Berkeley Physics 110A). No page or declaration states two-beam fringe counting, grating equation with resolving power, or the Fraunhofer single-slit pattern. *Next:* Formalizable: grating maxima and resolving power N·m from a finite sum of phasors; Fraunhofer pattern as a Fourier transform of the aperture.
- **Perturbation theory, fine structure, Zeeman effect and optical pumping** (MIT 8.06; 8.13 (optical pumping of rubidium vapor); Oxford third year (atomic and laser physics); practicals OP33, OP34). No page states first-order perturbation theory, the fine-structure formula, the Landé g-factor or the Breit–Rabi formula; only nuclear Zeeman energies appear (Chemistry, NMR). *Next:* Formalizable once a finite-dimensional perturbation page exists: first-order energy shifts as diagonal matrix elements, then the Landé g-factor from angular-momentum algebra.
- **Mössbauer, Franck–Hertz, photoelectric and Rutherford experiments** (MIT 8.13 (Mössbauer spectroscopy; Franck–Hertz; photoelectric effect; Rutherford scattering); Oxford practicals GP14, GP15). Rutherford's cross section and the photoelectric relation are formalizable but have no page; Mössbauer recoil-free fractions and Franck–Hertz curves depend on empirical models. *Next:* Next candidates: Rutherford differential cross section from the Coulomb deflection angle; Einstein's photoelectric relation with a linear fit for h/e.
- **Stellar distances and masses (parallax, distance modulus, binary masses)** (Oxford practicals AS33, AS35, AS37; MIT 12.410 (observational techniques of optical astronomy, communication-intensive option)). No page on main; prepared separately in this curriculum review as three statements (symmetric parallax, extinction-free distance modulus, projected circular double-lined binary mass) and not duplicated here. *Next:* Transit depth (R_p/R_*)² for AS33 remains open.
- **Optical trapping and Brownian motion** (MIT 8.13 (optical trapping); Oxford practical BP02; Berkeley Physics 111B (optical trap; Brownian motion in cells)). No page states trap-stiffness calibration by equipartition or by the Lorentzian power spectrum of a trapped bead. *Next:* Formalizable: stationary variance k_BT/κ of the Ornstein–Uhlenbeck position process.
- **Blackbody radiation**: Wien's displacement law and the Stefan–Boltzmann law have no declaration or page.
- **Electron bands and tight binding**: Bloch's theorem in general, effective mass and semiconductor statistics have no page.
- **Relaxation methods for Laplace's equation**: The discrete maximum principle for the five-point Laplacian has no page.

## Positive reuse

Many core lecture topics already have exact upstream statements to build on: energy conservation of the harmonic oscillator, the damping regimes, the pendulum's small-angle limit, the Euler–Lagrange equations, Gauss's and Ampère's laws, the twin paradox, the quantum oscillator spectrum, the Rydberg formula and spectral series, the canonical partition function and Helmholtz free energy, the ideal-gas law, Planck's law and the Friedmann equation. On the laboratory side, Atlas already states quantization and DAC error budgets, aliasing, finite-gain feedback, the Shockley diode law, first-order uncertainty propagation, generalized least squares and boxcar shot noise. New pages reuse these rather than restate them.
