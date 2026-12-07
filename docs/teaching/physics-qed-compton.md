# Teaching quantum electrodynamics through Compton scattering

The [graduate QED module](../../blueprint/roadmap/Physics/quantum-field-theory/quantum-electrodynamics/README.md) is a four-step route for students who know elementary QFT, special relativity and Dirac spinors. Read it in order: a local phase and its conserved current; charge counting in two diagrams; a polarization shift that cancels only in their sum; and the differential cross section. The same right-angle collision tests both the matrix element and the angular law.

## What is proved, and in which model?

- **Proved in Lean:** pinned Physlib's [gauge covariance and Lagrangian invariance, §§D–E](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/Particles/QED/GaugeInvariance.lean) concern a formal algebra of field coordinates and their derivatives. They do not assert a quantum scattering amplitude.
- **Blueprint statements:** the [two-diagram Ward cancellation](../../blueprint/roadmap/Physics/quantum-field-theory/quantum-electrodynamics/compton-gauge-cancellation.md) and the [Klein–Nishina angular law](../../blueprint/roadmap/Physics/quantum-field-theory/quantum-electrodynamics/klein-nishina-differential-cross-section.md) are informal. The [Compton energy relation](../../blueprint/roadmap/Physics/quantities-and-measurement/radiation-counting-and-detector-response/compton-scattering-energy-relation.md) supplies kinematics; it does not predict how often scattering occurs.
- **Prediction versus observation:** the module computes a tree-level cross section for a free target, not a measured count. [MIT Junior Lab, *Compton Scattering*, §§III–IV](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/resources/mit8_13-14f16-s17exp1/) treats the experimental comparison separately. Neither this comparison nor the fixed-order calculation constructs nonperturbative QED.

For the historical sources, use the [Feynman QED/QCD paper-to-concept guide](physics-feynman-qed-qcd.md).
