# Feynman's QED and QCD research papers: a paper-to-concept guide

This guide maps Richard P. Feynman's research papers on quantum electrodynamics, partons and strong-interaction phenomenology to planned graph pages. It keeps four kinds of content apart:

1. **Feynman's QED** (1948–1950): fixed-order space-time rules, the pole prescription, regularization.
2. **Feynman's parton scaling** (1969): a hypothesis about inclusive distributions.
3. **Field–Feynman phenomenology** (1977–1978): the hard-scattering model and the recursive fragmentation ansatz, with fitted inputs.
4. **Perturbative QCD by other authors** that Feynman, Field and Fox applied in 1978: asymptotic freedom (Gross and Wilczek; Politzer) and leading-order evolution (Altarelli and Parisi). Feynman did not invent QCD or discover asymptotic freedom, and the pages do not say he did.

No page asserts that interacting four-dimensional QED or QCD has been constructed, and no fit to data is stated as a theorem. Every planned page is a fixed-order identity, a conditional theorem about an explicitly stated model, or a definition.

## Planned pages

| Page | Kind | Source and locator | Category |
|---|---|---|---|
| [Feynman's positive-frequency delta function](../../blueprint/roadmap/Physics/quantum-field-theory/quantum-electrodynamics/feynman-delta-plus-function.md) | definition | Space-Time Approach (1949), Eq. (3), p. 772 | Feynman QED |
| [Feynman's pole prescription](../../blueprint/roadmap/Physics/quantum-field-theory/quantum-electrodynamics/feynman-pole-prescription.md) | theorem | Theory of Positrons (1949), Sec. 6, Eqs. (31)–(33), p. 757; Eq. (17), p. 752 | Feynman QED |
| [Gauge cancellation in the Compton amplitude](../../blueprint/roadmap/Physics/quantum-field-theory/quantum-electrodynamics/compton-gauge-cancellation.md) | theorem | Space-Time Approach, Eq. (15), p. 776; p. 780; Eq. (34), p. 781 | Feynman QED |
| [Forced-oscillator vacuum amplitude](../../blueprint/roadmap/Physics/quantum-field-theory/quantum-electrodynamics/forced-oscillator-vacuum-amplitude.md) | theorem | Mathematical Formulation (1950), Sec. 3, Eqs. (7)–(15), pp. 442–443 | Feynman QED |
| [Second-order electron mass shift](../../blueprint/roadmap/Physics/quantum-field-theory/quantum-electrodynamics/second-order-electron-mass-shift.md) | theorem, to expand | Space-Time Approach, Eqs. (16)–(21), pp. 776–777 | Feynman QED |
| [Feynman scaling and logarithmic multiplicity](../../blueprint/roadmap/Physics/quantum-field-theory/partons-and-quantum-chromodynamics/feynman-scaling-logarithmic-multiplicity.md) | conditional theorem | Very High-Energy Collisions of Hadrons (1969), pp. 1415–1416 | parton scaling |
| [Hard-scattering model](../../blueprint/roadmap/Physics/quantum-field-theory/partons-and-quantum-chromodynamics/hard-scattering-model.md) | definition | Field and Feynman (1977), Eqs. (4.1)–(4.5), pp. 2601–2602 | phenomenology |
| [Power-law transverse-momentum scaling](../../blueprint/roadmap/Physics/quantum-field-theory/partons-and-quantum-chromodynamics/hard-scattering-power-law.md) | conditional theorem | Field and Feynman (1977), Eqs. (4.6)–(4.7), p. 2602 | phenomenology |
| [Recursive quark-jet momentum sum](../../blueprint/roadmap/Physics/quantum-field-theory/partons-and-quantum-chromodynamics/recursive-quark-jet-momentum-sum.md) | theorem about the model | Field and Feynman (1978), Sec. 2, Eqs. (2.1)–(2.7) | fragmentation ansatz |
| [Leading-order strong coupling](../../blueprint/roadmap/Physics/quantum-field-theory/partons-and-quantum-chromodynamics/leading-order-strong-coupling.md) | definition | Feynman, Field and Fox (1978), Eq. (3.1), p. 3323; Gross and Wilczek; Politzer | later QCD |
| [Leading-log parton evolution](../../blueprint/roadmap/Physics/quantum-field-theory/partons-and-quantum-chromodynamics/leading-log-parton-evolution.md) | definition, to expand | Feynman, Field and Fox (1978), Eqs. (3.4)–(3.5), (3.8); Altarelli and Parisi | later QCD |

The two pages marked "to expand" are planned nodes whose proofs need prerequisites no page states yet; their Expansion sections list those prerequisites and the acceptance conditions.

## What the libraries already have

- **Physlib** ([pinned revision](https://github.com/leanprover-community/physlib/tree/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2)): the QED Lagrangian, its gauge and Lorentz invariance on a formal jet algebra, and the Clifford relation for chiral-basis $\gamma$ matrices ([GammaMatrices](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/Particles/QED/GammaMatrices.lean), [GaugeInvariance](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/Particles/QED/GaugeInvariance.lean)); Wick contractions and a Feynman-diagram type ([FeynmanDiagrams](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QFT/PerturbationTheory/FeynmanDiagrams/Basic.lean)); the retarded Klein–Gordon kernel as a boundary value of the resolvent ([BoundaryValue](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalFieldTheory/KleinGordon/RetardedKernel/BoundaryValue.lean)); oscillator ladder operators; the $SU(n)$ trace form and Gell-Mann basis. It has no Feynman (time-ordered) propagator, no scattering amplitude, no driven oscillator, no parton or QCD coupling content. Its lattice QFT module is a stub, and QuantumInfo has nothing on these topics.
- **Mathlib**: tempered distributions, but no Sokhotski–Plemelj identity.
- **Atlas graph**: existence of the Plemelj limits and of the Cauchy principal value (Analysis, distributions), which the $\delta_{+}$ page uses. Nothing on QED amplitudes, partons or QCD; the `quantum-field-theory` field folder so far holds only Dirac monopole quantization and string T-duality.

## Follow-ups not written as pages

- Regulated one-loop vacuum polarization and its transversality (Space-Time Approach, Sec. 7), at fixed order.
- The infrared-regulated vertex correction, Space-Time Approach, Eq. (22), as an identity; comparison with measured Lamb shifts is out of scope.
- Lowest-order QCD two-to-two cross sections (Feynman, Field and Fox, Table I, from Combridge, Kripfganz and Ranft and from Cutler and Sivers), one page per subprocess, starting from the $SU(3)$ completeness relation.
- Feynman's 1981 paper on Yang–Mills theory in 2+1 dimensions: a qualitative mass-gap argument. Only a finite-lattice definition page is a suitable target; the argument stays prose.
- Feynman, Field and Fox (1977), jet correlations: no open full text was found, so nothing was extracted.

## Sources

- R. P. Feynman, "The Theory of Positrons", Physical Review 76 (1949), 749–759. https://doi.org/10.1103/PhysRev.76.749
- R. P. Feynman, "Space-Time Approach to Quantum Electrodynamics", Physical Review 76 (1949), 769–789. https://doi.org/10.1103/PhysRev.76.769
- R. P. Feynman, "Mathematical Formulation of the Quantum Theory of Electromagnetic Interaction", Physical Review 80 (1950), 440–457. https://doi.org/10.1103/PhysRev.80.440
- R. P. Feynman, "Relativistic Cut-Off for Quantum Electrodynamics", Physical Review 74 (1948), 1430–1438. https://doi.org/10.1103/PhysRev.74.1430
- R. P. Feynman, "Space-Time Approach to Non-Relativistic Quantum Mechanics", Reviews of Modern Physics 20 (1948), 367–387. https://doi.org/10.1103/RevModPhys.20.367
- R. P. Feynman, "Very High-Energy Collisions of Hadrons", Physical Review Letters 23 (1969), 1415–1417. https://doi.org/10.1103/PhysRevLett.23.1415
- R. D. Field and R. P. Feynman, "Quark elastic scattering as a source of high-transverse-momentum mesons", Physical Review D 15 (1977), 2590–2616. https://doi.org/10.1103/PhysRevD.15.2590
- R. P. Feynman, R. D. Field and G. C. Fox, "Correlations among particles and jets produced with large transverse momenta", Nuclear Physics B 128 (1977), 1–65. https://doi.org/10.1016/0550-3213(77)90299-1
- R. D. Field and R. P. Feynman, "A parametrization of the properties of quark jets", Nuclear Physics B 136 (1978), 1–76 (preprint CALT-68-618). https://doi.org/10.1016/0550-3213(78)90015-9
- R. P. Feynman, R. D. Field and G. C. Fox, "Quantum-chromodynamic approach for the large-transverse-momentum production of particles and jets", Physical Review D 18 (1978), 3320–3343. https://doi.org/10.1103/PhysRevD.18.3320
- R. P. Feynman, "The qualitative behavior of Yang-Mills theory in 2 + 1 dimensions", Nuclear Physics B 188 (1981), 479–512. https://doi.org/10.1016/0550-3213(81)90005-5
- J. C. Ward, "An Identity in Quantum Electrodynamics", Physical Review 78 (1950), 182. https://doi.org/10.1103/PhysRev.78.182
- D. J. Gross and F. Wilczek, "Ultraviolet Behavior of Non-Abelian Gauge Theories", Physical Review Letters 30 (1973), 1343–1346. https://doi.org/10.1103/PhysRevLett.30.1343
- H. D. Politzer, "Reliable Perturbative Results for Strong Interactions?", Physical Review Letters 30 (1973), 1346–1349. https://doi.org/10.1103/PhysRevLett.30.1346
- G. Altarelli and G. Parisi, "Asymptotic freedom in parton language", Nuclear Physics B 126 (1977), 298–318. https://doi.org/10.1016/0550-3213(77)90384-4
- S. M. Berman, J. D. Bjorken and J. B. Kogut, "Inclusive Processes at High Transverse Momentum", Physical Review D 4 (1971), 3388–3418. https://doi.org/10.1103/PhysRevD.4.3388
- B. L. Combridge, J. Kripfganz and J. Ranft, "Hadron production at large transverse momentum and QCD", Physics Letters B 70 (1977), 234–238. https://doi.org/10.1016/0370-2693(77)90528-7
- R. Cutler and D. Sivers, "One-gluon-exchange quark scattering and large-$p_T$ inclusive data", Physical Review D 16 (1977), 679–689. https://doi.org/10.1103/PhysRevD.16.679
