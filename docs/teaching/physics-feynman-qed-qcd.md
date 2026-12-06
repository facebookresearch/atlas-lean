# Feynman's QED and QCD research papers: a paper-to-concept guide

This guide maps Richard P. Feynman's research papers on quantum electrodynamics, partons and strong-interaction phenomenology to planned graph pages. It keeps four kinds of content apart:

1. **Feynman's QED** (1948–1950): fixed-order space-time rules, the pole prescription, regularization.
2. **Feynman's scaling proposal** (1969): a hypothesis about inclusive distributions in hadron collisions (no planned page; see the open questions below).
3. **Field–Feynman phenomenology** (1977–1978): the hard-scattering model with fitted inputs, and the recursive fragmentation ansatz (no planned page; see the open questions below).
4. **Perturbative QCD by other authors** that Feynman, Field and Fox applied in 1978: asymptotic freedom (Gross and Wilczek; Politzer) and leading-order evolution (Altarelli and Parisi). Feynman did not invent QCD or discover asymptotic freedom, and the pages do not say he did.

No page asserts that interacting four-dimensional QED or QCD has been constructed, and no fit to data is stated as a theorem. Every planned page is a fixed-order identity, a conditional theorem about an explicitly stated model, or a definition.

## Teaching route: color before running

For an advanced particle-physics class that already uses QFT notation, start with [Partons and quantum chromodynamics](../../blueprint/roadmap/Physics/quantum-field-theory/partons-and-quantum-chromodynamics/README.md). It leads from the quark color triplet and gluon octet through a constant-potential test that distinguishes QCD from QED, then to a two-scale calculation and its infrared limit. The historical hard-scattering and evolution pages are optional, in that order.

What can a student check at each stage?

- **Proved in Lean:** the pinned Physlib [identifies the eight Gell-Mann matrices](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/GellMann/SpecialCases.lean#L99) (`SULieAlgebra.gellMannMatrices_three`). The same pin gives the [conjugation action on a fundamental–antifundamental pair and its invariant scalar line](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/LocalGaugeData/SU/Invariants/FundAnti.lean#L100-L122). These supply the matrices and the singlet for the exchange calculation; they do not by themselves give its two eigenvalues. Physlib also treats the [field strength in a local gauge field algebra](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalFieldTheory/GaugeTheory/GaugeBoson/LocalGauge/FieldStrength.lean). Pinned Mathlib proves the [logarithm-of-a-power identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean#L287) (`Real.log_pow`) used in the comparison. None of these results computes the QCD beta function.
- **Planned Blueprint definitions:** the coupling, hard-scattering model and parton evolution are the three articles below. The exercise uses the first article's one-loop expression as an input; it does not derive its coefficient. The evolution article leaves the matrix entries as parameters.
- **Physics, not a theorem of the model:** the absence of isolated colored particles is an observation about the spectrum. The distributions used to describe hadron production require phenomenological input; they cannot be read off from the one-loop coupling.

## Planned pages

| Page | Kind | Source and locator | Category |
|---|---|---|---|
| [Feynman's positive-frequency delta function](../../blueprint/roadmap/Physics/quantum-field-theory/quantum-electrodynamics/feynman-delta-plus-function.md) | definition | Space-Time Approach (1949), Eq. (3), p. 772 | Feynman QED |
| [Feynman's pole prescription](../../blueprint/roadmap/Physics/quantum-field-theory/quantum-electrodynamics/feynman-pole-prescription.md) | theorem | Theory of Positrons (1949), Sec. 6, Eqs. (31)–(33), p. 757; Eq. (17), p. 752 | Feynman QED |
| [Gauge cancellation in the Compton amplitude](../../blueprint/roadmap/Physics/quantum-field-theory/quantum-electrodynamics/compton-gauge-cancellation.md) | theorem | Space-Time Approach, Eq. (15), p. 776; p. 780; Eq. (34), p. 781 | Feynman QED |
| [Forced-oscillator vacuum amplitude](../../blueprint/roadmap/Physics/quantum-mechanics/harmonic-oscillator-eigenstates/forced-oscillator-vacuum-amplitude.md) | theorem | Mathematical Formulation (1950), Sec. 3, Eqs. (7)–(15), pp. 442–443 | Feynman QED |
| [Second-order electron mass shift](../../blueprint/roadmap/Physics/quantum-field-theory/quantum-electrodynamics/second-order-electron-mass-shift.md) | theorem, to expand | Space-Time Approach, Eqs. (16)–(21), pp. 776–777 | Feynman QED |
| [Hard-scattering model](../../blueprint/roadmap/Physics/quantum-field-theory/partons-and-quantum-chromodynamics/hard-scattering-model.md) | definition | Field and Feynman (1977), Eqs. (4.1)–(4.5), pp. 2601–2602 | phenomenology |
| [Leading-order strong coupling](../../blueprint/roadmap/Physics/quantum-field-theory/partons-and-quantum-chromodynamics/leading-order-strong-coupling.md) | definition | Feynman, Field and Fox (1978), Eq. (3.1), p. 3323; Gross and Wilczek; Politzer | later QCD |
| [Leading-log parton evolution](../../blueprint/roadmap/Physics/quantum-field-theory/partons-and-quantum-chromodynamics/leading-log-parton-evolution.md) | definition, to expand | Feynman, Field and Fox (1978), Eqs. (3.4)–(3.5), (3.8); Altarelli and Parisi | later QCD |

Two pages, the electron mass shift and the leading-logarithmic evolution, are planned nodes whose Expansion sections name the prerequisites they need. The Field–Feynman article of 1977 and Feynman, Field and Fox (1978) are open in the authors' institutional repository ([1977](https://authors.library.caltech.edu/records/sh6yj-zya21), [1978](https://authors.library.caltech.edu/records/a8xmb-q6107)), as is Feynman's 1969 letter ([1969](https://authors.library.caltech.edu/records/nbmw6-ghd35)).

## Related Physlib modules

At the [pinned Physlib revision](https://github.com/leanprover-community/physlib/tree/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2), the nearest modules are the QED Lagrangian and its gauge invariance on a formal jet algebra, with the Clifford relation for chiral-basis $\gamma$ matrices ([GammaMatrices](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/Particles/QED/GammaMatrices.lean), [GaugeInvariance](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/Particles/QED/GaugeInvariance.lean)); Wick contractions and a Feynman-diagram type ([FeynmanDiagrams](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QFT/PerturbationTheory/FeynmanDiagrams/Basic.lean)); the retarded Klein–Gordon kernel as a boundary value of the resolvent ([BoundaryValue](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalFieldTheory/KleinGordon/RetardedKernel/BoundaryValue.lean)); the oscillator ladder operators; and the $SU(n)$ trace form and Gell-Mann basis.

## Follow-ups not written as pages

- Transverse-momentum scaling: Field and Feynman, Sec. IV B, p. 2602, Eqs. (4.6)–(4.7), describe the high-energy asymptotic form at fixed scaled transverse momentum and angle. What bounds on the convolution would justify that limit? The fitted exponent is not an exact scaling theorem.

- Feynman's 1969 scaling proposal: Very High-Energy Collisions of Hadrons (p. 1416) states that inclusive densities are distributed as $dP_z/E$ times a function of the transverse momentum and $P_z/W$ that becomes independent of $W$, and concludes that the mean multiplicity rises logarithmically with $W$. An exact theorem needs a source that states the hypotheses and the limit it reaches; which precise form of the logarithmic rise does a published text state?
- Field and Feynman's recursive quark jet (Nuclear Physics B 136 (1978), 1–76): the density of primary mesons in their chain-decay model and its moments. Which statements about that model, in the journal's numbering, can be checked against the published text?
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
- B. L. Combridge, J. Kripfganz and J. Ranft, "Hadron production at large transverse momentum and QCD", Physics Letters B 70 (1977), 234–238. https://doi.org/10.1016/0370-2693(77)90528-7
- R. Cutler and D. Sivers, "One-gluon-exchange quark scattering and large-$p_T$ inclusive data", Physical Review D 16 (1977), 679–689. https://doi.org/10.1103/PhysRevD.16.679
