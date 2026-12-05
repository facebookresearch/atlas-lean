---
kind: coverage
status: in-progress
---

# ATLAS coverage

Each documented public declaration of the ATLAS v2 libraries, instances aside, gets one
roadmap article, which `scripts/sync_wiki.py declarations` writes from its docstring; a
declaration the Lean index does not select waits for an editor. The counts below are of
documented non-instance declarations, so they include any whose article that sync has
yet to write. The standalone `Atlas/` developments are not decomposed yet,
and the archived v1 release is not part of the wiki. Progress percentages and target
counts cover only the decomposed rows below; they are not repository-wide coverage.

| Area | Coverage | Evidence |
| --- | --- | --- |
| v2 / MathlibExt | DECOMPOSED | [81345 documented public non-instance declarations](../roadmap/README.md) across 28 subjects; 2664 instances and 21739 undocumented public non-instance declarations are not articles. |
| v2 / CSLibExt | DECOMPOSED | [31906 documented public non-instance declarations](../roadmap/README.md) across 14 subjects; 598 instances and 7676 undocumented public non-instance declarations are not articles. |
| v2 / PhyslibExt | DECOMPOSED | [12283 documented public non-instance declarations](../roadmap/README.md) across 11 subjects; 255 instances and 12020 undocumented public non-instance declarations are not articles. |
| v2 / Domains | DECOMPOSED | [10928 documented public non-instance declarations](../roadmap/README.md) across 11 subjects; 124 instances and 2192 undocumented public non-instance declarations are not articles. |
| v2 / WantedExt | DECOMPOSED | [21376 documented public non-instance declarations](../roadmap/README.md) across 27 subjects; 86 instances and 1151 undocumented public non-instance declarations are not articles. |
| Szankowski B(H) main proof and explicit field/corner reductions | DECOMPOSED | [50 source-qualified articles](../roadmap/Analysis/banach-spaces/geometry-of-banach-spaces/approximation-property/szankowski-counterexample/README.md), including the [source boundary](../sources/szankowski-hilbert-operators.md) and native ultrafilter helpers. |
| v2 tests (MathlibExtTest, CSLibExtTest, PhyslibExtTest, DomainsTest) | OUT | Tests and diagnostics rather than mathematical results. |
| Atlas/CDISProbability | OUT | Standalone Lake project with its own course roadmap in Atlas/CDISProbability/roadmap. |

## Library navigation

These code-library entry points link to the same canonical articles as the
subject-organized roadmap. They do not create another graph, change a result's
credit, or give a library's progress totals. A result stays in its mathematical
subject even when its source module belongs to a different code library.

### Domains

Application-specific models. **Implemented examples** below name their current
source modules; planned destinations are listed separately when added.

- [The copy ratio is affine in the copy number](../roadmap/Biology/cancer-genomics/tumour-purity-ploidy-and-copy-ratio-algebra/copy-ratio-eq-slope-mul-add-intercept.md),
  in `Domains/Biology/CancerGenomics/Absolute.lean`.

**Planned application models:**

- [Biochemistry, biomaterials and local therapeutic delivery](../roadmap/Biology/biochemistry/README.md), from molecular foundations to source-qualified research targets.
- [Plug-flow reactors](../roadmap/Chemistry/chemical-kinetics/plug-flow-reactor/README.md)
- [Residence-time distributions](../roadmap/Chemistry/chemical-kinetics/residence-time-distributions/README.md)
- [Chemostat dynamics](../roadmap/Biology/population-dynamics/chemostat/README.md)

**Related mathematical topics**, whose links do not assign library membership:

- [Mathematical chemistry route](../roadmap/Chemistry/README.md), from equilibrium electrochemistry and adsorption to electronic structure and molecular design
- [Queueing theory](../roadmap/Probability/queueing-theory/README.md)
- [Birth–death balance weights](../roadmap/Probability/markov-chains/birth-death-processes/README.md)
- [Population genetics](../roadmap/Biology/population-genetics/README.md), including selection, inbreeding, effective size and diffusion models.
- [Systems biology](../roadmap/Biology/systems-biology/README.md)
- [Phylogenetics](../roadmap/Biology/phylogenetics/README.md)
- [Neuroscience and biological oscillators](../roadmap/Biology/mathematical-neuroscience/README.md)

### CSLibExt

Computer-science developments, including algorithms applied to other domains.
**Implemented examples:**

- [Gotoh with equal gap scores is Needleman–Wunsch](../roadmap/Biology/bioinformatics/sequence-alignment/gotoh-affine-gap-alignment/gotoh-score-eq-nw-score.md),
  in `CSLibExt/Algorithms/Lean/DynamicProgramming/AffineAlignment.lean`.
  Its mathematical home is bioinformatics, not a second copy under computer science.

**Related mathematical topics**, whose links do not assign library membership:

- [Intuitionistic propositional logic](../roadmap/Logic/propositional-logic/intuitionistic-propositional-logic/README.md)
- [Proof theory](../roadmap/Logic/proof-theory/README.md)
- [Type-theoretic foundations](../roadmap/Logic/type-theoretic-foundations/README.md)
- [Propositional dynamic logic](../roadmap/Logic/modal-logic/propositional-dynamic-logic/README.md)
- [Databases](../roadmap/ComputerScience/databases/README.md)
- [Machine learning](../roadmap/ComputerScience/machine-learning/README.md)
- [Heuristic search and planning](../roadmap/ComputerScience/heuristic-search-and-planning/README.md)
- [Quantum algorithms](../roadmap/ComputerScience/quantum-algorithms/README.md)

### PhyslibExt

Physics developments. **Implemented examples:**

- [Uniqueness of pipe-network flows and heads with one anchored head](../roadmap/Physics/fluid-mechanics/pipe-flow-networks/pipe-flow-equations-unique-of-anchor.md),
  in `PhyslibExt/FluidDynamics/Hydraulics/PipeNetworkHeads.lean`.

**Planned physics for PhyslibExt:**

- [Astrophysics](../roadmap/Physics/astrophysics/README.md): the structure of stars and compact remnants, radiation and galactic dynamics, and the distance and mass information available from [stellar observables](../roadmap/Physics/astrophysics/stellar-observables/README.md).

**Related mathematical topics**, whose links do not assign library membership:

- [Linear-system stability](../roadmap/Analysis/ordinary-differential-equations/stability-of-linear-systems/README.md)
- [Controllability](../roadmap/Analysis/control-theory/controllability-of-linear-systems/README.md)
- [Observability](../roadmap/Analysis/control-theory/observability-of-linear-systems/README.md)
- [Realization theory](../roadmap/Analysis/control-theory/realization-theory/README.md)
- [Sampled-data systems](../roadmap/Analysis/control-theory/sampled-data-systems/README.md)
- [Quantum states, distances and entropy](../roadmap/QuantumInformation/quantum-states-distances-and-entropy/README.md)
- [Quantum Shannon theory](../roadmap/QuantumInformation/quantum-shannon-theory/README.md)

Shared mathematical prerequisites retain their own canonical pages. Appearing
as a prerequisite does not make them members of the dependent result's library.
