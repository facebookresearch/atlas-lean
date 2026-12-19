# Groote–Hüttel: undecidable equivalences for context-free processes

Bisimilarity is the exception: for context-free processes every equivalence in the linear-time part of the spectrum, from traces to simulation, is undecidable.

**Theorem (Groote and Hüttel, 1994).** Let BPA processes be given by guarded context-free grammars read as process definitions over sequential composition and choice. Then for two such processes it is undecidable whether they are trace equivalent, completed trace equivalent, failures equivalent, failure trace equivalent, readiness equivalent, ready trace equivalent, or simulation equivalent, and the same holds for the corresponding preorders. All these results hold already for normed processes. By contrast strong bisimilarity of BPA processes is decidable, so bisimilarity is strictly better behaved than every coarser equivalence in the spectrum.

## Expansion

A formalization needs BPA processes, the definitions of the equivalences in the spectrum, and reductions from an undecidable problem. The standard source is the equivalence problem for context-free languages (or the halting problem for two-counter machines encoded in grammars): one constructs processes whose traces are the words of two given grammars, so that trace equivalence decides language equivalence.

For the finer equivalences in the linear-time half, the construction is adapted by adding refusal information so that the chosen equivalence still corresponds to language equality; simulation equivalence needs a separate reduction.

Key unstated prerequisites needed before this node is ready for formalization:

- Definitions of the linear-time equivalences and preorders on BPA transition systems.
- Undecidability of language equivalence for context-free grammars, as the source of the reductions.
- Encodings that transfer the reduction to failures, readiness and simulation equivalence.

## Depends on

- [May and must testing preorders](../../testing-equivalences/may-and-must-testing-preorders.md)

## Proof depends on

- [Strong bisimilarity implies weak bisimilarity](../to-hom-weak-bisimilarity.md)
- [May and must testing preorders](../../testing-equivalences/may-and-must-testing-preorders.md)
- [Existential abstraction of a labelled transition system](../../existential-abstraction-of-labelled-transition-s/exists-abs.md)

## Sources

- J. F. Groote and H. Hüttel, Undecidable equivalences for basic process algebra, Information and Computation 115(2) (1994), 354–371, [https://doi.org/10.1006/inco.1994.1101](https://doi.org/10.1006/inco.1994.1101) (main theorem).
