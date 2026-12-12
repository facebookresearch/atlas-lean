# Structural subtyping via process simulation

A type constructor can remember what comes next after a process finishes: its type parameter carries that continuation. DeYoung, Mordido, Pfenning and Das encode the possible next actions as record fields. A record with more fields can be a subtype of one with fewer, so the process that can match more actions is encoded by the smaller type. With variants the order goes the other way.

The equations below are the label-indexed form displayed in §2.3.1 of their paper. The hardness result of Groote and Hüttel concerns simulation in one direction, even for deterministic normed processes. DeYoung and coauthors contrast the structural relation with their decidable *parametric* subtyping relation; the undecidability results below concern the structural relation only.

## Types and process steps

- [Recursive type signatures in alternating normal form](type-signature.md)
- [Coinductive structural subtyping](structural-subtyping.md)
- [Label-indexed BPA equations](label-indexed-equations.md)
- [One step of a label-indexed BPA process](process-step.md)
- [Simulation between BPA process words](process-simulation.md)

## Why simulation is undecidable

- [Completed language of a BPA process](completed-language.md)
- [Undecidability of completed-language inclusion for deterministic normed BPA](language-inclusion-undecidable.md)
- [A fresh final action tests completed-language inclusion](fresh-action-test.md)
- [Undecidability of simulation for deterministic normed BPA](simulation-undecidable.md)

## Encoding a process as a type

- [Continuation translation of a BPA word](word-translation.md)
- [Continuation translation of concatenated BPA words](word-translation-concatenation.md)
- [Record encoding with an empty terminal record](record-encoding.md)
- [Record encoding with a fresh end marker](marked-record-encoding.md)
- [Variant encoding of BPA alternatives](variant-encoding.md)

## Simulation and subtyping

- [The empty terminal record is above every encoded process](empty-record-upper-bound.md)
- [Only the empty word encodes a supertype of the empty terminal record](empty-record-lower-test.md)
- [Simulation is reversed by the empty-terminal record encoding](record-correspondence.md)
- [Simulation is reversed by the end-marked record encoding](marked-record-correspondence.md)
- [Simulation is preserved by the variant encoding](variant-correspondence.md)

## Undecidable subtyping problems

- [Undecidability of structural subtyping for recursive record constructors](record-subtyping-undecidable.md)
- [Undecidability of structural subtyping with only nonempty records](nonempty-record-subtyping-undecidable.md)
- [Undecidability of structural subtyping with only variant records](variant-subtyping-undecidable.md)

## Sources

- H. DeYoung, A. Mordido, F. Pfenning and A. Das, [“Parametric Subtyping for Structural Parametric Polymorphism”](https://doi.org/10.1145/3632932), *Proc. ACM Program. Lang.* 8 (POPL), article 90 (2024), §§2.1–2.3 and §5 ([published text](https://www.cs.cmu.edu/~fp/papers/popl24.pdf)).
- J. F. Groote and H. Hüttel, [“Undecidable Equivalences for Basic Process Algebra”](https://doi.org/10.1006/inco.1994.1101), *Information and Computation* 115 (1994), 354–371, §§2–3 (numbering of the [authors’ manuscript](https://www.lfcs.inf.ed.ac.uk/reports/91/ECS-LFCS-91-169/ECS-LFCS-91-169.ps)).
