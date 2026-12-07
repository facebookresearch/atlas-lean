# PDL satisfiability is in EXPTIME

Given a finite, explicitly written [PDL formula](../propositional-dynamic-logic/propositional-dynamic-logic-pdl/formula.md), it is decidable in deterministic exponential time whether some [PDL model](../propositional-dynamic-logic/propositional-dynamic-logic-pdl/model.md) has a world that [satisfies](../propositional-dynamic-logic/propositional-dynamic-logic-pdl/sat.md) it. The bound is in the input formula size, using a syntax-tree encoding with atom and action identifiers written explicitly. Tests, composition, choice and iteration are all allowed; no converse, parallel operator or frame restriction is used. The Boolean operators and diamonds in the sources are interdefinable with falsity, implication and boxes as in the linked syntax.

**Proof idea.** Pratt's tableau method, in the formulation of Nguyen and Szałas, builds an and–or graph, sharing nodes with the same contents rather than duplicating them in a tree. Node contents come from the Fischer–Ladner closure, which contains only linearly many formulas in the input size (counting symbols). The resulting graph has exponentially many nodes at most. Marking rejects local contradictions and checks that diamond obligations have realizing traces, including finite traces for iterations. One can eliminate nodes that cannot occur in a consistent marking in polynomial time in the graph size; the root survives exactly when the input is satisfiable. Taking a singleton input and no global assumptions gives ordinary PDL satisfiability.

## Depends on

- [PDL formulas](../propositional-dynamic-logic/propositional-dynamic-logic-pdl/formula.md)
- [PDL model](../propositional-dynamic-logic/propositional-dynamic-logic-pdl/model.md)
- [Satisfaction of PDL formulas](../propositional-dynamic-logic/propositional-dynamic-logic-pdl/sat.md)
- [The class EXP](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Proof depends on

None.

## Expansion

To formalize this bound, separate the closure-size lemma, soundness and completeness of consistent markings, and the work bound for graph construction and elimination. A finite-model bound with exhaustive enumeration of models is not this exponential-time algorithm.

## Sources

- V. R. Pratt, “A near-optimal method for reasoning about action”, *Journal of Computer and System Sciences* 20(2):231–254, 1980, <https://doi.org/10.1016/0022-0000(80)90061-6>, abstract (exponential-time decision procedure).
- L. A. Nguyen and A. Szałas, “Optimal Tableau Decision Procedures for PDL”, arXiv:0904.0721v2, <https://arxiv.org/pdf/0904.0721v2>, §2 (syntax and semantics, pp. 3–4), §4, Theorem 4.1 (consistent markings, p. 8), and §6.1, Lemmas 6.1–6.2 and Theorem 6.3 (pp. 12–13).
