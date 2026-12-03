# Houdini returns the greatest inductive subset of its candidates

For a loop with entry states $I$, guard $G$, body transition $T$, and finite family $C$ of candidate predicates, run candidate elimination with exact semantic checks. The returned subset $A\subseteq C$ has an inductive conjunction, and for every $B\subseteq C$ with an inductive conjunction, $B\subseteq A$. The conjunction of $A$ therefore entails that of every such $B$. There is no claim about invariants outside the fixed candidate family, about provers that answer “unknown”, or about sufficiency for an arbitrary safety property.

## Depends on

- [Inductiveness of a candidate conjunction](candidate-conjunction.md)
- [Eliminating refuted candidates](elimination.md)

## Proof depends on

Initially every admissible $B$ is contained in the active set. If an initial state refutes a member of $B$, initiation of $B$ fails. If a body step from an active state refutes a member of $B$, the source also satisfies every member of $B$, contradicting preservation. Hence no elimination removes a member of $B$. At the fixed point every surviving candidate satisfies both obligations.

## Sources

- Cormac Flanagan, Rajeev Joshi and K. Rustan M. Leino, [*Annotation Inference for Modular Checkers*](https://rjoshi.org/bio/papers/IPL2001.pdf), *Information Processing Letters* (2001), §§1–2: the checker properties and specification (AA0)–(AA2) of the greatest valid subset of a finite candidate set.
- Işıl Dillig, [*Invariant Inference: Part II*](https://www.cs.utexas.edu/~isil/cs389L/houdini-6up.pdf), UT Austin CS 389L, slides 6–9 (“The Checking Algorithm” and “A Nice Property”), especially the maximal-subset argument on slide 9.
