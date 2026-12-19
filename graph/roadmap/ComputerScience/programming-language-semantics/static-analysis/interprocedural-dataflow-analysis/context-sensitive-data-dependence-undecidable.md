# Reps: undecidability of context-sensitive data dependence

Being simultaneously context sensitive and structure sensitive is impossible in general: the combined reachability question is the intersection of two context-free languages, and deciding it is undecidable.

**Theorem (Reps, 2000).** Consider interprocedural program analyses formulated as balanced-parenthesis (context-free-language) reachability problems, where one context-free language $L_c$ of balanced call and return parentheses enforces context sensitivity and a second context-free language $L_f$ of balanced field selection and dereference parentheses enforces structure sensitivity. The question whether there is a path whose word belongs to $L_c \cap L_f$ is undecidable, because every instance of the intersection-emptiness problem for two context-free languages can be encoded as such a program analysis question. Consequently no algorithm can compute exactly the set of context-sensitive, field-sensitive data dependences of programs in a language with procedures and structures.

## Expansion

A formalization needs the CFL-reachability formulation of program analyses, the two grammars, and the reduction from intersection emptiness for context-free grammars, which is itself undecidable. The encoding builds a supergraph whose edge labels are the terminals of both grammars, so that a path realizes a word in both languages exactly when the two grammars generate a common word.

The statement should distinguish the undecidable combination from the decidable single-language case, which is solvable in cubic time, to make precise that the loss of decidability is due to the intersection.

Key unstated prerequisites needed before this node is ready for formalization:

- CFL-reachability as the formal model of interprocedural analyses, with labelled supergraphs.
- Undecidability of the intersection-emptiness problem for two context-free grammars.
- The encoding of grammar intersection as a context-sensitive, field-sensitive analysis question.

## Depends on

- [Context-free-language reachability](context-free-language-reachability.md)

## Proof depends on

- [Context-free-language reachability](context-free-language-reachability.md)
- [IFDS problems and the meet-over-all-valid-paths solution](ifds-problems-and-the-meet-over-all-valid-paths.md)
- [CFL-reachability in cubic time](cfl-reachability-in-cubic-time.md)

## Sources

- T. Reps, "Undecidability of context-sensitive data-dependence analysis", ACM Transactions on Programming Languages and Systems 22(1), 2000, 162–186, [https://doi.org/10.1145/345099.345137](https://doi.org/10.1145/345099.345137) (main theorem — undecidability via intersection of context-free languages).
