# Variance analyses from invariance analyses

A binary transition relation $R$ on a state space $S$ is well-founded on reachable states if and only if its transitive closure $R^+$ restricted to reachable states is covered by a *disjunctively well-founded* transition invariant—reducing termination (*variance*) analysis systematically to reachability (*invariance*) analysis on instrumented copies of the program.

Let $(S, I, R)$ be a transition system with initial states $I \subseteq S$ and transition relation $R \subseteq S \times S$, and let $\mathrm{Reach} = R^*(I)$ be the set of reachable states. A binary relation $T \subseteq S \times S$ is *disjunctively well-founded* if $T = T_1 \cup \dots \cup T_k$ is a finite union of well-founded relations $T_i$. Then:

$$R \text{ is terminating from } I \iff \exists T = \bigcup_{i=1}^k T_i \text{ disjunctively well-founded such that } R^+ \cap (\mathrm{Reach} \times \mathrm{Reach}) \subseteq T.$$

By instrumenting a program to nondeterministically snapshot a loop-entry state $s_0$ and running any sound invariance (abstract interpretation or shape) analyzer over pairs $(s_0, s)$, every sound invariant $T$ checked for disjunctive well-foundedness automatically yields a sound termination (*variance*) analyzer.

## Depends on

- [Linear ranking functions](../ranking-functions-for-linear-loops/linear-ranking-functions.md)

## Proof depends on

- [Linear ranking functions](../ranking-functions-for-linear-loops/linear-ranking-functions.md)

## Sources

- A. Podelski and A. Rybalchenko, "Transition Invariants", *Proceedings of LICS 2004*, IEEE, 2004, pp. 32–41, [DOI 10.1109/LICS.2004.1319598](https://doi.org/10.1109/LICS.2004.1319598), Theorem 1.
- B. Cook, A. Podelski and A. Rybalchenko, "Termination Proofs for Systems Code", *Proceedings of PLDI 2006*, ACM, 2006, pp. 415–426, [DOI 10.1145/1133981.1134029](https://doi.org/10.1145/1133981.1134029), Section 2.
