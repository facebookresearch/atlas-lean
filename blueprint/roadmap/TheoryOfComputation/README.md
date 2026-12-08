# Theory of Computation

The mathematical study of what can be computed and at what cost: machine models, computability and undecidability, automata and formal languages, and computational complexity.

The theory of [NP-completeness](np-hard-graph-problems/README.md)
starts from the [Cook–Levin theorem](structural-complexity/cook-levin-and-np-theory/README.md), that SAT is in NP and every problem in NP
reduces to it by a polynomial-time many-one reduction, and establishes NP-completeness problem by problem, from
variants of [satisfiability](np-hard-problems-beyond-graphs/README.md) to Hamiltonian cycles, clique, graph coloring
and subset sum. [Complexity classes](structural-complexity/time-and-space-classes/README.md) has Savitch's theorem, the Immerman–Szelepcsényi
theorem $\mathrm{NL} = \mathrm{coNL}$ and Ladner's theorem, and
[hierarchy theorems and barriers](structural-complexity/hierarchy-theorems-and-barriers/README.md) has the time hierarchy theorem and the
Baker–Gill–Solovay [oracles](structural-complexity/hierarchy-theorems-and-barriers/relativization-and-oracle-separations/README.md) relative
to which P and NP differ or coincide.

In [regular languages](automata-and-formal-languages/README.md), Kleene's theorem identifies the languages of finite automata with
those of regular expressions, and [minimization](automata-and-formal-languages/automaton-minimization-and-algebraic-theory/README.md) rests on the Myhill–Nerode
theorem. [Context-free languages](automata-and-formal-languages/context-free-grammars-and-parsing/README.md) has normal forms, CYK and Earley recognizers, the
equivalence of grammars with [pushdown automata](automata-and-formal-languages/context-free-grammars-and-parsing/README.md), and
the pumping and Ogden lemmas, and [decision procedures](decision-procedures/README.md) decide emptiness and
equivalence of finite automata and emptiness of context-free grammars.

[Turing machines](models-of-computation-and-computability/turing-machines/README.md), from single-tape and multi-tape machines to universal ones, compute
exactly the recursive functions ([equivalence of models](models-of-computation-and-computability/ram-and-alternative-models/README.md)).
[Computability](models-of-computation-and-computability/README.md) has Rice's theorem and the
[undecidability of the halting problem](models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/README.md), Kleene's
[recursion theorem](models-of-computation-and-computability/computability-theory/kleene-s-recursion-theorem/README.md) and the
[Busy Beaver](models-of-computation-and-computability/computability-theory/busy-beaver/README.md) value $\Sigma(5) = 4098$, and
[undecidable problems](models-of-computation-and-computability/classical-undecidable-problems/README.md) include the
[Post correspondence problem](models-of-computation-and-computability/classical-undecidable-problems/post-correspondence-problem/README.md) and
[Hilbert's tenth problem](models-of-computation-and-computability/classical-undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/README.md), by the theorem
of Davis, Putnam, Robinson and Matiyasevich that the recursively enumerable sets are the Diophantine ones.

[Communication complexity](communication-query-and-lower-bounds/README.md) studies Yao's two-party model:
equality of $n$-bit strings needs $n + 1$ bits deterministically, by the fooling-set and rank
lower bounds, but only a constant number with shared random bits, and
[Yao's minimax principle](randomized-counting-and-interactive-complexity/probabilistic-complexity-classes/yao-s-minimax-principle/README.md)
turns lower bounds against a fixed input distribution into lower bounds for randomized
algorithms.

- [Automata and formal languages](automata-and-formal-languages/README.md)
- [Circuit and algebraic complexity](circuit-and-algebraic-complexity/README.md)
- [Communication, query and lower-bound models](communication-query-and-lower-bounds/README.md)
- [Decision procedures for automata, grammars and strings](decision-procedures/README.md)
- [Descriptive complexity](descriptive-complexity/README.md)
- [Models of computation and computability](models-of-computation-and-computability/README.md)
- [NP-completeness](np-hard-graph-problems/README.md)
- [NP-hard combinatorial, logic and scheduling problems](np-hard-problems-beyond-graphs/README.md)
- [Parameterized and fine-grained complexity](parameterized-and-fine-grained-complexity/README.md)
- [Pseudorandomness and derandomization](pseudorandomness/README.md)
- [Quantum computation and complexity](quantum-computation/README.md)
- [Randomized, counting and interactive complexity](randomized-counting-and-interactive-complexity/README.md)
- [Structural complexity theory](structural-complexity/README.md)
