# Grammar and sequence constraints

Constraints on sequences of variables defined by context-free grammars, automata and sliding windows, propagated through CYK tables, network flows and decision diagrams.

Linear languages lie strictly between regular and context-free languages. For linear grammars, [Katsirelos, Maneth, Narodytska and Walsh](https://doi.org/10.1007/978-3-642-04244-7_40) (§4) compare the running time of propagation with quadratic-time word membership. After Theorem 3, the authors state that the weighted linear-grammar propagator has the same asymptotic time and space complexity as the unweighted one. They also describe linear-time propagation for fixed-growth grammars: every continuing rule adds a fixed $\ell$ terminals on the left and a fixed $r$ on the right, with $\ell+r\ge 1$. Regular grammars with one-letter growth on one side are a special case.

- [Partial DFA](partial-dfa.md)
- [Eval From](eval-from.md)
- [Accepts](accepts.md)
- [Complete](complete.md)
- [Is Strict Right Linear](is-strict-right-linear.md)
- [Production Count](production-count.md)
- [Symbol Size](symbol-size.md)
- [Transition Grammar](transition-grammar.md)
- [GRAMMAR and REGULAR constraints](grammar-constraint.md)
- [Generalized arc consistency of REGULAR by a layered graph](regular-constraint-gac-by-layered-graph.md)
- [Feasibility of GRAMMAR is as hard as context-free parsing](grammar-constraint-support-and-context-free-parsing.md)
- [The CYK table over variable domains](domain-cyk-table.md)
- [Which nonterminals occur in a domain CYK cell?](domain-cyk-cell-correctness.md)
- [Top-down CYK marking identifies exactly the supported values](cyk-marking-grammar-support.md)
- [Endpoint splits in the CYK table for a linear grammar](linear-grammar-endpoint-splits.md)
- [Quadratic GRAMMAR propagation in linear normal form](normalized-linear-grammar-gac.md)
- [Quadratic GRAMMAR propagation for general linear grammars: proof obligation](linear-grammar-propagation-preprocessing.md)
- [AMONG and SEQUENCE constraints](sequence-constraint.md)
- [Generalized arc consistency of SEQUENCE by network flows](sequence-gac-via-flows.md)
- [The SLIDE meta-constraint](slide-meta-constraint.md)
- [MDD consistency](mdd-consistency.md)
- [MDD consistency for SEQUENCE is NP-hard](sequence-mdd-consistency-np-hard.md)
- [MDD consistency by intersection with an exact MDD](mdd-consistency-by-intersection.md)
