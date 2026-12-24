# Recognition of feasibility under the totality promise

Consider control improvisation instances presented by finite automaton tables, with rational transition probabilities and a rational cut-point in the probabilistic case, and by a Turing-machine program for the admissibility predicate. There is one algorithm that, on every input satisfying the promise that the program halts and outputs a bit on every word, halts exactly when the instance is feasible. The algorithm is not required to verify the promise.

## Depends on

- [Feasibility of a control improvisation instance](control-improvisation-feasibility.md)
- [Probabilistic automata and cut-point languages](../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Cardinality criterion for control improvisation](control-improvisation-cardinality.md)

## Sources

- Daniel J. Fremont, Alexandre Donzé, Sanjit A. Seshia, and David Wessel, Control Improvisation, FSTTCS 2015, LIPIcs 45 (2015), doi:10.4230/LIPIcs.FSTTCS.2015.463; arXiv:1411.0698v5, Corollary 3.3 and the enumerability argument in Corollary 3.4.
