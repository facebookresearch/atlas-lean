# Libkin-Martens-Vrgoc: querying graphs with data

Path queries over data graphs, which compare data values along paths, have PSPACE-complete combined and NLOGSPACE data complexity when given by register automata or regular expressions with memory, while regular expressions with equality evaluate in polynomial time.

**Theorem (Libkin, Martens and Vrgoč, 2016).** A *data graph* is a finite directed graph whose edges are labelled by letters of a finite alphabet $\Sigma$ and whose nodes carry data values from an infinite domain $\mathcal D$ with equality as the only predicate; only finitely many data values occur in a given data graph. A path is a walk of length $m \ge 0$ (nodes and edges may repeat), and its *data path* is the word $d_0 a_1 d_1 \cdots a_m d_m$ of node data values and edge labels. A *regular data path query* returns the pairs of nodes connected by some path whose data path belongs to a language given by a register automaton, by a regular expression with memory (REM), or by a regular expression with equality (REE), the last testing equality or inequality of the data values at the two ends of a subexpression. For each formalism the *evaluation problem* asks, given a data graph, a query and two nodes, whether the pair is in the answer; combined complexity takes all three as input, data complexity fixes the query. Then:

1. for queries given by register automata, and for REMs, evaluation is $\mathsf{PSPACE}$-complete in combined complexity and $\mathsf{NL}$-complete in data complexity (in $\mathsf{NL}$ for every fixed query, $\mathsf{NL}$-hard for some);
2. for queries given by REEs, evaluation is in polynomial time in combined complexity.

## Expansion

For register automata, the graph is explored together with the automaton's control state and register contents, which range over the data values of the graph, giving a polynomial-space search in combined complexity and a logarithmic-space one for a fixed automaton; hardness follows from intersection non-emptiness and reachability. REEs are evaluated bottom-up by dynamic programming: for each subexpression one computes the binary relation of node pairs connected by a matching path, the equality tests acting as filters on the end points.

Key unstated prerequisites needed before this node is ready for formalization:

- Data graphs, data paths, register automata and regular expressions with memory or equality.
- The configuration-space search for register automata over data graphs.
- Bottom-up evaluation of regular expressions with equality as binary relations.

## Depends on

- [Graph databases and regular path queries](../../datalog/graph-databases-and-regular-path-queries.md)
- [Register automata on data words](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-01/register-automata-on-data-words.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [The complexity class NL](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [Graph databases and regular path queries](../../datalog/graph-databases-and-regular-path-queries.md)
- [Register automata on data words](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-01/register-automata-on-data-words.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [The complexity class NL](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Sources

- L. Libkin, W. Martens and D. Vrgoč, "Querying graphs with data", Journal of the ACM 63(2) (2016), Article 14, [doi:10.1145/2850413](https://doi.org/10.1145/2850413) (complexity of regular data path queries for register automata, regular expressions with memory and regular expressions with equality).
