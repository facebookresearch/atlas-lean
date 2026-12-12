# Datalog on successor structures

An infinite chain with its immediate-successor relation and a unary predicate for its first element can serve as both a clock and a tape for a Turing machine. For Datalog the question is not whether a given tuple is a query answer, but whether the chosen intensional relation ever acquires a tuple at all.

## Programs and their results

- [Datalog programs over a relational structure](programs-over-a-relational-structure.md)
- [Stage semantics for Datalog over a relational structure](stage-semantics.md)
- [Datalog nonemptiness over a fixed structure](fixed-structure-nonemptiness.md)

## From a successor chain to undecidability

- [Successor structures](successor-structures.md)
- [Acceptance by a machine with a right-infinite tape](right-infinite-tape-acceptance.md)
- [Acceptance on a right-infinite tape is undecidable](right-infinite-tape-acceptance-is-undecidable.md)
- [Simulating machine acceptance on an infinite successor structure](machine-acceptance-simulation.md)
- [Datalog nonemptiness on an infinite successor structure is undecidable](undecidability.md)

Grohe and Schwandtner describe the simulation for a successor structure defined inside another structure: the program computes relations of arities $m$, $2m$ and $m$ for the domain, successor and first element, respectively. Tuples in the domain index times and tape cells. The program records the symbol in each cell, the head position and the machine state; its nullary acceptance predicate records whether an accepting state has been reached. Proposition 4.3 concerns the case where the infinite successor structure is given from the outset.

The vocabulary matters. The authors contrast the successor result with nonemptiness on a fixed finite structure, which is in EXPTIME, and on a fixed strict linear order in the vocabulary consisting only of $<$, which is in EXPTIME and is EXPTIME-complete when the order has at least two elements.

## Sources

- Martin Grohe and Goetz Schwandtner, [“The Complexity of Datalog on Linear Orders”](https://arxiv.org/pdf/0902.1179v2), *Logical Methods in Computer Science* 5(1:4), 2009. Sections 2.1–2.3 (pp. 2–4), §4 (pp. 5–7, especially Proposition 4.3), and Theorem 6.4 (p. 13); see also the summary of the linear-order bound on p. 2. DOI: <https://doi.org/10.2168/LMCS-5(1:4)2009>.
