# A precedence graph from archaeological context records

An arrow here means **earlier formation to later formation**. It records an accepted interpretation of a contact between two contexts. It does not date a find, and the archaeological evidence for the interpretation is not itself a graph theorem.

**Definition.** Let $V$ be a finite register of distinct context identifiers for deposits and interfaces. Let $R$ be the accepted observation rows, each naming two distinct identifiers in $V$ in the roles **younger** and **older**. The context precedence graph has vertex set $V$. It has an edge $u\to v$ exactly when some row of $R$ names $u$ as older and $v$ as younger. An identifier with no such row remains a vertex. Repeated observations of a pair supply more records, not more precedences. Call the resulting record **consistent for strict precedence** if its graph is acyclic. This tests the rows for contradiction, not their archaeological accuracy. Keep the original records and their evidence alongside the graph.

## Reading a contact

For a row with younger identifier $v$ and older identifier $u$, the graph contains the edge $u\to v$. A proposed correlation alone is not an accepted precedence observation.

## Sources

- T. S. Dye and C. E. Buck, [“Archaeological sequence diagrams and Bayesian chronological models,” *Computing the Sequence Diagram*: “Identification of Contexts,” “Observed Stratigraphic Relationships” (Fig. 3) and “Parts of Once-Whole Contexts”](https://eprints.whiterose.ac.uk/id/eprint/90295/1/accepted_paper.pdf). These distinguish a register, observation pairs and correlations, and specify the younger-first arc convention used in the paper.
- E. C. Harris, *Principles of Archaeological Stratigraphy*, 2nd ed., [ch. 5, “The laws of archaeological stratigraphy,” and ch. 7 on interfaces](https://www.sciencedirect.com/book/monograph/9780123266514/principles-of-archaeological-stratigraphy).

## Expansion

Statement prerequisites:

- [Digraphs and acyclicity](../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/is-acyclic.md)

Proof prerequisites:

None. The graph is defined from the register and the accepted rows.
