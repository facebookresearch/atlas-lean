# A precedence graph from archaeological context records

An arrow here means **earlier formation to later formation**. It records an accepted interpretation of a contact between two contexts. It does not date a find, and the archaeological evidence for the interpretation is not itself a graph theorem.

**Definition.** Let $V$ be a finite register of distinct context identifiers for deposits and interfaces. Let $R$ be the accepted observation rows, each naming two distinct identifiers in $V$ in the roles **younger** and **older**. The context precedence graph has vertex set $V$. It has an edge $u\to v$ exactly when some row of $R$ names $u$ as older and $v$ as younger. An identifier with no such row remains a vertex. Repeated observations of a pair supply more records, not more precedences. Call the resulting record **consistent for strict precedence** if its graph is acyclic. This tests the rows for contradiction, not their archaeological accuracy. Keep the original records and their evidence alongside the graph.

## Reading a contact

Dye and Buck orient arcs **younger to older**; this definition deliberately reverses them so that an earliest-first list reads forward. Use the column names, not their position in a file. For an accepted truncation of deposit D by cut C and subsequent filling of C by deposit F, the arrows are D → C and C → F. D precedes F by a path even if there is no D → F observation. A missing edge alone is not evidence of incomparability.

A positive-length directed path is a chain of one or more accepted arrows. On an [acyclic graph](../../../GraphTheory/directed-graphs/directed-acyclic-graphs-and-topological-orders/is-acyclic.md) this reachability is strict precedence. A directed cycle instead signals that the accepted rows cannot all mean strict precedence: return to the records. Do not delete whichever edge makes a favorite chronology work. Proposed correlations between parts of a once-whole deposit are not precedence arrows, in either direction. This model keeps them out unless the units and their identifications are reconsidered separately.

## Sources

- T. S. Dye and C. E. Buck, [“Archaeological sequence diagrams and Bayesian chronological models,” *Computing the Sequence Diagram*: “Identification of Contexts,” “Observed Stratigraphic Relationships” (Fig. 3) and “Parts of Once-Whole Contexts”](https://eprints.whiterose.ac.uk/id/eprint/90295/1/accepted_paper.pdf). These distinguish a register, observation pairs and correlations, and specify the younger-first arc convention used in the paper.
- E. C. Harris, *Principles of Archaeological Stratigraphy*, 2nd ed., [ch. 5, “The laws of archaeological stratigraphy,” and ch. 7 on interfaces](https://www.sciencedirect.com/book/monograph/9780123266514/principles-of-archaeological-stratigraphy).

## Expansion

Statement prerequisites:

- [Digraphs and acyclicity](../../../GraphTheory/directed-graphs/directed-acyclic-graphs-and-topological-orders/is-acyclic.md)

Proof prerequisites:

None. The graph is defined from the register and the accepted rows.
