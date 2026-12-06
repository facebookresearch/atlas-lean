# Construction time for a preclassified resolution DAG

Given a finite, preclassified proof DAG for the [McMillan gate construction](mcmillan-labels-of-a-resolution-dag.md), the circuit of labels can be constructed in $O(N+L)$ word operations, where $N$ is the number of proof vertices and $L$ is the sum of the numbers of literals in their clauses. The input is a topologically ordered array of records for a valid refutation, not a request to find or check one. Each record has a tag and a length followed by its literal list. A source record states whether its clause belongs to $A$ (including the case of membership in both sides), and each source literal has a bit recording whether its variable is shared. An inference record gives two earlier parent indices and the left-locality bit of its pivot. These classifications are supplied correctly.

Use a word RAM on which an input offset, output offset, parent index or signed variable identifier fits in a word and reading, writing, indexing and testing a tag or bit cost one operation. Output constant or binary gates with parent references, and literal-row gates with a length and their selected literals. The bound covers constructing this shared representation; it excludes classifying variables or clauses from raw $A,B$, validating the certificate, unfolding a formula tree, and evaluating the circuit.

## Proof sketch

Scan the records in order. Reserve one output gate per record. At a left source scan its literals once and copy just the shared ones; at another source write true. At an inference write the gate selected by the pivot bit and its two indices. Each record costs a bounded number of operations in addition to the scan of its literals. Summing gives the stated bound without copying any shared subproof.

## Depends on

- [McMillan labels of a resolution refutation](mcmillan-labels-of-a-resolution-dag.md)

## Proof depends on

None.

## Sources

- K. L. McMillan, [“Interpolation and SAT-Based Model Checking”](https://mcmil.net/pubs/CAV03.pdf), CAV 2003, §2, the complexity remark immediately after Theorem 2. The record encoding and word-cost assumptions here make explicit a sufficient input model for the paper’s linear construction estimate.
