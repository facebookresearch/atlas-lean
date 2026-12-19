# Finite RDF graphs

Let $I$, $B$ and $L$ be pairwise disjoint infinite sets of IRIs, blank nodes and literals. An RDF graph is a finite set of triples $(s,p,o)$ in

$$
(I\cup B)\times I\times (I\cup B\cup L).
$$

Thus the predicate is an IRI, and a literal can occur only as the object. Write $U=I\cup B\cup L$ for the set of RDF terms. The constants are the elements of $I\cup L$; blank nodes are not constants.

## Depends on

- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [“On the Satisfiability Problem for SPARQL Patterns”](https://doi.org/10.1613/jair.5028), *Journal of Artificial Intelligence Research* **56** (2016), 403–428, §2.1, p. 405.
