# RDF graphs

Let $I$, $B$ and $L$ be pairwise disjoint infinite sets of IRIs, blank nodes and literals,
respectively. Write $U=I\cup B\cup L$ for the set of RDF terms. The constants are exactly
the elements of $I\cup L$.

An RDF graph is a finite subset of

$$
(I\cup B)\times I\times U.
$$

The coordinates of a triple are its subject, predicate and object, in that order.
The empty set is allowed.

## Depends on

None.

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §2.1, p. 405.
