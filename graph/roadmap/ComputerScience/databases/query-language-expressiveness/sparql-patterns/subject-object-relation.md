# The subject–object relation of an RDF graph

An RDF graph $G$ represents the binary relation $J_G$ on RDF terms given by

$$
J_G=\{(s,o)\mid \exists p,\ (s,p,o)\in G\}.
$$

The active domain of $J_G$ consists of the terms occurring as subjects or
objects. In contrast, the active domain of $G$ includes predicates as well.

## Depends on

- [RDF graphs](rdf-graphs.md)
- [Binary relation as a set of ordered pairs](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)
- [Active domain of a set of tuples](../../relational-algebra/adom.md)

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §4.1, p. 414 (graph active domain), §4.2, p. 415 (representation), and §4.3, p. 416 (relation active domain).
