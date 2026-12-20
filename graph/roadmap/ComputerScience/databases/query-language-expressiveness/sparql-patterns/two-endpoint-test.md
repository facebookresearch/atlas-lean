# Testing for two distinct endpoints

Given six distinct variables, there exists a pattern $T$ in
$\mathrm{SPARQL}(=,\ne)$ using only those variables such that, for every RDF
graph $G$,

$$
[\![T]\!]_G\ne\varnothing \quad\Longleftrightarrow\quad
|\operatorname{adom}(J_G)|\ge 2.
$$

Here $J_G$ is the subject–object relation of $G$: the two distinct terms must
occur as subjects or objects, possibly in the same triple.

## Depends on

- [SPARQL patterns and filter fragments](pattern-syntax.md)
- [Set semantics of SPARQL patterns](pattern-semantics.md)
- [RDF graphs](rdf-graphs.md)
- [The subject–object relation of an RDF graph](subject-object-relation.md)
- [Active domain of a set of tuples](../../relational-algebra/adom.md)

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §4.3, p. 416, final paragraph and displayed test.
