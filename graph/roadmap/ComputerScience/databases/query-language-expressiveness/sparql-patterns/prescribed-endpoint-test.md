# Testing for two prescribed endpoints

Fix distinct IRIs $a,b$. Given six distinct variables, there exists a pattern $T$
in $\mathrm{SPARQL}(=_c)$ using only those variables such that, for every RDF
graph $G$,

$$
[\![T]\!]_G\ne\varnothing \quad\Longleftrightarrow\quad
\{a,b\}\subseteq\operatorname{adom}(J_G).
$$

Here $J_G$ is the subject–object relation of $G$. Each of $a,b$ must occur as a
subject or an object, not just as a predicate.

## Depends on

- [RDF graphs](rdf-graphs.md)
- [SPARQL patterns and filter fragments](pattern-syntax.md)
- [Set semantics of SPARQL patterns](pattern-semantics.md)
- [The subject–object relation of an RDF graph](subject-object-relation.md)
- [Active domain of a set of tuples](../../relational-algebra/adom.md)

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §4.1, p. 415 (distinct constants), and §4.4, p. 417, test immediately before Remark 18.
